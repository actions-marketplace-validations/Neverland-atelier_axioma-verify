import ast
import re
from typing import Any, Dict, List, Optional, Tuple
import z3
from axioma.solver import (
    SymbolicList,
    SymbolicSolver,
    VerificationBug,
    python_floordiv,
    python_mod,
    python_truediv,
)


class SymbolicAnalyzer(ast.NodeVisitor):
    """Walks Python ASTs, isolates proof obligations, and builds path-sensitive symbolic execution."""

    MAX_UNROLL_STEPS = 32

    def __init__(self, strict: bool = True) -> None:
        self.strict = strict
        self.bugs: List[VerificationBug] = []
        self.symbolic_solver = SymbolicSolver()
        self.env: Dict[str, Any] = {}
        self.path_conditions: List[z3.BoolRef] = []
        self.safety_assumptions: List[z3.BoolRef] = []
        self.current_function: str = "<module>"
        self.current_params: List[str] = []
        self.local_exprs: Dict[str, str] = {}
        self.postconditions: List[str] = []
        self.preconditions: List[str] = []
        self._source_lines: List[str] = []
        self._has_returned_on_path: bool = False
        self._function_defs: Dict[str, ast.FunctionDef] = {}
        self._call_stack: List[str] = []
        self._inline_return_values: Optional[List[Tuple[List[z3.BoolRef], z3.ExprRef]]] = None

    def analyze_source(self, source_code: str) -> List[VerificationBug]:
        self._source_lines = source_code.splitlines()
        tree = ast.parse(source_code)
        self._function_defs = {
            node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)
        }
        self.visit(tree)
        return self.bugs

    def _extract_comment_tags(self, node: ast.FunctionDef, tag: str) -> List[str]:
        """Extracts `# @<tag>: <expr>` comments preceding or inside a function."""
        contracts: List[str] = []
        start = max(0, node.lineno - 6)
        end = min(len(self._source_lines), getattr(node, "end_lineno", node.lineno))
        pattern = re.compile(rf"#\s*@{tag}\s*:?\s*(.+)")
        for idx in range(start, end):
            match = pattern.search(self._source_lines[idx])
            if match:
                expr = match.group(1).strip()
                if expr and expr not in contracts:
                    contracts.append(expr)
        return contracts

    def _extract_decorator_strings(self, node: ast.FunctionDef, name: str) -> List[str]:
        found: List[str] = []
        for decorator in node.decorator_list:
            if (
                isinstance(decorator, ast.Call)
                and isinstance(decorator.func, ast.Name)
                and decorator.func.id == name
                and decorator.args
                and isinstance(decorator.args[0], ast.Constant)
                and isinstance(decorator.args[0].value, str)
            ):
                found.append(decorator.args[0].value)
        return found

    def _annotation_kind(self, annotation: Optional[ast.AST]) -> str:
        if isinstance(annotation, ast.Name):
            if annotation.id == "bool":
                return "bool"
            if annotation.id == "float":
                return "float"
            if annotation.id in ("list", "List"):
                return "list"
        if isinstance(annotation, ast.Subscript) and isinstance(annotation.value, ast.Name):
            if annotation.value.id in ("list", "List"):
                return "list"
        return "int"

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.current_function = node.name
        self.current_params = [arg.arg for arg in node.args.args]
        self.local_exprs = {}
        self.symbolic_solver = SymbolicSolver()
        self.env = {}
        self.path_conditions = []
        self.safety_assumptions = []
        self.preconditions = self._extract_decorator_strings(node, "requires")
        for c in self._extract_comment_tags(node, "requires"):
            if c not in self.preconditions:
                self.preconditions.append(c)

        self.postconditions = self._extract_decorator_strings(node, "ensures")
        for c in self._extract_comment_tags(node, "ensures"):
            if c not in self.postconditions:
                self.postconditions.append(c)

        self._has_returned_on_path = False

        for arg in node.args.args:
            kind = self._annotation_kind(arg.annotation)
            if kind == "bool":
                self.env[arg.arg] = self.symbolic_solver.declare_bool(arg.arg)
            elif kind == "float":
                self.env[arg.arg] = self.symbolic_solver.declare_real(arg.arg)
            elif kind == "list":
                slist = self.symbolic_solver.declare_list(arg.arg)
                self.env[arg.arg] = slist
                self.safety_assumptions.append(slist.length >= 0)
            else:
                self.env[arg.arg] = self.symbolic_solver.declare_int(arg.arg)

        for req_str in self.preconditions:
            req_ast = ast.parse(req_str, mode="eval").body
            z3_req = self._eval_cond(req_ast)
            if z3_req is not None:
                self.path_conditions.append(z3_req)

        for stmt in node.body:
            if self._has_returned_on_path:
                break
            self.visit(stmt)

        if not self._has_returned_on_path and self.postconditions:
            self._verify_postconditions(
                line_number=getattr(node, "end_lineno", node.lineno),
                ret_expr=None,
                ret_code="None",
            )

    def _report_unsupported(self, node: ast.AST, construct_name: str) -> None:
        if not self.strict:
            return
        self.bugs.append(
            VerificationBug(
                function_name=self.current_function,
                line_number=getattr(node, "lineno", 0),
                bug_type="UnsupportedConstruct (Warning)",
                description=f"Construct `{construct_name}` is not yet supported by symbolic translation; verification may be incomplete.",
                counterexample={"construct": construct_name},
                suggested_fix=f"# Refactor `{construct_name}` into explicit arithmetic/conditionals for full Z3 proof.",
            )
        )

    def _assign_target(self, target: ast.AST, value_node: ast.AST, line_no: int) -> bool:
        if isinstance(target, ast.Name):
            if isinstance(value_node, ast.List):
                elems: List[z3.ArithRef] = []
                for elt in value_node.elts:
                    ev = self._eval_expr(elt)
                    if ev is None:
                        return False
                    elems.append(ev)
                self.env[target.id] = self.symbolic_solver.declare_list(target.id, elems)
                return True
            expr = self._eval_any(value_node)
            if expr is not None:
                self.env[target.id] = expr
                return True
            return False

        if isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name):
            slist = self.env.get(target.value.id)
            idx_expr = self._eval_expr(target.slice)
            val_expr = self._eval_expr(value_node)
            if isinstance(slist, SymbolicList) and idx_expr is not None and val_expr is not None:
                bug = self.symbolic_solver.check_index_bounds(
                    function_name=self.current_function,
                    line_number=line_no,
                    path_conditions=self.path_conditions,
                    safety_assumptions=self.safety_assumptions,
                    list_name=slist.name,
                    length_expr=slist.length,
                    index_expr=idx_expr,
                    index_code=ast.unparse(target.slice),
                    env=self.env,
                    postconditions=self.postconditions,
                )
                if bug:
                    self.bugs.append(bug)
                self.safety_assumptions.append(
                    z3.And(idx_expr >= -slist.length, idx_expr < slist.length)
                )
                norm_idx = z3.If(idx_expr < 0, slist.length + idx_expr, idx_expr)
                new_arr = z3.Store(slist.array, norm_idx, val_expr)
                self.env[slist.name] = SymbolicList(
                    name=slist.name, array=new_arr, length=slist.length
                )
                return True
        return False

    def visit_Assign(self, node: ast.Assign) -> None:
        if len(node.targets) == 1:
            target = node.targets[0]
            if isinstance(target, (ast.Tuple, ast.List)) and isinstance(
                node.value, (ast.Tuple, ast.List)
            ):
                if len(target.elts) == len(node.value.elts):
                    evaluated_pairs = []
                    for t_elt, v_elt in zip(target.elts, node.value.elts):
                        if not isinstance(t_elt, ast.Name):
                            self._report_unsupported(node, ast.unparse(node))
                            return
                        val = self._eval_any(v_elt)
                        if val is None:
                            self._report_unsupported(node, ast.unparse(node))
                            return
                        evaluated_pairs.append((t_elt.id, val))
                    for var_name, val in evaluated_pairs:
                        self.env[var_name] = val
                    return
            if isinstance(target, ast.Name) and target.id not in self.current_params:
                self.local_exprs[target.id] = ast.unparse(node.value)
        if self._assign_target(target, node.value, node.lineno):
                return
        self._report_unsupported(node, ast.unparse(node))

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        if isinstance(node.target, ast.Name):
            bin_op = ast.BinOp(left=node.target, op=node.op, right=node.value)
            ast.copy_location(bin_op, node)
            expr = self._eval_expr(bin_op)
            if expr is not None:
                self.env[node.target.id] = expr
                return
        self._report_unsupported(node, ast.unparse(node))

    def visit_Assert(self, node: ast.Assert) -> None:
        cond = self._eval_cond(node.test)
        assert_code = ast.unparse(node.test)
        if cond is None:
            self._report_unsupported(node, f"assert {assert_code}")
            return

        bug = self.symbolic_solver.check_assertion(
            function_name=self.current_function,
            line_number=node.lineno,
            path_conditions=self.path_conditions,
            safety_assumptions=self.safety_assumptions,
            assertion_expr=cond,
            assertion_code=assert_code,
            env=self.env,
        )
        if bug:
            self.bugs.append(bug)
        self.safety_assumptions.append(cond)

    def _merge_envs(
        self,
        cond: z3.BoolRef,
        base_env: Dict[str, Any],
        true_env: Dict[str, Any],
        false_env: Dict[str, Any],
    ) -> Dict[str, Any]:
        """Merges variable states across if/else branches using symbolic z3.If expressions."""
        merged: Dict[str, Any] = {}
        all_keys = set(base_env.keys()) | set(true_env.keys()) | set(false_env.keys())
        for key in all_keys:
            t_val = true_env.get(key)
            f_val = false_env.get(key)
            if isinstance(t_val, SymbolicList) and isinstance(f_val, SymbolicList):
                merged_arr = z3.If(cond, t_val.array, f_val.array)
                merged_len = z3.If(cond, t_val.length, f_val.length)
                merged[key] = SymbolicList(name=t_val.name, array=merged_arr, length=merged_len)
            elif isinstance(t_val, z3.ExprRef) and isinstance(f_val, z3.ExprRef):
                if t_val is f_val or str(t_val) == str(f_val):
                    merged[key] = t_val
                else:
                    merged[key] = z3.If(cond, t_val, f_val)
            elif t_val is not None:
                merged[key] = t_val
            elif f_val is not None:
                merged[key] = f_val
        return merged

    def visit_If(self, node: ast.If) -> None:
        cond = self._eval_cond(node.test)
        if cond is None:
            self._report_unsupported(node, f"if {ast.unparse(node.test)}")
            return

        base_env = dict(self.env)
        saved_path = list(self.path_conditions)

        self.path_conditions = [*saved_path, cond]
        dead_branch = self.symbolic_solver.check_branch_feasibility(
            function_name=self.current_function,
            line_number=node.lineno,
            path_conditions=self.path_conditions,
        )
        self.env = dict(base_env)
        self._has_returned_on_path = False
        if dead_branch:
            self.bugs.append(dead_branch)
        else:
            for stmt in node.body:
                if self._has_returned_on_path:
                    break
                self.visit(stmt)
        true_returned = self._has_returned_on_path
        true_env = dict(self.env)

        self.path_conditions = [*saved_path, z3.Not(cond)]
        self.env = dict(base_env)
        self._has_returned_on_path = False
        if node.orelse:
            dead_else = self.symbolic_solver.check_branch_feasibility(
                function_name=self.current_function,
                line_number=node.orelse[0].lineno,
                path_conditions=self.path_conditions,
            )
            if dead_else:
                self.bugs.append(dead_else)
            else:
                for stmt in node.orelse:
                    if self._has_returned_on_path:
                        break
                    self.visit(stmt)
        false_returned = self._has_returned_on_path
        false_env = dict(self.env)
        self.path_conditions = list(saved_path)

        if true_returned and not false_returned:
            self.path_conditions.append(z3.Not(cond))
            self.env = false_env
            self._has_returned_on_path = False
        elif false_returned and not true_returned:
            self.path_conditions.append(cond)
            self.env = true_env
            self._has_returned_on_path = False
        elif true_returned and false_returned:
            self.env = base_env
            self._has_returned_on_path = True
        else:
            self.env = self._merge_envs(cond, base_env, true_env, false_env)
            self._has_returned_on_path = False

    def _resolve_static_range(self, iter_node: ast.AST) -> Optional[List[int]]:
        if (
            isinstance(iter_node, ast.Call)
            and isinstance(iter_node.func, ast.Name)
            and iter_node.func.id == "range"
        ):
            args: List[int] = []
            for arg in iter_node.args:
                ev = self._eval_expr(arg)
                if ev is not None and z3.is_int_value(ev):
                    args.append(ev.as_long())
                else:
                    return None
            if 1 <= len(args) <= 3:
                rng = list(range(*args))
                if len(rng) <= self.MAX_UNROLL_STEPS:
                    return rng
        return None

    def visit_For(self, node: ast.For) -> None:
        if isinstance(node.target, ast.Name) and not node.orelse:
            static_values = self._resolve_static_range(node.iter)
            if static_values is not None:
                loop_var = node.target.id
                prev_val = self.env.get(loop_var)
                for step_val in static_values:
                    self.env[loop_var] = z3.IntVal(step_val)
                    for stmt in node.body:
                        if self._has_returned_on_path:
                            break
                        self.visit(stmt)
                    if self._has_returned_on_path:
                        break
                if prev_val is not None:
                    self.env[loop_var] = prev_val
                else:
                    self.env.pop(loop_var, None)
                return
        self._report_unsupported(node, "for loop")

    def visit_While(self, node: ast.While) -> None:
        self._report_unsupported(node, "while loop")

    def _verify_postconditions(
        self,
        line_number: int,
        ret_expr: Optional[z3.ExprRef],
        ret_code: str,
    ) -> None:
        if not self.postconditions:
            return
        if ret_expr is None:
            for contract_str in self.postconditions:
                self.bugs.append(
                    VerificationBug(
                        function_name=self.current_function,
                        line_number=line_number,
                        bug_type="ContractViolation (Proven)",
                        description=f"Return expression `{ret_code}` violates `@ensures(\"{contract_str}\")`.",
                        counterexample={"return": None},
                        suggested_fix=f"# Ensure function returns a valid value satisfying `{contract_str}`.",
                    )
                )
            return

        prev_result = self.env.get("result")
        self.env["result"] = ret_expr
        for contract_str in self.postconditions:
            contract_ast = ast.parse(contract_str, mode="eval").body
            z3_contract = self._eval_cond(contract_ast)
            if z3_contract is not None:
                bug = self.symbolic_solver.check_postcondition(
                    function_name=self.current_function,
                    line_number=line_number,
                    path_conditions=self.path_conditions,
                    safety_assumptions=self.safety_assumptions,
                    postcondition=z3_contract,
                    contract_str=contract_str,
                    return_code=ret_code,
                    env=self.env,
                    all_postconditions=self.postconditions,
                        param_names=self.current_params,
                        local_exprs=self.local_exprs,
                )
                if bug:
                    self.bugs.append(bug)
        if prev_result is not None:
            self.env["result"] = prev_result
        else:
            del self.env["result"]

    def visit_Raise(self, node: ast.Raise) -> None:
        self._has_returned_on_path = True

    def visit_Return(self, node: ast.Return) -> None:
        self._has_returned_on_path = True
        if node.value:
            ret_expr = self._eval_any(node.value)
            ret_code = ast.unparse(node.value)
            if ret_expr is None:
                self._report_unsupported(node, f"return {ret_code}")
                return
            if self._inline_return_values is not None:
                self._inline_return_values.append((list(self.path_conditions), ret_expr))
                return
            self._verify_postconditions(node.lineno, ret_expr, ret_code)
        else:
            if self._inline_return_values is None:
                self._verify_postconditions(node.lineno, None, "None")

    def _eval_call_expr(self, node: ast.Call) -> Optional[z3.ArithRef]:
        if not isinstance(node.func, ast.Name):
            return None
        fn_name = node.func.id

        if fn_name == "len" and len(node.args) == 1 and isinstance(node.args[0], ast.Name):
            target = self.env.get(node.args[0].id)
            if isinstance(target, SymbolicList):
                return target.length

        if fn_name == "abs" and len(node.args) == 1:
            arg = self._eval_expr(node.args[0])
            if arg is not None:
                return z3.If(arg < 0, -arg, arg)

        if fn_name in ("min", "max") and len(node.args) >= 2:
            eval_args = [self._eval_expr(a) for a in node.args]
            if all(a is not None for a in eval_args):
                acc = eval_args[0]  # type: ignore[assignment]
                for nxt in eval_args[1:]:
                    assert nxt is not None
                    acc = z3.If(nxt < acc, nxt, acc) if fn_name == "min" else z3.If(nxt > acc, nxt, acc)
                return acc

        if fn_name in self._function_defs and fn_name not in self._call_stack:
            callee = self._function_defs[fn_name]
            if len(callee.args.args) == len(node.args):
                evaluated_args = [self._eval_any(a) for a in node.args]
                if any(a is None for a in evaluated_args):
                    return None
                saved_env = self.env
                saved_returned = self._has_returned_on_path
                saved_inline = self._inline_return_values

                self._call_stack.append(fn_name)
                self.env = {
                    param.arg: arg_val
                    for param, arg_val in zip(callee.args.args, evaluated_args)
                }
                self._has_returned_on_path = False
                self._inline_return_values = []

                for stmt in callee.body:
                    if self._has_returned_on_path:
                        break
                    self.visit(stmt)

                branches = self._inline_return_values
                self._call_stack.pop()
                self.env = saved_env
                self._has_returned_on_path = saved_returned
                self._inline_return_values = saved_inline

                if branches:
                    result_expr = branches[-1][1]
                    for path_conds, expr in reversed(branches[:-1]):
                        if path_conds:
                            result_expr = z3.If(z3.And(*path_conds), expr, result_expr)
                        else:
                            result_expr = expr
                    if z3.is_arith(result_expr):
                        return result_expr  # type: ignore[return-value]
        return None

    def _eval_any(self, node: ast.AST) -> Optional[z3.ExprRef]:
        expr = self._eval_expr(node)
        if expr is not None:
            return expr
        return self._eval_cond(node)

    def _eval_expr(self, node: ast.AST) -> Optional[z3.ArithRef]:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return None
            if isinstance(node.value, int):
                return z3.IntVal(node.value)
            if isinstance(node.value, float):
                return z3.RealVal(str(node.value))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            operand = self._eval_expr(node.operand)
            return -operand if operand is not None else None
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
            return self._eval_expr(node.operand)
        if isinstance(node, ast.Name):
            val = self.env.get(node.id)
            if isinstance(val, z3.ExprRef) and z3.is_arith(val):
                return val  # type: ignore[return-value]
            return None
        if isinstance(node, ast.Call):
            return self._eval_call_expr(node)
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            slist = self.env.get(node.value.id)
            idx_expr = self._eval_expr(node.slice)
            if isinstance(slist, SymbolicList) and idx_expr is not None:
                bug = self.symbolic_solver.check_index_bounds(
                    function_name=self.current_function,
                    line_number=node.lineno,
                    path_conditions=self.path_conditions,
                    safety_assumptions=self.safety_assumptions,
                    list_name=slist.name,
                    length_expr=slist.length,
                    index_expr=idx_expr,
                    index_code=ast.unparse(node.slice),
                    env=self.env,
                    postconditions=self.postconditions,
                )
                if bug:
                    self.bugs.append(bug)
                self.safety_assumptions.append(
                    z3.And(idx_expr >= -slist.length, idx_expr < slist.length)
                )
                norm_idx = z3.If(idx_expr < 0, slist.length + idx_expr, idx_expr)
                return z3.Select(slist.array, norm_idx)  # type: ignore[return-value]
            return None
        if isinstance(node, ast.IfExp):
            cond = self._eval_cond(node.test)
            body = self._eval_expr(node.body)
            orelse = self._eval_expr(node.orelse)
            if cond is not None and body is not None and orelse is not None:
                return z3.If(cond, body, orelse)
            return None
        if isinstance(node, ast.BinOp):
            left = self._eval_expr(node.left)
            right = self._eval_expr(node.right)
            if left is None or right is None:
                return None
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Pow):
                return left ** right
            if isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
                divisor_code = ast.unparse(node.right)
                bug = self.symbolic_solver.check_zero_division(
                    function_name=self.current_function,
                    line_number=node.lineno,
                    path_conditions=self.path_conditions,
                    divisor_expr=right,
                    divisor_code=divisor_code,
                    env=self.env,
                    postconditions=self.postconditions,
                )
                if bug:
                    self.bugs.append(bug)
                self.safety_assumptions.append(right != 0)
                if isinstance(node.op, ast.Mod):
                    return python_mod(left, right)
                if isinstance(node.op, ast.FloorDiv):
                    return python_floordiv(left, right)
                return python_truediv(left, right)
        return None

    def _eval_cond(self, node: ast.AST) -> Optional[z3.BoolRef]:
        if isinstance(node, ast.Constant) and isinstance(node.value, bool):
            return z3.BoolVal(node.value)
        if isinstance(node, ast.Name):
            val = self.env.get(node.id)
            if isinstance(val, z3.ExprRef) and z3.is_bool(val):
                return val  # type: ignore[return-value]
            if isinstance(val, z3.ExprRef) and z3.is_arith(val):
                return val != 0
            return None
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            operand = self._eval_cond(node.operand)
            return z3.Not(operand) if operand is not None else None
        if isinstance(node, ast.BoolOp):
            values = [self._eval_cond(v) for v in node.values]
            if any(v is None for v in values):
                return None
            if isinstance(node.op, ast.And):
                return z3.And(*values)  # type: ignore[arg-type]
            if isinstance(node.op, ast.Or):
                return z3.Or(*values)  # type: ignore[arg-type]
        if isinstance(node, ast.Compare):
            clauses: List[z3.BoolRef] = []
            left_node = node.left
            for op, comp_node in zip(node.ops, node.comparators):
                left = self._eval_expr(left_node)
                right = self._eval_expr(comp_node)
                if left is None or right is None:
                    left = self._eval_cond(left_node)  # type: ignore[assignment]
                    right = self._eval_cond(comp_node)  # type: ignore[assignment]
                if left is None or right is None:
                    return None
                if isinstance(op, ast.Eq):
                    clauses.append(left == right)
                elif isinstance(op, ast.NotEq):
                    clauses.append(left != right)
                elif isinstance(op, ast.Lt):
                    clauses.append(left < right)  # type: ignore[operator]
                elif isinstance(op, ast.LtE):
                    clauses.append(left <= right)  # type: ignore[operator]
                elif isinstance(op, ast.Gt):
                    clauses.append(left > right)  # type: ignore[operator]
                elif isinstance(op, ast.GtE):
                    clauses.append(left >= right)  # type: ignore[operator]
                else:
                    return None
                left_node = comp_node
            return z3.And(*clauses) if len(clauses) > 1 else clauses[0]
        return None

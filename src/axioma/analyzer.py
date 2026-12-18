import ast
import re
from typing import Dict, List, Optional
import z3
from axioma.solver import (
    SymbolicSolver,
    VerificationBug,
    python_floordiv,
    python_mod,
)


class SymbolicAnalyzer(ast.NodeVisitor):
    """Walks Python ASTs, isolates proof obligations, and builds path-sensitive symbolic execution."""

    def __init__(self, strict: bool = True) -> None:
        self.strict = strict
        self.bugs: List[VerificationBug] = []
        self.symbolic_solver = SymbolicSolver()
        self.env: Dict[str, z3.ExprRef] = {}
        self.path_conditions: List[z3.BoolRef] = []
        self.safety_assumptions: List[z3.BoolRef] = []
        self.current_function: str = "<module>"
        self.postconditions: List[str] = []
        self._source_lines: List[str] = []
        self._has_returned_on_path: bool = False

    def analyze_source(self, source_code: str) -> List[VerificationBug]:
        self._source_lines = source_code.splitlines()
        tree = ast.parse(source_code)
        self.visit(tree)
        return self.bugs

    def _extract_comment_contracts(self, node: ast.FunctionDef) -> List[str]:
        """Extracts `# @ensures: <expr>` comments preceding or inside a function."""
        contracts: List[str] = []
        start = max(0, node.lineno - 5)
        end = min(len(self._source_lines), getattr(node, "end_lineno", node.lineno))
        pattern = re.compile(r"#\s*@ensures\s*:?\s*(.+)")
        for idx in range(start, end):
            match = pattern.search(self._source_lines[idx])
            if match:
                expr = match.group(1).strip()
                if expr and expr not in contracts:
                    contracts.append(expr)
        return contracts

    def _is_bool_annotation(self, annotation: Optional[ast.AST]) -> bool:
        return isinstance(annotation, ast.Name) and annotation.id == "bool"
    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.current_function = node.name
        self.symbolic_solver = SymbolicSolver()
        self.env = {}
        self.path_conditions = []
        self.safety_assumptions = []
        self.postconditions = []
        self._has_returned_on_path = False

        for decorator in node.decorator_list:
            if (
                isinstance(decorator, ast.Call)
                and isinstance(decorator.func, ast.Name)
                and decorator.func.id == "ensures"
                and decorator.args
                and isinstance(decorator.args[0], ast.Constant)
                and isinstance(decorator.args[0].value, str)
            ):
                self.postconditions.append(decorator.args[0].value)

        for comment_contract in self._extract_comment_contracts(node):
            if comment_contract not in self.postconditions:
                self.postconditions.append(comment_contract)

        for arg in node.args.args:
            if self._is_bool_annotation(arg.annotation):
                self.env[arg.arg] = self.symbolic_solver.declare_bool(arg.arg)
            else:
                self.env[arg.arg] = self.symbolic_solver.declare_int(arg.arg)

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

    def visit_Assign(self, node: ast.Assign) -> None:
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            var_name = node.targets[0].id
            expr = self._eval_any(node.value)
            if expr is not None:
                self.env[var_name] = expr
        else:
            self._report_unsupported(node, ast.unparse(node))

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        if isinstance(node.target, ast.Name):
            bin_op = ast.BinOp(left=node.target, op=node.op, right=node.value)
            ast.copy_location(bin_op, node)
            expr = self._eval_expr(bin_op)
            if expr is not None:
                self.env[node.target.id] = expr
        else:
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
        base_env: Dict[str, z3.ExprRef],
        true_env: Dict[str, z3.ExprRef],
        false_env: Dict[str, z3.ExprRef],
    ) -> Dict[str, z3.ExprRef]:
        """Merges variable states across if/else branches using symbolic z3.If expressions."""
        merged: Dict[str, z3.ExprRef] = {}
        all_keys = set(base_env.keys()) | set(true_env.keys()) | set(false_env.keys())
        for key in all_keys:
            t_val = true_env.get(key)
            f_val = false_env.get(key)
            if t_val is not None and f_val is not None:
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

        self.path_conditions.append(cond)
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
        self.path_conditions.pop()

        self.path_conditions.append(z3.Not(cond))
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
        self.path_conditions.pop()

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
                )
                if bug:
                    self.bugs.append(bug)
        if prev_result is not None:
            self.env["result"] = prev_result
        else:
            del self.env["result"]

    def visit_Return(self, node: ast.Return) -> None:
        self._has_returned_on_path = True
        if node.value:
            ret_expr = self._eval_any(node.value)
            ret_code = ast.unparse(node.value)
            if ret_expr is None:
                self._report_unsupported(node, f"return {ret_code}")
                return
            self._verify_postconditions(node.lineno, ret_expr, ret_code)
        else:
            self._verify_postconditions(node.lineno, None, "None")

    def visit_While(self, node: ast.While) -> None:
        self._report_unsupported(node, "while loop")

    def visit_For(self, node: ast.For) -> None:
        self._report_unsupported(node, "for loop")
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
            if val is not None and z3.is_arith(val):
                return val  # type: ignore[return-value]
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
                return python_floordiv(left, right)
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
                return python_floordiv(left, right)
        return None

    def _eval_cond(self, node: ast.AST) -> Optional[z3.BoolRef]:
        if isinstance(node, ast.Constant) and isinstance(node.value, bool):
            return z3.BoolVal(node.value)
        if isinstance(node, ast.Name):
            val = self.env.get(node.id)
            if val is not None and z3.is_bool(val):
                return val  # type: ignore[return-value]
            if val is not None and z3.is_arith(val):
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

import re
from dataclasses import asdict, dataclass
from typing import Any, Dict, List, Optional
import z3


@dataclass
class VerificationBug:
    function_name: str
    line_number: int
    bug_type: str
    description: str
    counterexample: Dict[str, Any]
    suggested_fix: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class SymbolicList:
    """Represents a symbolic Python list backed by a Z3 Array and a non-negative length."""
    name: str
    array: z3.ArrayRef
    length: z3.ArithRef


def python_floordiv(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Exact Python floor division semantics (rounds toward -infinity) in Z3."""
    if z3.is_real(a) or z3.is_real(b):
        ra = z3.ToReal(a) if z3.is_int(a) else a
        rb = z3.ToReal(b) if z3.is_int(b) else b
        return z3.ToInt(ra / rb)
    q = a / b
    r = a % b
    return z3.If(z3.And(b < 0, r != 0), q - 1, q)


def python_mod(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Exact Python modulo semantics (remainder has same sign as divisor b) in Z3."""
    if z3.is_real(a) or z3.is_real(b):
        ra = z3.ToReal(a) if z3.is_int(a) else a
        rb = z3.ToReal(b) if z3.is_int(b) else b
        q = z3.ToReal(z3.ToInt(ra / rb))
        return ra - q * rb
    r = a % b
    return z3.If(z3.And(b < 0, r != 0), r + b, r)


def python_truediv(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Exact Python `/` real division semantics in Z3."""
    ra = z3.ToReal(a) if z3.is_int(a) else a
    rb = z3.ToReal(b) if z3.is_int(b) else b
    return ra / rb


class SymbolicSolver:
    """Translates symbolic expressions into Z3 constraints with exact Python semantics."""

    def __init__(self) -> None:
        self.solver = z3.Solver()
        self.variables: Dict[str, z3.ExprRef] = {}
        self.bool_vars: set[str] = set()
        self.list_vars: Dict[str, SymbolicList] = {}

    def declare_int(self, name: str) -> z3.ArithRef:
        if name not in self.variables:
            self.variables[name] = z3.Int(name)
        return self.variables[name]  # type: ignore[return-value]

    def declare_real(self, name: str) -> z3.ArithRef:
        if name not in self.variables:
            self.variables[name] = z3.Real(name)
        return self.variables[name]  # type: ignore[return-value]

    def declare_bool(self, name: str) -> z3.BoolRef:
        if name not in self.variables:
            self.variables[name] = z3.Bool(name)
            self.bool_vars.add(name)
        return self.variables[name]  # type: ignore[return-value]

    def declare_list(self, name: str, initial_elems: Optional[List[z3.ArithRef]] = None) -> SymbolicList:
        arr = z3.Array(f"{name}_arr", z3.IntSort(), z3.IntSort())
        if initial_elems is not None:
            for idx, elem in enumerate(initial_elems):
                arr = z3.Store(arr, z3.IntVal(idx), elem)
            length = z3.IntVal(len(initial_elems))
        else:
            length = z3.Int(f"{name}_len")
            self.variables[f"len({name})"] = length
        slist = SymbolicList(name=name, array=arr, length=length)
        self.list_vars[name] = slist
        return slist

    def _eval_z3_scalar(self, model: z3.ModelRef, val: z3.ExprRef, is_bool_hint: bool = False) -> Any:
        if is_bool_hint or z3.is_bool(val):
            return z3.is_true(val)
        if z3.is_int_value(val):
            return val.as_long()
        if z3.is_rational_value(val):
            num = val.numerator_as_long()
            den = val.denominator_as_long()
            return num / den if den != 1 else num
        return str(val)

    def _extract_full_state(self, env: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        model = self.solver.model()
        state: Dict[str, Any] = {}
        for name, var in self.variables.items():
            val = model.eval(var, model_completion=True)
            state[name] = self._eval_z3_scalar(model, val, name in self.bool_vars)

        for list_name, slist in self.list_vars.items():
            len_val = model.eval(slist.length, model_completion=True)
            if z3.is_int_value(len_val):
                n = max(0, min(len_val.as_long(), 8))
                elems = []
                for i in range(n):
                    elem_val = model.eval(z3.Select(slist.array, z3.IntVal(i)), model_completion=True)
                    elems.append(self._eval_z3_scalar(model, elem_val))
                state[list_name] = elems

        if env:
            for local_name, expr in env.items():
                if local_name not in state and local_name != "result" and isinstance(expr, z3.ExprRef):
                    evaluated = model.eval(expr, model_completion=True)
                    state[local_name] = self._eval_z3_scalar(model, evaluated)
        return state

    def _safe_fallback_return(self, postconditions: List[str], reason: str = "Contract or domain violation") -> str:
        """Generates explicit fail-fast exceptions so runtime errors are never silently masked as 0."""
        return f'raise ValueError("{reason}")'

    def _expand_to_params(self, expr_code: str, local_exprs: Optional[Dict[str, str]]) -> str:
        if not local_exprs:
            return expr_code
        expanded = expr_code
        for _ in range(5):
            changed = False
            for var, rhs in local_exprs.items():
                new_exp = re.sub(rf"\b{re.escape(var)}\b", f"({rhs})", expanded)
                if new_exp != expanded:
                    expanded = new_exp
                    changed = True
            if not changed:
                break
        if expanded.startswith("(") and expanded.endswith(")"):
            expanded = expanded[1:-1]
        return expanded

    def _infer_missing_requires(
        self,
        counterexample: Dict[str, Any],
        contract_str: str,
        param_names: Optional[List[str]] = None,
        return_code: str = "result",
        local_exprs: Optional[Dict[str, str]] = None,
    ) -> Optional[str]:
        """Infers candidate @requires preconditions strictly over function parameters."""
        if ">= 0" not in contract_str and "> 0" not in contract_str:
            return None
        op = ">=" if ">= 0" in contract_str else ">"
        allowed = set(param_names) if param_names is not None else None
        inferred: List[str] = []
        for k, v in counterexample.items():
            if k.startswith("len(") or k == "result":
                continue
            if allowed is not None and k not in allowed:
                continue
            if isinstance(v, list) and any(isinstance(x, (int, float)) and not isinstance(x, bool) and (x < 0 if op == ">=" else x <= 0) for x in v):
                inferred.append(f"all(x {op} 0 for x in {k})")
            elif isinstance(v, (int, float)) and not isinstance(v, bool) and (v < 0 if op == ">=" else v <= 0):
                inferred.append(f"{k} {op} 0")
        relational_req = None
        if return_code and return_code != "result":
            param_expr = self._expand_to_params(return_code, local_exprs)
            if param_expr and param_expr != "result":
                relational_req = contract_str.replace("result", param_expr)
        if relational_req:
            for item in inferred:
                if item not in relational_req and "all(" in item:
                    return f"{item} and {relational_req}"
            return relational_req
        if inferred:
            return " and ".join(inferred)
        return None

    def _reduce_contract_guard(
        self,
        contract_str: str,
        return_code: str,
        postconditions: List[str],
    ) -> str:
        """Synthesizes fail-fast guards without silently clamping or masking invalid domain data."""
        fallback = self._safe_fallback_return(postconditions, f"Postcondition violated: {contract_str}")
        guard_expr = contract_str.replace("result", f"({return_code})")
        return f"if not ({guard_expr}):\n    {fallback}"

    def check_branch_feasibility(
        self,
        function_name: str,
        line_number: int,
        path_conditions: List[z3.BoolRef],
    ) -> Optional[VerificationBug]:
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        result = self.solver.check()
        self.solver.pop()

        if result == z3.unsat:
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="UnreachableBranch (Proven)",
                description="Path conditions are mathematically contradictory (UNSAT).",
                counterexample={"status": "No valid input exists"},
                suggested_fix="# Remove dead conditional branch; path constraints are mutually exclusive (UNSAT).",
            )
        return None

    def check_zero_division(
        self,
        function_name: str,
        line_number: int,
        path_conditions: List[z3.BoolRef],
        divisor_expr: z3.ArithRef,
        divisor_code: str = "divisor",
        env: Optional[Dict[str, Any]] = None,
        postconditions: Optional[List[str]] = None,
    ) -> Optional[VerificationBug]:
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        self.solver.add(divisor_expr == 0)

        if self.solver.check() == z3.sat:
            ce = self._extract_full_state(env)
            self.solver.pop()
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="ZeroDivisionError (Proven)",
                description=f"Input state forces `{divisor_code} == 0` at line {line_number}.",
                counterexample=ce,
                suggested_fix=f'if {divisor_code} == 0:\n    raise ValueError("Division by zero: {divisor_code} == 0")',
            )
        self.solver.pop()
        return None

    def check_index_bounds(
        self,
        function_name: str,
        line_number: int,
        path_conditions: List[z3.BoolRef],
        safety_assumptions: List[z3.BoolRef],
        list_name: str,
        length_expr: z3.ArithRef,
        index_expr: z3.ArithRef,
        index_code: str,
        env: Optional[Dict[str, Any]] = None,
        postconditions: Optional[List[str]] = None,
    ) -> Optional[VerificationBug]:
        """Proves whether list indexing `list_name[index_code]` can trigger an IndexError."""
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        for safe_cond in safety_assumptions:
            self.solver.add(safe_cond)
        self.solver.add(z3.Or(index_expr < -length_expr, index_expr >= length_expr))

        if self.solver.check() == z3.sat:
            ce = self._extract_full_state(env)
            self.solver.pop()
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="IndexError (Proven)",
                description=f"Index `{index_code}` out of bounds for `{list_name}` at line {line_number}.",
                counterexample=ce,
                suggested_fix=f'if not (-len({list_name}) <= {index_code} < len({list_name})):\n    raise IndexError("Index out of bounds: {index_code}")',
            )
        self.solver.pop()
        return None

    def check_assertion(
        self,
        function_name: str,
        line_number: int,
        path_conditions: List[z3.BoolRef],
        safety_assumptions: List[z3.BoolRef],
        assertion_expr: z3.BoolRef,
        assertion_code: str,
        env: Optional[Dict[str, Any]] = None,
    ) -> Optional[VerificationBug]:
        """Verifies that an `assert` statement holds under all reachable path conditions."""
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        for safe_cond in safety_assumptions:
            self.solver.add(safe_cond)
        self.solver.add(z3.Not(assertion_expr))

        if self.solver.check() == z3.sat:
            ce = self._extract_full_state(env)
            self.solver.pop()
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="AssertionError (Proven)",
                description=f"Assertion `{assertion_code}` fails at line {line_number}.",
                counterexample=ce,
                suggested_fix=f'if not ({assertion_code}):\n    raise ValueError("Assertion failed: {assertion_code}")',
            )
        self.solver.pop()
        return None

    def check_postcondition(
        self,
        function_name: str,
        line_number: int,
        path_conditions: List[z3.BoolRef],
        safety_assumptions: List[z3.BoolRef],
        postcondition: z3.BoolRef,
        contract_str: str,
        return_code: str = "result",
        env: Optional[Dict[str, Any]] = None,
        all_postconditions: Optional[List[str]] = None,
        param_names: Optional[List[str]] = None,
        local_exprs: Optional[Dict[str, str]] = None,
    ) -> Optional[VerificationBug]:
        """Isolates postcondition proof and synthesizes sound guards."""
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        for safe_cond in safety_assumptions:
            self.solver.add(safe_cond)
        self.solver.add(z3.Not(postcondition))

        if self.solver.check() == z3.sat:
            ce = self._extract_full_state(env)
            self.solver.pop()
            clean_fix = self._reduce_contract_guard(
                contract_str, return_code, all_postconditions or [contract_str]
            )
            inferred_req = self._infer_missing_requires(ce, contract_str, param_names, return_code, local_exprs)
            req_hint = f" Suggested contract: `# @requires: {inferred_req}`." if inferred_req else ""
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="ContractViolation (Proven)",
                description=f"Return expression `{return_code}` violates `@ensures(\"{contract_str}\")`.{req_hint}",
                counterexample=ce,
                suggested_fix=clean_fix,
            )
        self.solver.pop()
        return None

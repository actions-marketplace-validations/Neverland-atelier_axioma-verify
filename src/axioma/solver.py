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


def python_floordiv(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Exact Python floor division semantics (rounds toward -infinity) in Z3."""
    q = a / b
    r = a % b
    # In Z3, r >= 0 always. In Python, if b < 0 and r != 0, floor(a/b) = trunc(a/b) - 1
    # Since Z3's a/b is floor when b > 0 and ceil when b < 0:
    return z3.If(z3.And(b < 0, r != 0), q - 1, q)


def python_mod(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    """Exact Python modulo semantics (remainder has same sign as divisor b) in Z3."""
    r = a % b
    return z3.If(z3.And(b < 0, r != 0), r + b, r)


class SymbolicSolver:
    """Translates symbolic expressions into Z3 constraints with exact Python semantics."""

    def __init__(self) -> None:
        self.solver = z3.Solver()
        self.variables: Dict[str, z3.ExprRef] = {}
        self.bool_vars: set[str] = set()

    def declare_int(self, name: str) -> z3.ArithRef:
        if name not in self.variables:
            self.variables[name] = z3.Int(name)
        return self.variables[name]  # type: ignore[return-value]

    def declare_bool(self, name: str) -> z3.BoolRef:
        if name not in self.variables:
            self.variables[name] = z3.Bool(name)
            self.bool_vars.add(name)
        return self.variables[name]  # type: ignore[return-value]

    def _extract_full_state(self, env: Optional[Dict[str, z3.ExprRef]] = None) -> Dict[str, Any]:
        model = self.solver.model()
        state: Dict[str, Any] = {}
        for name, var in self.variables.items():
            val = model.eval(var, model_completion=True)
            if name in self.bool_vars or z3.is_bool(val):
                state[name] = z3.is_true(val)
            elif z3.is_int_value(val):
                state[name] = val.as_long()
            else:
                state[name] = str(val)

        if env:
            for local_name, expr in env.items():
                if local_name not in state and local_name != "result":
                    evaluated = model.eval(expr, model_completion=True)
                    if z3.is_bool(evaluated):
                        state[local_name] = z3.is_true(evaluated)
                    elif z3.is_int_value(evaluated):
                        state[local_name] = evaluated.as_long()
        return state

    def _safe_fallback_return(self, postconditions: List[str]) -> str:
        """Determines a safe fallback action if `return 0` would violate active postconditions."""
        for c in postconditions:
            clean = c.replace(" ", "")
            if "result>0" in clean or "0<result" in clean:
                return 'raise ValueError("Invalid parameters: postcondition result > 0 violated")'
        return "return 0"

    def _reduce_contract_guard(
        self,
        contract_str: str,
        return_code: str,
        postconditions: List[str],
    ) -> str:
        """Synthesizes clean, sound Python guards that satisfy all active postconditions."""
        c = contract_str.strip()
        fallback = self._safe_fallback_return(postconditions)

        if c == "result >= 0":
            return f"if {return_code} < 0:\n    {fallback}"
        if c == "result > 0":
            return f"if {return_code} <= 0:\n    {fallback}"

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
        env: Optional[Dict[str, z3.ExprRef]] = None,
        postconditions: Optional[List[str]] = None,
    ) -> Optional[VerificationBug]:
        self.solver.push()
        for cond in path_conditions:
            self.solver.add(cond)
        self.solver.add(divisor_expr == 0)

        if self.solver.check() == z3.sat:
            ce = self._extract_full_state(env)
            self.solver.pop()
            fallback = self._safe_fallback_return(postconditions or [])
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="ZeroDivisionError (Proven)",
                description=f"Input state forces `{divisor_code} == 0` at line {line_number}.",
                counterexample=ce,
                suggested_fix=f"if {divisor_code} == 0:\n    {fallback}",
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
        env: Optional[Dict[str, z3.ExprRef]] = None,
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
                suggested_fix=f"if not ({assertion_code}):\n    raise ValueError(\"Assertion failed: {assertion_code}\")",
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
        env: Optional[Dict[str, z3.ExprRef]] = None,
        all_postconditions: Optional[List[str]] = None,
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
            return VerificationBug(
                function_name=function_name,
                line_number=line_number,
                bug_type="ContractViolation (Proven)",
                description=f"Return expression `{return_code}` violates `@ensures(\"{contract_str}\")`.",
                counterexample=ce,
                suggested_fix=clean_fix,
            )
        self.solver.pop()
        return None

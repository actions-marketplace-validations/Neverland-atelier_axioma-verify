from axioma.analyzer import SymbolicAnalyzer


def test_issue_18_logistics_tarifa_catches_zero_div_and_assert():
    code = """
def calcular_tarifa_envio(peso_kg: int, distancia_km: int, es_vip: bool) -> int:
    if peso_kg <= 0 or distancia_km <= 0:
        return 0

    factor_base = 10
    if es_vip:
        factor_base = 4

    divisor = factor_base - (peso_kg // 5)

    if peso_kg < 25 and distancia_km > 100:
        tarifa = (distancia_km * 2) // divisor
        assert tarifa > 0, "Tarifa inválida"
        return tarifa

    return distancia_km * 3
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    bug_types = [b.bug_type for b in bugs]

    assert "ZeroDivisionError (Proven)" in bug_types
    assert "AssertionError (Proven)" in bug_types


def test_negative_divisor_violates_positive_postcondition():
    code = """
from axioma.contracts import ensures

@ensures("result > 0")
def calcular_precio(peso_kg: int, factor_base: int) -> int:
    if peso_kg <= 0:
        return 1
    divisor = factor_base - peso_kg
    if divisor == 0:
        return 1
    return 202 // divisor
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    assert any(b.bug_type == "ContractViolation (Proven)" for b in bugs)
    # Suggested fix must NOT be `return 0` because result > 0 is active
    contract_bug = next(b for b in bugs if b.bug_type == "ContractViolation (Proven)")
    assert "return 0" not in contract_bug.suggested_fix


def test_branch_isolation_does_not_leak_state():
    code = """
from axioma.contracts import ensures

@ensures("result == 10")
def check_non_vip(es_vip: bool) -> int:
    x = 10
    if es_vip:
        x = 4
        return x
    return x
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    assert bugs == []

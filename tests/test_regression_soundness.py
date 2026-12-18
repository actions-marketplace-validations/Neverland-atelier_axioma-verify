from axioma.analyzer import SymbolicAnalyzer

def test_issue_18_logistics_tarifa_catches_zero_div():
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
    ce = bugs[0].counterexample
    assert ce["es_vip"] is True
    assert 20 <= ce["peso_kg"] <= 24
    assert ce["distancia_km"] > 100

def test_assert_failure_when_divisor_negative():
    code = """
def calcular_tarifa_sin_limite_peso(peso_kg: int, distancia_km: int, es_vip: bool) -> int:
    if peso_kg <= 0 or distancia_km <= 0:
        return 0

    factor_base = 4 if es_vip else 10
    divisor = factor_base - (peso_kg // 5)

    if divisor != 0 and distancia_km > 100:
        tarifa = (distancia_km * 2) // divisor
        assert tarifa > 0, "Tarifa inválida"
        return tarifa

    return distancia_km * 3
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    assert any(b.bug_type == "AssertionError (Proven)" for b in bugs)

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
    contract_bug = next(b for b in bugs if b.bug_type == "ContractViolation (Proven)")
    assert "return 0" not in contract_bug.suggested_fix

def test_branch_isolation_does_not_leak_state():
    code = """
from axioma.contracts import ensures

@ensures("es_vip or result == 10")
def check_non_vip(es_vip: bool) -> int:
    x = 10
    if es_vip:
        x = 4
    return x
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    assert bugs == []

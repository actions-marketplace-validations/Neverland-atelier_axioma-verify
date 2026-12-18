from axioma.analyzer import SymbolicAnalyzer
from axioma.issue_reporter import _apply_cegis_patch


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


def test_dead_branch_eliminator_prunes_empty_parent_if():
    code = """
def demo(x: int) -> int:
    if x > 5000:
        if x < 2000:
            return 1
    y = x + 10
    return y
"""
    vulns = [{"bug_type": "UnreachableBranch (Proven)", "line_number": 4}]
    patched = _apply_cegis_patch(code, vulns)
    assert "5000" not in patched
    assert "2000" not in patched
    assert "y = x + 10" in patched


def test_negative_python_indexing_preserved_and_no_silent_clamping():
    from axioma.analyzer import SymbolicAnalyzer
    from axioma.issue_reporter import _apply_cegis_patch

    code = """
# @ensures: result >= 0
def procesar_lote_inventario(items: list[int], idx: int) -> int:
    val = items[idx]
    return val
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    bug_dicts = [b.to_dict() for b in bugs]

    assert any(b["bug_type"] == "IndexError (Proven)" for b in bug_dicts)
    contract_bugs = [b for b in bug_dicts if b["bug_type"] == "ContractViolation (Proven)"]
    assert contract_bugs
    assert "Suggested contract:" in contract_bugs[0]["description"]

    patched = _apply_cegis_patch(code, bug_dicts)
    assert "-len(items) <= idx < len(items)" in patched
    assert "max(0," not in patched
    assert "raise ValueError" in patched

    ns = {}
    exec(patched, ns)
    assert ns["procesar_lote_inventario"]([10, 25], -1) == 25
    try:
        ns["procesar_lote_inventario"]([-9], 0)
        assert False, "Debió lanzar ValueError ante dato negativo"
    except ValueError:
        pass


def test_inferred_requires_excludes_local_variables():
    from axioma.analyzer import SymbolicAnalyzer

    code = """
# @ensures: result >= 0
def liquidar_rendimiento_periodo(retornos: list[int], idx: int, comision: int) -> int:
    bruto = retornos[idx]
    neto = bruto - comision
    return neto
"""
    bugs = [b.to_dict() for b in SymbolicAnalyzer().analyze_source(code)]
    contract_bugs = [b for b in bugs if b["bug_type"] == "ContractViolation (Proven)"]
    assert contract_bugs
    desc = contract_bugs[0]["description"]
    assert "Suggested contract:" in desc
    suggested = desc.split("Suggested contract:")[1]
    assert "bruto" not in suggested
    assert "neto" not in suggested
    assert ("retornos[idx]" in suggested or "all(x >= 0 for x in retornos)" in suggested)

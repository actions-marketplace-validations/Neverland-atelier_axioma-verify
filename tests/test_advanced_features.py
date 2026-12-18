from axioma.analyzer import SymbolicAnalyzer


def test_requires_precondition_prevents_false_positives():
    code = """
from axioma.contracts import requires, ensures

@requires("divisor > 0")
@requires("monto >= 0")
@ensures("result >= 0")
def dividir_seguro(monto: int, divisor: int) -> int:
    return monto // divisor
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(code)
    assert bugs == []


def test_symbolic_list_catches_index_error_and_proves_safe_access():
    unsafe_code = """
def obtener_elemento(items: list[int], idx: int) -> int:
    if len(items) > 0:
        return items[idx]
    return 0
"""
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(unsafe_code)
    assert any(b.bug_type == "IndexError (Proven)" for b in bugs)

    safe_code = """
def obtener_elemento_seguro(items: list[int], idx: int) -> int:
    if 0 <= idx < len(items):
        return items[idx]
    return 0
"""
    safe_bugs = SymbolicAnalyzer().analyze_source(safe_code)
    assert safe_bugs == []


def test_bounded_for_loop_unrolling():
    code = """
# @ensures: result == 10
def suma_acotada() -> int:
    total = 0
    for i in range(5):
        total += i
    return total
"""
    bugs = SymbolicAnalyzer().analyze_source(code)
    assert bugs == []


def test_interprocedural_function_inlining():
    code = """
# @ensures: result >= 0
def aplicar_descuento(precio: int) -> int:
    return max(0, precio - 20)

# @ensures: result >= 0
def total_compra(precio: int, envio: int) -> int:
    if envio < 0:
        return 0
    return aplicar_descuento(precio) + envio
"""
    bugs = SymbolicAnalyzer().analyze_source(code)
    assert bugs == []


def test_tuple_unpacking_and_builtins():
    code = """
# @ensures: result >= 0
def diferencia_absoluta(a: int, b: int) -> int:
    if a < b:
        a, b = b, a
    assert a >= b
    return abs(a - b)
"""
    bugs = SymbolicAnalyzer().analyze_source(code)
    assert bugs == []

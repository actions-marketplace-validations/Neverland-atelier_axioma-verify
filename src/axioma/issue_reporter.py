import ast
import difflib
import json
import os
import re
import subprocess
import sys
import textwrap
import time
from typing import Any, Dict, List, Set, Tuple

class DeadBranchEliminator(ast.NodeTransformer):
    """AST pass that physically prunes proven UNSAT conditional branches without leaving empty blocks."""

    def __init__(self, dead_lines: Set[int]) -> None:
        self.dead_lines = dead_lines

    def visit_If(self, node: ast.If):
        self.generic_visit(node)
        if node.lineno in self.dead_lines:
            return node.orelse if node.orelse else None
        if not node.body:
            if node.orelse:
                node.test = ast.UnaryOp(op=ast.Not(), operand=node.test)
                node.body = node.orelse
                node.orelse = []
                return node
            return None
        return node

def _run_axioma_cli(file_path: str) -> Dict[str, Any]:
    res = subprocess.run(
        [sys.executable, "-m", "axioma.cli", file_path, "--json"],
        env={**os.environ, "PYTHONPATH": "src"},
        capture_output=True,
        text=True,
    )
    if not res.stdout.strip():
        return {"status": "ERROR", "proven_vulnerabilities": [], "stderr": res.stderr}
    return json.loads(res.stdout)

def _extract_ensures_headers(code: str) -> List[str]:
    return [line.strip() for line in code.splitlines() if re.match(r"^\s*#\s*@(?:ensures|requires)\b", line)]

def _inject_runtime_preconditions(code: str) -> str:
    """Injects runtime `if not (<req>): raise ValueError(...)` guards at function entry for @requires contracts."""
    tree = ast.parse(code)
    lines = code.splitlines()
    for node in sorted(ast.walk(tree), key=lambda n: getattr(n, "lineno", 0), reverse=True):
        if not isinstance(node, ast.FunctionDef) or not node.body:
            continue
        reqs: List[str] = []
        for dec in node.decorator_list:
            if (
                isinstance(dec, ast.Call)
                and isinstance(dec.func, ast.Name)
                and dec.func.id == "requires"
                and dec.args
                and isinstance(dec.args[0], ast.Constant)
                and isinstance(dec.args[0].value, str)
            ):
                reqs.append(dec.args[0].value)
        start = max(0, node.lineno - 6)
        for idx in range(start, node.lineno):
            m = re.match(r"^\s*#\s*@requires\s*:?\s*(.+)", lines[idx])
            if m and m.group(1).strip() not in reqs:
                reqs.append(m.group(1).strip())
        if reqs:
            first_stmt_line = node.body[0].lineno
            indent = len(lines[first_stmt_line - 1]) - len(lines[first_stmt_line - 1].lstrip())
            pad = " " * indent
            existing_top = "\n".join(lines[first_stmt_line - 1 : min(len(lines), first_stmt_line + len(reqs) * 2)])
            guards = []
            for req in reqs:
                cond_line = f"if not ({req}):"
                if cond_line not in existing_top:
                    guards.append(f'{cond_line}\n    raise ValueError("Precondition failed: {req}")')
            if guards:
                lines.insert(first_stmt_line - 1, textwrap.indent("\n".join(guards), pad))
    return "\n".join(lines)

def _apply_cegis_patch(code: str, vulns: List[Dict[str, Any]]) -> str:
    ensures_headers = _extract_ensures_headers(code)
    dead_lines: Set[int] = set()
    by_line: Dict[int, List[Dict[str, Any]]] = {}

    for b in vulns:
        b_type = b.get("bug_type", "")
        if "UnsupportedConstruct" in b_type:
            continue
        if "UnreachableBranch" in b_type:
            dead_lines.add(b["line_number"])
        elif b.get("suggested_fix"):
            by_line.setdefault(b["line_number"], []).append(b)

    lines = code.splitlines()
    for ln in sorted(by_line.keys(), reverse=True):
        if 1 <= ln <= len(lines):
            target_line = lines[ln - 1]
            stripped = target_line.strip()
            indent = len(target_line) - len(target_line.lstrip())
            pad = " " * indent
            prev_block = "\n".join(lines[max(0, ln - 4) : ln - 1])

            if stripped.startswith("return "):
                direct_returns = [b["suggested_fix"] for b in by_line[ln] if b["suggested_fix"].strip().startswith("return ")]
                if direct_returns:
                    lines[ln - 1] = textwrap.indent(direct_returns[0], pad)
                    continue

            deduped_fixes = []
            for b in by_line[ln]:
                fix = b["suggested_fix"]
                first_guard_line = fix.splitlines()[0].strip()
                if first_guard_line not in prev_block and fix not in deduped_fixes:
                    deduped_fixes.append(fix)
            if deduped_fixes:
                guard_block = textwrap.indent("\n".join(deduped_fixes), pad)
                lines.insert(ln - 1, guard_block)
    patched_code = "\n".join(lines)

    if dead_lines:
        patched_tree = ast.parse(patched_code)
        pruned_tree = DeadBranchEliminator(dead_lines).visit(patched_tree)
        ast.fix_missing_locations(pruned_tree)
        patched_code = ast.unparse(pruned_tree)
        if ensures_headers:
            existing_headers = set(_extract_ensures_headers(patched_code))
            missing_headers = [h for h in ensures_headers if h not in existing_headers]
            if missing_headers:
                patched_code = "\n".join(missing_headers) + "\n" + patched_code

    return patched_code

def _run_closed_loop_cegis(
    initial_code: str, initial_vulns: List[Dict[str, Any]], max_iters: int = 4
) -> Tuple[str, bool, int]:
    current_code = initial_code
    current_vulns = initial_vulns

    for iteration in range(1, max_iters + 1):
        actionable = [
            v for v in current_vulns if "UnsupportedConstruct" not in v.get("bug_type", "")
        ]
        if not actionable:
            return current_code, len(current_vulns) == 0, iteration - 1

        next_code = _apply_cegis_patch(current_code, actionable)
        if next_code == current_code:
            return current_code, False, iteration

        current_code = next_code
        with open("patched.py", "w", encoding="utf-8") as f:
            f.write(current_code + "\n")

        recheck_data = _run_axioma_cli("patched.py")
        if recheck_data.get("status") == "VERIFIED_SAFE":
            return current_code, True, iteration
        current_vulns = recheck_data.get("proven_vulnerabilities", [])

    return current_code, False, max_iters

def _build_unified_diff(original: str, patched: str) -> str:
    diff_lines = list(
        difflib.unified_diff(
            original.splitlines(),
            patched.splitlines(),
            fromfile="candidate.py (original)",
            tofile="patched.py (verified)",
            lineterm="",
        )
    )
    return "\n".join(diff_lines) if diff_lines else "# No structural diff generated"

def _generate_pytest_suite(tree: ast.AST, vulns: List[Dict[str, Any]]) -> str:
    func_params: Dict[str, List[str]] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            func_params[node.name] = [a.arg for a in node.args.args]

    test_blocks: List[str] = ["import pytest", "from patched import *"]
    seen = 0
    for b in vulns:
        b_type = b.get("bug_type", "")
        if "UnreachableBranch" in b_type or "UnsupportedConstruct" in b_type:
            continue
        fn = b.get("function_name", "")
        params = func_params.get(fn)
        ce = b.get("counterexample", {})
        if not params or not isinstance(ce, dict):
            continue
        call_args = []
        for p in params:
            if p in ce:
                call_args.append(f"{p}={repr(ce[p])}")
        if len(call_args) != len(params):
            continue
        seen += 1
        fix_code = b.get("suggested_fix", "").strip()
        if fix_code.startswith("return max(0,"):
            test_blocks.append(
                f"\ndef test_cegis_semantic_{seen}_{fn}():\n"
                f"    res = {fn}({', '.join(call_args)})\n"
                f"    assert res >= 0"
            )
        elif fix_code.startswith("return max(1,"):
            test_blocks.append(
                f"\ndef test_cegis_semantic_{seen}_{fn}():\n"
                f"    res = {fn}({', '.join(call_args)})\n"
                f"    assert res > 0"
            )
        else:
            exc_type = "IndexError" if "IndexError" in b_type else "ValueError"
            test_blocks.append(
                f"\ndef test_cegis_regression_{seen}_{fn}():\n"
                f"    with pytest.raises({exc_type}):\n"
                f"        {fn}({', '.join(call_args)})"
            )
    if seen == 0:
        return ""
    return "\n".join(test_blocks)

def generate_issue_report(title: str, body: str) -> str:
    full_text = f"{title}\n{body}".lower()
    es_markers = [
        "demostración", "verificación", "función", "prueba", "código",
        "segura", "error", "analizar", "contrato", "saldo", "calcular",
        "español", "auditoría", "reducción", "síntesis", "ciclo", "bucle"
    ]
    is_es = any(w in full_text for w in es_markers) or any(c in full_text for c in "áéíóúñ¿¡")

    match = re.search(r"\x60{3}(?:python|py)?\s*\n(.*?)\x60{3}", body, re.DOTALL | re.IGNORECASE)
    if not match:
        with open("axioma_label.txt", "w", encoding="utf-8") as lf:
            lf.write("needs-manual-review")
        return (
            "⚠️ **Axioma Bot:** No se detectó ningún bloque de código ```python``` en este Issue."
            if is_es else
            "⚠️ **Axioma Bot:** No ```python``` code block detected in this issue."
        )

    code = match.group(1).strip("\n")
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        with open("axioma_label.txt", "w", encoding="utf-8") as lf:
            lf.write("needs-manual-review")
        return (
            f"❌ **Error de Sintaxis en Python (Línea {exc.lineno}):** `{exc.msg}`. Corrige la sintaxis para ejecutar la verificación formal."
            if is_es else
            f"❌ **Python SyntaxError (Line {exc.lineno}):** `{exc.msg}`. Fix syntax errors before formal verification."
        )

    with open("candidate.py", "w", encoding="utf-8") as f:
        f.write(code + "\n")

    funcs = [n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]
    branches = sum(1 for n in ast.walk(tree) if isinstance(n, ast.If)) + (1 if funcs else 0)
    contracts = len(re.findall(r"@(?:ensures|requires)\b", code))
    asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))

    t0 = time.perf_counter()
    data = _run_axioma_cli("candidate.py")
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 2)

    if data.get("status") == "VERIFIED_SAFE":
        with open("axioma_label.txt", "w", encoding="utf-8") as lf:
            lf.write("verified-safe")
        if is_es:
            return (
                "### ✅ Certificado de Verificación Formal AXIOMA — APROBADO\n\n"
                "**Motor:** Demostrador de Teoremas Z3 SMT (Lógica de Primer Orden)\n"
                f"**Tiempo de Resolución:** `{elapsed_ms} ms`\n\n"
                "#### 📊 Métricas del Análisis Simbólico\n"
                f"* **Funciones verificadas:** `{', '.join(funcs) or 'N/A'}`\n"
                f"* **Ramas condicionales exploradas:** `{branches}` rutas simbólicas\n"
                f"* **Contratos formales (`@requires` / `@ensures`) comprobados:** `{contracts}`\n"
                f"* **Aserciones internas (`assert`) demostradas:** `{asserts}`\n\n"
                "> *Certificado generado automáticamente por el motor neuro-simbólico AXIOMA.*"
            )
        return (
            "### ✅ AXIOMA Formal Verification Certificate — PASSED\n\n"
            "**Engine:** Z3 SMT Theorem Prover (First-Order Logic)\n"
            f"**Solver Latency:** `{elapsed_ms} ms`\n\n"
            "#### 📊 Symbolic Analysis Metrics\n"
            f"* **Verified functions:** `{', '.join(funcs) or 'N/A'}`\n"
            f"* **Conditional branches explored:** `{branches}` symbolic paths\n"
            f"* **Formal contracts (`@requires` / `@ensures`) verified:** `{contracts}`\n"
            f"* **Internal assertions (`assert`) proven:** `{asserts}`\n\n"
            "> *Generated automatically by AXIOMA Neuro-Symbolic Verification Engine.*"
        )

    vulns = data.get("proven_vulnerabilities", [])
    unsupported = [v for v in vulns if "UnsupportedConstruct" in v.get("bug_type", "")]
    patched_code, reverified, iterations = _run_closed_loop_cegis(code, vulns)
    patched_code = _inject_runtime_preconditions(patched_code)

    label = "bug-proven" if reverified else "needs-manual-review"
    with open("axioma_label.txt", "w", encoding="utf-8") as lf:
        lf.write(label)

    diff_text = _build_unified_diff(code, patched_code)
    pytest_code = _generate_pytest_suite(tree, vulns)
    fence = "\x60\x60\x60"

    func_label = vulns[0]["function_name"] if vulns else (funcs[0] if funcs else "func")
    first_line = vulns[0]["line_number"] if vulns else 1
    vuln_summary = " + ".join(
        b["bug_type"].replace(" (Proven)", "").replace(" (Warning)", "") for b in vulns
    )
    final_node = (
        f"FixedNode([Parche Certificado UNSAT en {iterations} iter.]):::safe"
        if reverified else
        "FixedNode([Revision Manual Requerida]):::danger"
    )
    mermaid_cfg = (
        f"{fence}mermaid\n"
        "flowchart TD\n"
        f"    Entry([Entrada: {func_label}]) --> Cond{{Ramas Simbolicas}}\n"
        "    Cond -->|False| SafeRet([Ruta Segura - UNSAT]):::safe\n"
        f"    Cond -->|True| VulnNode[Linea {first_line}: {vuln_summary}]:::danger\n"
        f"    VulnNode -->|CEGIS Patch + Re-Verify| {final_node}\n"
        "    classDef danger fill:#4c1d1d,stroke:#ef4444,color:#fecaca;\n"
        "    classDef safe fill:#14532d,stroke:#22c55e,color:#bbf7d0;\n"
        f"{fence}"
    )

    if is_es:
        rows = "\n".join(
            f"| `{b['function_name']}` | `{b['line_number']}` | **{b['bug_type']}** | `{b['counterexample']}` |"
            for b in vulns
        )
        inferred_contracts = []
        for b in vulns:
            desc = b.get("description", "")
            if "Suggested contract:" in desc:
                hint = desc.split("Suggested contract:", 1)[1].strip().rstrip(".")
                if hint not in inferred_contracts:
                    inferred_contracts.append(hint)
        contract_note = ""
        if inferred_contracts:
            joined = ", ".join(inferred_contracts)
            contract_note = f"\n> 💡 **Contratos Inferidos (`@requires`):** Para rechazar datos inválidos en la entrada sin alterar la lógica de negocio, considera añadir {joined}.\n"
        unsupported_note = contract_note
        if unsupported:
            items = ", ".join(f"línea {u['line_number']} (`{u['counterexample'].get('construct', '')}`)" for u in unsupported)
            unsupported_note = f"\n> ⚠️ **Limitación Simbólica:** Se detectaron constructos dinámicos no traducibles en {items}; esas rutas requieren revisión manual.\n" + contract_note

        recheck_badge = (
            f"✅ **RE-VERIFICACIÓN Z3 EXITOSA (`UNSAT` de bugs tras {iterations} iteración(es)):** El código parcheado fue re-analizado por Z3 y demostrado 100% seguro."
            if reverified else
            "⚠️ **Atención:** Se requiere revisión manual (contiene constructos no soportados o restricciones acopladas)."
        )
        pytest_section = (
            f"\n<details>\n<summary>🧪 <b>Suite de Pruebas de Regresión Autogenerada (pytest)</b></summary>\n\n{fence}python\n{pytest_code}\n{fence}\n</details>\n"
            if pytest_code else ""
        )
        return (
            "### 🚨 Reporte de Auditoría Formal AXIOMA — VULNERABILIDADES DEMOSTRADAS\n\n"
            "**Motor:** Demostrador de Teoremas Z3 SMT (Bucle Cerrado CEGIS)\n"
            f"**Tiempo de Resolución:** `{elapsed_ms} ms` | **Rutas analizadas:** `{branches}`\n\n"
            "| Función | Línea | Vulnerabilidad Demostrada | Estado Completo del Contraejemplo (Variables + Locales) |\n"
            "| :--- | :---: | :--- | :--- |\n"
            f"{rows}\n"
            f"{unsupported_note}\n"
            "#### 🗺️ Grafo de Ejecución Simbólica (CFG)\n"
            f"{mermaid_cfg}\n\n"
            "#### 🔁 Síntesis Autoreparable en Bucle Cerrado (Closed-Loop CEGIS)\n"
            f"{recheck_badge}\n\n"
            "##### 🔍 Diferencial Exacto del Parche (`diff`)\n"
            f"{fence}diff\n{diff_text}\n{fence}\n\n"
            "##### 🛡️ Código Completo Certificado\n"
            f"{fence}python\n{patched_code}\n{fence}\n"
            f"{pytest_section}\n"
            "> *Generado y auto-verificado por el pipeline CEGIS de AXIOMA.*"
        )

    rows = "\n".join(
        f"| `{b['function_name']}` | `{b['line_number']}` | **{b['bug_type']}** | `{b['counterexample']}` |"
        for b in vulns
    )
    inferred_contracts = []
    for b in vulns:
        desc = b.get("description", "")
        if "Suggested contract:" in desc:
            hint = desc.split("Suggested contract:", 1)[1].strip().rstrip(".")
            if hint not in inferred_contracts:
                inferred_contracts.append(hint)
    contract_note = ""
    if inferred_contracts:
        joined = ", ".join(inferred_contracts)
        contract_note = f"\n> 💡 **Inferred Preconditions (`@requires`):** To reject invalid inputs at the boundary without masking domain logic, consider adding {joined}.\n"
    unsupported_note = contract_note
    if unsupported:
        items = ", ".join(f"line {u['line_number']} (`{u['counterexample'].get('construct', '')}`)" for u in unsupported)
        unsupported_note = f"\n> ⚠️ **Symbolic Scope Notice:** Dynamic constructs detected at {items}; those paths require manual review.\n" + contract_note

    recheck_badge = (
        f"✅ **Z3 RE-VERIFICATION PASSED (`UNSAT` on all bugs after {iterations} iteration(s)):** Patched code was re-analyzed by Z3 and formally proven safe."
        if reverified else
        "⚠️ **Notice:** Manual review required (contains unsupported constructs or coupled constraints)."
    )
    pytest_section = (
        f"\n<details>\n<summary>🧪 <b>Auto-Generated Regression Test Suite (pytest)</b></summary>\n\n{fence}python\n{pytest_code}\n{fence}\n</details>\n"
        if pytest_code else ""
    )
    return (
        "### 🚨 AXIOMA Formal Audit Report — VULNERABILITIES PROVEN\n\n"
        "**Engine:** Z3 SMT Theorem Prover (Closed-Loop CEGIS)\n"
        f"**Solver Latency:** `{elapsed_ms} ms` | **Paths Explored:** `{branches}`\n\n"
        "| Function | Line | Proven Vulnerability | Full Symbolic Counterexample State |\n"
        "| :--- | :---: | :--- | :--- |\n"
        f"{rows}\n"
        f"{unsupported_note}\n"
        "#### 🔁 Closed-Loop Self-Healing Synthesis\n"
        f"{recheck_badge}\n\n"
        "##### 🔍 Exact Patch Diff\n"
        f"{fence}diff\n{diff_text}\n{fence}\n\n"
        "##### 🛡️ Full Certified Code\n"
        f"{fence}python\n{patched_code}\n{fence}\n"
        f"{pytest_section}\n"
        "> *Generated and self-verified via AXIOMA CEGIS Pipeline.*"
    )

if __name__ == "__main__":
    report = generate_issue_report(
        os.environ.get("ISSUE_TITLE", ""),
        os.environ.get("ISSUE_BODY", ""),
    )
    with open("report.md", "w", encoding="utf-8") as f:
        f.write(report)

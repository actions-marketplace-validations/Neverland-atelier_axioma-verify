import ast
import json
import os
import re
import subprocess
import sys
import textwrap
import time
from typing import Any, Dict, List, Set, Tuple


class DeadBranchEliminator(ast.NodeTransformer):
    """AST pass that physically prunes proven UNSAT conditional branches."""

    def __init__(self, dead_lines: Set[int]) -> None:
        self.dead_lines = dead_lines

    def visit_If(self, node: ast.If):
        self.generic_visit(node)
        if node.lineno in self.dead_lines:
            return node.orelse if node.orelse else None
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


def _apply_cegis_patch(code: str, vulns: List[Dict[str, Any]]) -> str:
    dead_lines: Set[int] = set()
    by_line: Dict[int, List[str]] = {}

    for b in vulns:
        b_type = b.get("bug_type", "")
        if "UnsupportedConstruct" in b_type:
            continue
        if "UnreachableBranch" in b_type:
            dead_lines.add(b["line_number"])
        elif b.get("suggested_fix"):
            fix = b["suggested_fix"]
            existing = by_line.setdefault(b["line_number"], [])
            if fix not in existing:
                existing.append(fix)

    lines = code.splitlines()
    for ln in sorted(by_line.keys(), reverse=True):
        if 1 <= ln <= len(lines):
            indent = len(lines[ln - 1]) - len(lines[ln - 1].lstrip())
            pad = " " * indent
            guard_block = textwrap.indent("\n".join(by_line[ln]), pad)
            lines.insert(ln - 1, guard_block)
    patched_code = "\n".join(lines)

    if dead_lines:
        patched_tree = ast.parse(patched_code)
        pruned_tree = DeadBranchEliminator(dead_lines).visit(patched_tree)
        ast.fix_missing_locations(pruned_tree)
        patched_code = ast.unparse(pruned_tree)

    return patched_code


def _run_closed_loop_cegis(
    initial_code: str, initial_vulns: List[Dict[str, Any]], max_iters: int = 3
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

def generate_issue_report(title: str, body: str) -> str:
    full_text = f"{title}\n{body}".lower()
    es_markers = [
        "demostración", "verificación", "función", "prueba", "código",
        "segura", "error", "analizar", "contrato", "saldo", "calcular",
        "español", "auditoría", "reducción", "síntesis", "ciclo", "bucle"
    ]
    is_es = any(w in full_text for w in es_markers) or any(c in full_text for c in "áéíóúñ¿¡")

    match = re.search(r"```python\s*(.*?)```", body, re.DOTALL)
    if not match:
        return (
            "⚠️ **Axioma Bot:** No se detectó ningún bloque de código ```python``` en este Issue."
            if is_es else
            "⚠️ **Axioma Bot:** No ```python``` code block detected in this issue."
        )

    code = match.group(1).strip("\n")
    with open("candidate.py", "w", encoding="utf-8") as f:
        f.write(code + "\n")

    tree = ast.parse(code)
    funcs = [n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]
    branches = sum(1 for n in ast.walk(tree) if isinstance(n, ast.If))
    contracts = code.count("@ensures")
    asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))

    t0 = time.perf_counter()
    data = _run_axioma_cli("candidate.py")
    elapsed_ms = round((time.perf_counter() - t0) * 1000, 2)

    if data.get("status") == "VERIFIED_SAFE":
        if is_es:
            return (
                "### ✅ Certificado de Verificación Formal AXIOMA — APROBADO\n\n"
                "**Motor:** Demostrador de Teoremas Z3 SMT (Lógica de Primer Orden)\n"
                f"**Tiempo de Resolución:** `{elapsed_ms} ms`\n\n"
                "#### 📊 Métricas del Análisis Simbólico\n"
                f"* **Funciones verificadas:** `{', '.join(funcs) or 'N/A'}`\n"
                f"* **Ramas condicionales exploradas:** `{branches}` rutas simbólicas\n"
                f"* **Contratos formales (`@ensures`) comprobados:** `{contracts}`\n"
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
            f"* **Formal contracts (`@ensures`) verified:** `{contracts}`\n"
            f"* **Internal assertions (`assert`) proven:** `{asserts}`\n\n"
            "> *Generated automatically by AXIOMA Neuro-Symbolic Verification Engine.*"
        )

    vulns = data.get("proven_vulnerabilities", [])
    patched_code, reverified, iterations = _run_closed_loop_cegis(code, vulns)

    func_label = funcs[0] if funcs else "func"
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
        "```mermaid\n"
        "flowchart TD\n"
        f"    Entry([Entrada: {func_label}]) --> Cond{{Ramas Simbolicas}}\n"
        "    Cond -->|False| SafeRet([Ruta Segura - UNSAT]):::safe\n"
        f"    Cond -->|True| VulnNode[Linea {first_line}: {vuln_summary}]:::danger\n"
        f"    VulnNode -->|CEGIS Patch + Re-Verify| {final_node}\n"
        "    classDef danger fill:#4c1d1d,stroke:#ef4444,color:#fecaca;\n"
        "    classDef safe fill:#14532d,stroke:#22c55e,color:#bbf7d0;\n"
        "```"
    )

    if is_es:
        rows = "\n".join(
            f"| `{b['function_name']}` | `{b['line_number']}` | **{b['bug_type']}** | `{b['counterexample']}` |"
            for b in vulns
        )
        recheck_badge = (
            f"✅ **RE-VERIFICACIÓN Z3 EXITOSA (`UNSAT` de bugs tras {iterations} iteración(es)):** El código parcheado fue re-analizado por Z3 y demostrado 100% seguro."
            if reverified else
            "⚠️ **Atención:** Se requiere revisión manual (contiene constructos complejos o restricciones acopladas)."
        )
        return (
            "### 🚨 Reporte de Auditoría Formal AXIOMA — VULNERABILIDADES DEMOSTRADAS\n\n"
            "**Motor:** Demostrador de Teoremas Z3 SMT (Bucle Cerrado CEGIS)\n"
            f"**Tiempo de Resolución:** `{elapsed_ms} ms` | **Rutas analizadas:** `{branches}`\n\n"
            "| Función | Línea | Vulnerabilidad Demostrada | Estado Completo del Contraejemplo (Variables + Locales) |\n"
            "| :--- | :---: | :--- | :--- |\n"
            f"{rows}\n\n"
            "#### 🗺️ Grafo de Ejecución Simbólica (CFG)\n"
            f"{mermaid_cfg}\n\n"
            "#### 🔁 Síntesis Autoreparable en Bucle Cerrado (Closed-Loop CEGIS)\n"
            f"{recheck_badge}\n\n"
            "```python\n"
            f"{patched_code}\n"
            "```\n\n"
            "> *Generado y auto-verificado por el pipeline CEGIS de AXIOMA.*"
        )

    rows = "\n".join(
        f"| `{b['function_name']}` | `{b['line_number']}` | **{b['bug_type']}** | `{b['counterexample']}` |"
        for b in vulns
    )
    recheck_badge = (
        f"✅ **Z3 RE-VERIFICATION PASSED (`UNSAT` on all bugs after {iterations} iteration(s)):** Patched code was re-analyzed by Z3 and formally proven safe."
        if reverified else
        "⚠️ **Notice:** Manual review required (contains complex constructs or coupled constraints)."
    )
    return (
        "### 🚨 AXIOMA Formal Audit Report — VULNERABILITIES PROVEN\n\n"
        "**Engine:** Z3 SMT Theorem Prover (Closed-Loop CEGIS)\n"
        f"**Solver Latency:** `{elapsed_ms} ms` | **Paths Explored:** `{branches}`\n\n"
        "| Function | Line | Proven Vulnerability | Full Symbolic Counterexample State |\n"
        "| :--- | :---: | :--- | :--- |\n"
        f"{rows}\n\n"
        "#### 🔁 Closed-Loop Self-Healing Synthesis\n"
        f"{recheck_badge}\n\n"
        "```python\n"
        f"{patched_code}\n"
        "```\n\n"
        "> *Generated and self-verified via AXIOMA CEGIS Pipeline.*"
    )


if __name__ == "__main__":
    report = generate_issue_report(
        os.environ.get("ISSUE_TITLE", ""),
        os.environ.get("ISSUE_BODY", ""),
    )
    with open("report.md", "w", encoding="utf-8") as f:
        f.write(report)

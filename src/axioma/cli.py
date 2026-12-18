import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List
from rich.console import Console
from rich.markup import escape
from rich.panel import Panel
from rich.table import Table
from axioma.analyzer import SymbolicAnalyzer


def _format_counterexample(ce: Dict[str, Any]) -> str:
    if not ce:
        return "-"
    items = list(ce.items())
    parts: List[str] = []
    for idx, (k, v) in enumerate(items):
        raw = escape(f"{k} = {v}")
        is_root = (
            idx == len(items) - 1 and len(items) > 1
            or k in ("result", "status")
            or (isinstance(v, (int, float)) and not isinstance(v, bool) and v <= 0)
        )
        if is_root:
            parts.append(f"[bold bright_yellow]{raw}[/bold bright_yellow]")
        else:
            parts.append(raw)
    return ", ".join(parts)


def _build_sarif(file_path: str, bugs: List[Any]) -> Dict[str, Any]:
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for bug in bugs:
        b = bug.to_dict()
        rule_id = b["bug_type"].split(" ")[0]
        if rule_id not in rules:
            rules[rule_id] = {
                "id": rule_id,
                "shortDescription": {"text": f"AXIOMA Formal Verification: {rule_id}"},
            }
        ce_str = ", ".join(f"{k}={v}" for k, v in b.get("counterexample", {}).items())
        results.append({
            "ruleId": rule_id,
            "level": "error",
            "message": {
                "text": f"{b['description']} Counterexample: {{{ce_str}}}"
            },
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": file_path},
                        "region": {"startLine": max(1, int(b["line_number"]))},
                    }
                }
            ],
        })
    return {
        "$schema": "https://schemastore.org",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "AXIOMA",
                        "informationUri": "https://github.com",
                        "rules": list(rules.values()),
                    }
                },
                "results": results,
            }
        ],
    }


def verify_file(
    file_path: str,
    output_format: str = "table",
    no_color: bool = False,
) -> None:
    console = Console(no_color=no_color)
    path = Path(file_path)
    if not path.exists():
        if output_format == "json":
            print(json.dumps({"error": f"File '{file_path}' not found"}))
        elif output_format == "sarif":
            print(json.dumps(_build_sarif(file_path, []), indent=2))
        else:
            console.print(f"[bold red]Error:[/bold red] File '{file_path}' not found.")
        sys.exit(1)

    t0 = time.perf_counter()
    source = path.read_text(encoding="utf-8")
    analyzer = SymbolicAnalyzer()
    bugs = analyzer.analyze_source(source)
    elapsed = time.perf_counter() - t0

    if output_format == "json":
        certificate = {
            "target": file_path,
            "engine": "Z3 Theorem Prover",
            "elapsed_seconds": round(elapsed, 4),
            "status": "FAILED" if bugs else "VERIFIED_SAFE",
            "proven_vulnerabilities": [b.to_dict() for b in bugs],
        }
        print(json.dumps(certificate, indent=2))
        sys.exit(1 if bugs else 0)

    if output_format == "sarif":
        print(json.dumps(_build_sarif(file_path, bugs), indent=2))
        sys.exit(1 if bugs else 0)

    console.print(
        Panel.fit(
            f"[bold cyan]AXIOMA[/bold cyan] - Neuro-Symbolic Formal Verifier\n"
            f"Target: [yellow]{file_path}[/yellow] | Engine: [green]Z3 Theorem Prover[/green]",
            border_style="cyan",
        )
    )

    if not bugs:
        console.print(
            f"[bold green]✔ 0 vulnerabilities proven in {elapsed:.2f}s[/bold green] "
            "— All contracts & paths mathematically verified."
        )
        return

    table = Table(
        title="Proven Logic & Contract Vulnerabilities",
        border_style="red",
        show_lines=True,
    )
    table.add_column("Function", style="cyan", no_wrap=True)
    table.add_column("Line", style="magenta", justify="right")
    table.add_column("Vulnerability", style="bold red")
    table.add_column("Mathematical Counterexample", style="yellow")

    for bug in bugs:
        table.add_row(
            bug.function_name,
            str(bug.line_number),
            bug.bug_type,
            _format_counterexample(bug.counterexample),
        )

    console.print(table)
    noun = "vulnerability" if len(bugs) == 1 else "vulnerabilities"
    console.print(
        f"[bold red]✖ {len(bugs)} {noun} proven in {elapsed:.2f}s[/bold red]"
    )
    sys.exit(1)


def main() -> None:
    parser = argparse.ArgumentParser(
        prog="axioma",
        description="AXIOMA - Neuro-Symbolic Formal Verifier for Python",
    )
    parser.add_argument("file", help="Path to the Python file to verify")
    parser.add_argument(
        "--format",
        choices=["table", "json", "sarif"],
        default="table",
        help="Output format (default: table)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Alias for --format json",
    )
    parser.add_argument(
        "--no-color",
        action="store_true",
        help="Disable ANSI color output for CI logs",
    )
    args = parser.parse_args()
    fmt = "json" if args.json else args.format
    verify_file(args.file, output_format=fmt, no_color=args.no_color)


if __name__ == "__main__":
    main()

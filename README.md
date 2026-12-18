# AXIOMA — Neuro-Symbolic Formal Verification Engine

🌐 **English** | 🇪🇸 **[Leer en Español](README.es.md)**

**Axioma** is a neuro-symbolic static analyzer that formally verifies Python code—specifically targeting subtle logical hallucinations, edge-case runtime crashes, and contract violations introduced by Large Language Models (LLMs) or human refactors. Instead of relying on heuristic linting or random fuzzing, Axioma translates Python Abstract Syntax Trees (AST) into first-order logic constraints and uses Microsoft Research's **Z3 Theorem Prover** to mathematically prove vulnerabilities before runtime.

---

## Why Axioma? (Comparison)

| Capability | Traditional Linters (Pylint/Ruff) | Type Checkers (Mypy) | Unit Testing (Pytest) | **AXIOMA (Z3 SMT)** |
| :--- | :---: | :---: | :---: | :---: |
| Syntax & Style Checks | Yes | Partial | No | Yes |
| Static Type Safety | No | Yes | No | Yes |
| **Mathematical Counterexample Generation** | No | No | Manual | **Automated (SMT)** |
| **Dead / Contradictory Branch Proof (`UNSAT`)** | Basic | No | No | **Formal Proof** |
| **Design-by-Contract (`@requires` / `@ensures`)** | No | No | Runtime Only | **Static Formal Proof** |
| **Precondition Inference & Pytest Export** | No | No | No | **Automated** |

---

## Engineering Honesty & Design Boundaries

Axioma is built around **mathematical soundness and semantic fidelity**, not cosmetic code rewriting. To maintain full trust in production codebases, Axioma enforces strict boundaries:

| What AXIOMA Guarantees (By Design) | What AXIOMA Does NOT Do (By Principle) |
| :--- | :--- |
| **Exhaustive Symbolic Proofs on Pure Logic:** Explores all execution paths across supported AST constructs using Z3 SMT solving. | **No Silent Data Masking:** Never wraps return values in `max(0, ...)` or swallows exceptions just to artificially satisfy an `@ensures` contract. |
| **Native Python Semantics Fidelity:** Preserves valid Python behavior—such as negative sequence indexing (`-len(items) <= idx < len(items)`)—unless explicitly restricted by `@requires`. | **No Guessed Business Rules:** Will not invent domain constraints that are not written in the contract or language specification. |
| **Fail-Fast Guards & `@requires` Inference:** When an input violates a postcondition (e.g., negative inventory items), Axioma proposes explicit `@requires` preconditions and fail-fast `ValueError` guards. | **No Side-Effect / External I/O Verification:** Does not symbolically execute network calls, database queries, filesystem state, or opaque C-extensions. |
| **Reproducible `pytest` & SARIF 2.1.0 Output:** Converts every proven Z3 counterexample into copy-pasteable regression tests and GitHub Code Scanning annotations. | **No Unverified LLM Patches:** Every synthesized CEGIS patch is re-verified by Z3 before being emitted. |

---

## Architecture & CEGIS Pipeline

```mermaid
flowchart TD
    A[Python Source / AI Code] --> B[AST & Contract Extractor]
    B --> C[Symbolic Execution Engine]
    C -->|Constraints, @requires & @ensures| D[Z3 SMT Theorem Prover]
    D -->|SAT: Counterexample Found| E[Formal Vulnerability Certificate + Pytest]
    D -->|UNSAT: Impossible Path| F[Dead Branch Alert]
    D -->|All Paths Safe| G[✔ Formally Verified]
    E -->|Fail-Fast Guard & @requires Inference| A
```

---

## Quickstart & CLI Modes

```bash
pip install -r requirements.txt

# 1. Run formal verification on vulnerable AI-generated code
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py

# 2. Export SARIF 2.1.0 report for GitHub Code Scanning / Pull Request annotations
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py --format sarif

# 3. Export machine-readable CEGIS certificate (with --no-color support for CI logs)
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py --format json --no-color

# 4. Verify mathematically patched implementation
PYTHONPATH=src python3 -m axioma.cli examples/verified_safe_code.py
```

### Sample Output (`examples/buggy_ai_code.py`)
```text
╭─────────────────────────────────────────────────────────────────────────────╮
│ AXIOMA - Neuro-Symbolic Formal Verifier                                     │
│ Target: examples/buggy_ai_code.py | Engine: Z3 Theorem Prover               │
╰─────────────────────────────────────────────────────────────────────────────╯
                     Proven Logic & Contract Vulnerabilities
┏━━━━━━━━━━━━━━━━━━━━━━━━━┳━━━━━━┳━━━━━━━━━━━━━━━━━━━━━━━━━━┳━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓
┃ Function                ┃ Line ┃ Vulnerability            ┃ Mathematical Counterexample        ┃
┡━━━━━━━━━━━━━━━━━━━━━━━━━╇━━━━━━╇━━━━━━━━━━━━━━━━━━━━━━━━━━╇━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┩
│ calculate_risk_ratio    │    8 │ ZeroDivisionError        │ assets = 101, liabilities = 56,    │
│                         │      │ (Proven)                 │ buffer = 11, adjusted_divisor = 0  │
├─────────────────────────┼──────┼──────────────────────────┼────────────────────────────────────┤
│ validate_loan_eligibility│   15 │ UnreachableBranch        │ status = No valid input exists     │
│                         │      │ (Proven)                 │                                    │
├─────────────────────────┼──────┼──────────────────────────┼────────────────────────────────────┤
│ apply_discount          │   24 │ ContractViolation        │ price = 1, coupon = 2              │
│                         │      │ (Proven)                 │                                    │
└─────────────────────────┴──────┴──────────────────────────┴────────────────────────────────────┘
✖ 3 vulnerabilities proven in 0.02s
```

---

## Running the Test Suite
```bash
PYTHONPATH=src pytest -v
```

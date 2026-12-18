# AXIOMA — Motor de Verificación Formal Neuro-Simbólica

🌐 **[Read in English](README.md)** | 🇪🇸 **Español**

**Axioma** es un analizador estático neuro-simbólico que verifica formalmente código en Python, diseñado específicamente para detectar alucinaciones lógicas sutiles, fallos en casos límite y violaciones de contratos introducidas por Modelos de Lenguaje Grandes (LLMs) o refactorizaciones humanas. En lugar de depender de linters heurísticos o pruebas aleatorias, Axioma traduce los Árboles de Sintaxis Abstracta (AST) de Python a restricciones de lógica de primer orden y utiliza el demostrador de teoremas **Z3 de Microsoft Research** para demostrar matemáticamente vulnerabilidades antes de ejecutar el código.

---

### ¿Por qué Axioma? (Comparativa)

| Capacidad | **AXIOMA (Z3 SMT)** | Linters (Pylint/Ruff) | Tipos (Mypy) | Pruebas (Pytest) |
| :--- | :--- | :---: | :---: | :---: |
| **Revisión de Sintaxis y Estilo** | **Sí** | Sí | Parcial | — |
| **Seguridad Estática de Tipos** | **Sí** | — | Sí | — |
| **Generación Matemática de Contraejemplos** | **Automatizada (SMT)** | — | — | Manual |
| **Demostración de Ramas Imposibles (`UNSAT`)** | **Demostración Formal** | Básica | — | — |
| **Diseño por Contratos (`@requires` / `@ensures`)** | **Demostración Estática** | — | — | Solo en Ejecución |
| **Inferencia de `@requires` y Exportación a Pytest** | **Automatizada** | — | — | — |

---

## Honestidad Técnica y Límites de Diseño

Axioma está diseñado bajo principios de **solidez matemática y fidelidad semántica**, evitando parches cosméticos que oculten errores reales. Para garantizar confianza absoluta en código crítico, Axioma respeta fronteras estrictas:

| Lo que AXIOMA Garantiza (Por Diseño) | Lo que AXIOMA NO Hace (Por Principio) |
| :--- | :--- |
| **Pruebas Simbólicas Exhaustivas en Lógica Pura:** Explora todos los caminos posibles sobre los constructos AST soportados mediante Z3 SMT. | **No Enmascara Datos Silenciosamente:** Jamás envuelve retornos en `max(0, ...)` ni silencia excepciones para forzar artificialmente un `@ensures`. |
| **Fidelidad a la Semántica Nativa de Python:** Respeta el comportamiento estándar del lenguaje —incluidos índices negativos (`-len(items) <= idx < len(items)`)— salvo restricción explícita en `@requires`. | **No Adivina Reglas de Negocio:** No inventa restricciones de dominio que no estén escritas en el contrato o en la especificación del lenguaje. |
| **Guardas Fail-Fast e Inferencia de `@requires`:** Cuando una entrada viola una postcondición (ej. ítems negativos en inventario), Axioma sugiere precondiciones `@requires` explícitas y guardas `ValueError` de fallo rápido. | **No Verifica Efectos Secundarios ni I/O Externo:** No analiza llamadas de red, consultas a bases de datos, sistema de archivos ni librerías dinámicas opacas en C. |
| **Salida Reproducible `pytest` y SARIF 2.1.0:** Convierte cada contraejemplo demostrado por Z3 en tests unitarios listos para ejecutar y anotaciones nativas para GitHub Code Scanning. | **No Emite Parches de LLM sin Verificar:** Todo parche sintetizado en el ciclo CEGIS vuelve a ser demostrado por Z3 antes de entregarse. |

---

## Arquitectura y Flujo CEGIS

```mermaid
flowchart TD
    A[Código Python / IA] --> B[Parser AST y Contratos]
    B --> C[Motor de Ejecución Simbólica]
    C -->|Restricciones, @requires y @ensures| D[Solucionador SMT Z3]
    D -->|SAT: Contraejemplo Hallado| E[Certificado Formal + Test Pytest]
    D -->|UNSAT: Ruta Imposible| F[Alerta de Rama Muerta]
    D -->|Todas las Rutas Seguras| G[✔ Verificado Formalmente]
    E -->|Guarda Fail-Fast e Inferencia @requires| A
```

---

## Inicio Rápido y Modos de Ejecución

```bash
pip install -r requirements.txt

# 1. Ejecutar verificación formal sobre código vulnerable generado por IA
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py

# 2. Exportar reporte SARIF 2.1.0 para GitHub Code Scanning / anotaciones en Pull Requests
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py --format sarif

# 3. Exportar certificado CEGIS en JSON (con soporte --no-color para logs de CI)
PYTHONPATH=src python3 -m axioma.cli examples/buggy_ai_code.py --format json --no-color

# 4. Verificar una implementación corregida matemáticamente
PYTHONPATH=src python3 -m axioma.cli examples/verified_safe_code.py
```

### Ejemplo de Salida Formal (`examples/buggy_ai_code.py`)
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

## Ejecutar la Suite de Pruebas
```bash
PYTHONPATH=src pytest -v
```

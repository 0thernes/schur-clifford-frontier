# Contributing to `schur-clifford-frontier`

Thank you for your interest in auditing, falsifying, or extending the theorems and
verification engines in `schur-clifford-frontier`.

## Repository Workflow

This repository follows a direct-to-`main` solo research workflow. External
collaborators and auditors are encouraged to open GitHub Issues using the
structured issue templates (`.github/ISSUE_TEMPLATE/`) to report:

- Mathematical counterexamples or gaps in theorem statements (`bug`, `gap`, `hole`)
- Statement-fidelity discrepancies between `paper/main.tex` and `lean/SchurClifford/` (`conflict`, `blindspot`)
- Build, portability, or verifier regressions (`error`, `issue`, `problem`)
- Clarification questions or extension proposals (`concern`, `dilemma`)

## Local Verification Before Reporting

1. Install Python dependencies in a virtual environment:
   ```bash
   python -m venv .venv
   pip install -e ".[dev]"
   ```
2. Run the full Python verification, property, differential, and mutation suite:
   ```bash
   pytest -v
   ruff check src reference scripts tests
   mypy --explicit-package-bases src reference scripts tests
   ```
3. Verify the zero-Mathlib Lean 4.35.0 proofs and axiom audit:
   ```bash
   cd lean
   lake build
   lake build PalomarChallenge
   lake env lean VerifyAxioms.lean
   lake env leanchecker --fresh PalomarSolution
   ```
4. Verify cross-language digest agreement across C11+NASM, C++20, safe Rust, Zig,
   Python, and the independent naive oracle (`results/cross_language_verification.json`).

## Licensing of Contributions

Code and Lean 4 formalizations are licensed under `Apache-2.0` (`LICENSE`);
manuscript and documentation files are licensed under `CC-BY-4.0` (`LICENSE-DOCS`).
All submissions are expected to comply with the Code of Conduct (`CODE_OF_CONDUCT.md`).

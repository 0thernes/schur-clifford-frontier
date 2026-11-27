# AGENTS.md — Canonical Agent Instructions for `schur-clifford-frontier`

This file is the single canonical entry point for all AI coding agents (`CLAUDE.md`, `GEMINI.md`, and `.cursor/rules/build-standard.mdc` defer here).

## Project Identity & Epistemic Rules

- **Project:** `schur-clifford-frontier` (v1.0.0)
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
- **Affiliation Rule:** Always use `Independent Researcher, Spokane, WA, USA`. Never write an LLC or institutional affiliation.
- **Dual License:** `Apache-2.0` (`LICENSE`) for code/Lean/native/CI; `CC-BY-4.0` (`LICENSE-DOCS`) for manuscript/docs/figures/site (`REUSE.toml`).
- **Epistemic Integrity:** Never blur verification tiers:
  1. **Kernel-checked Lean 4 theorems** (`lean/SchurClifford/*.lean`, zero Mathlib, zero `sorry`/`admit`/`native_decide`, standard axioms only).
  2. **Six-way exact algebraic certificates** (Python, Naive Oracle, C11+x86-64 NASM, C++20, safe Rust `#![forbid(unsafe_code)]`, Zig 0.17) sharing SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`.
  3. **Numerical approximations** (`tsotchke_quantum_bridge.c` QGTL/QRNG, `scripts/run_moonlab_e6.mjs` Moonlab WASM, `eshkol/clifford_ceiling_ad.esk` Eshkol/R7RS AD) — explicitly tagged `"epistemic_tier": "numerical_approximation"`.
  4. **Open problems** — Wang & Zhang Conjecture 2 (`C_k(4) <= GSC(4)`) remains OPEN; `0 / 1,900` Mega-Atlas grand open problems are claimed retired.

## Repository Layout

- `lean/`: Zero-Mathlib Lean 4.35.0 suite (`Core`, `Pillar1HGP`..`Pillar5Galois`, `NonVacuity`, `AdversarialTests`, `Challenge`/`Solution`, `PalomarChallenge`/`PalomarSolution`, `VerifyAxioms.lean`, `comparator.json`).
- `src/schur_clifford/`: Canonical Python exact engine (`engine.py`).
- `reference/`: Independent brute-force naive oracle (`oracle.py`).
- `native/`: Exact zero-float engines in ISO C11 + dual-ABI x86-64 NASM (`c/`, `asm/`), ISO C++20 (`cpp/`), safe Rust (`rust/`), Zig 0.17 (`zig/`), plus `cbmc_harness.c` and `fuzz_schur.c` (with optional libFuzzer entry point).
- `third_party/`: Vendored `tsotchke/quantum_geometric_tensor`, `tsotchke/quantum_rng`, and `tsotchke/moonlab` WASM (attributed in `THIRD_PARTY_NOTICES.md`).
- `eshkol/`: Eshkol/R7RS Scheme dual-number AD (`clifford_ceiling_ad.esk`, `run_eshkol_ad.mjs`).
- `spec/`: TLA+ state-machine specification (`SchurCliffordStateMachine.tla`).
- `paper/` & `dist/`: AMS-LaTeX manuscript, live-verified `references.bib`, vector PDF figures, compiled PDF, and clean-room `arxiv_submission.tar.gz`.
- `site/`: Static WCAG 2.2 AA observatory & searchable SVG Lean Blueprint.
- `scripts/`, `tests/`, `data/`, `results/`, `docs/`, `examples/`.

## Workflow Rules

- Commit and push directly to `main`. Do not create feature branches, PRs, PR templates, commit/tag signing configs, git hooks, branch protection, Dependabot/Renovate configs, or Copilot instructions.
- Single version source: `VERSION` (`1.0.0`), synchronized with `pyproject.toml`, `CITATION.cff`, `native/rust/Cargo.toml`, and `CHANGELOG.md`.
- Every hardening finding must be classified into the 10-class taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and logged in `HARDENING_LOG.md`.
- After editing Lean theorems, always regenerate `results/lean_axioms.txt` and sync the verbatim block in `README.md`, verified by `python scripts/check_readme_axioms.py`.

## Core Commands

```bash
just test          # pytest -v (unit, negative, regression, Hypothesis, differential, mutation)
just lint          # ruff + mypy
just lean          # lake build + PalomarChallenge + VerifyAxioms + leanchecker --fresh
just native        # C11+NASM, C++20, safe Rust, Zig, Moonlab WASM, Eshkol AD
just paper         # Tectonic AMS-LaTeX compile
just reproduce     # Full clean-clone reproduction
```

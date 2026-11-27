# Verification Protocol (`docs/verification.md`)

`schur-clifford-frontier` enforces multi-layered, zero-trust verification across formal logic, exact native computation, software assurance, and bibliographic integrity.

## 1. Six-Kernel Lean 4.35.0 & Palomar Comparator

- **Zero-Mathlib Footprint:** No external Lean packages or Mathlib imports (`lean/lakefile.toml` has zero dependencies). Every ring, field, CSS space, finite difference, and finite-field identity is defined from Lean core primitives.
- **Zero Shortcuts:** Static and test assertions enforce zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `unsafe`, and zero custom `axiom` declarations.
- **Axiom Audit:** `lean/VerifyAxioms.lean` runs `#print axioms` on all 30 targets (20 headline theorems, 5 non-vacuity witnesses, 5 adversarial refutations). Output is captured in `results/lean_axioms.txt` and embedded verbatim in `README.md` (checked byte-for-byte in CI by `scripts/check_readme_axioms.py`).
- **Six Independent Kernels (CI):** GitHub Actions runs `lake comparator --config comparator.json --paranoid` inside `bubblewrap`, checking `PalomarChallenge.lean` against `PalomarSolution.lean` via:
  1. `lean` (4.35.0)
  2. `leanchecker-paranoid` (`--fresh`)
  3. `lean4lean`
  4. `nanoda`
  5. `con-leche`
  6. `con-ron`
- **Live Tamper Rejection Test:** CI injects a temporary `sorry` into a copy of `PalomarSolution.lean` and asserts that `lake comparator` exits non-zero.

## 2. Six-Language Exact Differential Verification

All finite certificates are independently computed with exact integer/finite-field arithmetic by:
1. Python (`src/schur_clifford/engine.py`)
2. Independent brute-force naive oracle (`reference/oracle.py`)
3. ISO C11 + dual-ABI Win64/SysV x86-64 NASM assembly (`native/c/clifford_ceiling_c11.c`, `native/asm/gf8_schur_kernel.asm`)
4. ISO C++20 (`native/cpp/schur_tensor_cpp20.cpp`)
5. Safe Rust with `#![forbid(unsafe_code)]` (`native/rust/src/main.rs`)
6. Zig 0.17.0 (`native/zig/schur_verifier.zig`)

Every implementation must match the golden SHA-256 digest:
`ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`.

## 3. Property, Metamorphic, Mutation, Fuzz, Sanitizer & Bounded Checks

- **Property & Metamorphic Testing (`B10`, `B14`):** `tests/test_all.py` uses `hypothesis` to verify algebraic ring/field identities, Schur-product commutativity/associativity, $\mathrm{AGL}(4,2)$ orbit invariance under random affine transformations, and symplectic form preservation.
- **Mutation Testing (`B13`):** `tests/test_all.py` executes live semantic mutant checks (mutating a field polynomial bit, a Schur weight, and an $E_6$ column entry) and verifies that the exact verifier catches 100% of mutants.
- **Fuzzing & Sanitizers (`B15`, `B16`):** `native/c/fuzz_schur.c` runs 100,000 deterministic iterations verifying $\mathbb{F}_8$/$\mathbb{F}_9$ Frobenius/distributivity laws, NASM assembly equivalence, and Boolean derivative linearity, plus an optional `LLVMFuzzerTestOneInput` (`libfuzzer`) entry point; CI runs under `-fsanitize=address,undefined`.
- **Bounded Model Checking & TLA+ (`B23`, `B25`):** `native/c/cbmc_harness.c` verifies memory/overflow safety for bounded C algebraic loops with `cbmc`; `spec/SchurCliffordStateMachine.tla` models the verification state machine for `tlc`.
- **Static Analysis & Strict Typing (`B17`, `B18`):** `ruff check`, `mypy --explicit-package-bases`, `gcc/g++ -Wall -Wextra -Werror`, and `cargo clippy --all-targets -- -D warnings`.

## 4. Citation & Provenance Verification

- `scripts/check_citations.py` queries Crossref and arXiv live for all 17 references in `paper/references.bib`, confirming 17/17 exist and 0 are retracted (`results/citation_audit.json`).
- `scripts/generate_manifests.py` and `scripts/stamp_timestamps.py` verify LF-normalized SHA-256 manifests (`MANIFEST.sha256`, `data/MANIFEST.sha256`, `CHECKSUMS.sha256`) and DigiCert RFC 3161 (`.tsr`) + 3-calendar Bitcoin OpenTimestamps (`.ots`) proofs including a negative tamper test.

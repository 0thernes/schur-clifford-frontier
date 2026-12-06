# Verification Protocol (`docs/verification.md`)

`schur-clifford-frontier` enforces multi-layered, zero-trust verification across formal logic, exact native computation, software assurance, and bibliographic integrity.

## 1. Six-Kernel Lean 4.35.0 & Palomar Comparator

- **Zero-Mathlib Footprint:** No external Lean packages or Mathlib imports (`lean/lakefile.toml` has zero dependencies). Every ring, field, CSS space, finite difference, and finite-field identity is defined from Lean core primitives.
- **Zero Shortcuts:** Static and test assertions enforce zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `unsafe`, and zero custom `axiom` declarations.
- **Axiom Audit:** `lean/VerifyAxioms.lean` runs `#print axioms` on all 33 named targets (20 headline theorems, 7 non-vacuity witnesses, 6 adversarial refutations), and `lean/VerifyAllDecls.lean` exhaustively sweeps all **717** `SchurClifford.*` declarations via `Lean.collectAxioms`. Output is captured in `results/lean_axioms.txt` and embedded verbatim in `README.md` (checked byte-for-byte in CI by `scripts/check_readme_axioms.py`). `lake build --wfail` enforces zero compiler warnings.
- **Six Independent Kernels (CI):** GitHub Actions runs `lake check --paranoid` and `lake comparator --config comparator.json --paranoid` inside `bubblewrap`, checking `PalomarChallenge.lean` against `PalomarSolution.lean` via:
  1. `lean` (4.35.0)
  2. `leanchecker-paranoid` (`--fresh`)
  3. `lean4lean`
  4. `nanoda`
  5. `con-leche`
  6. `con-ron`
- **Dual Live Tamper Rejection Tests:** CI injects both (a) a temporary `sorry` and (b) a temporary custom `axiom` into exported `t5d_e6_irreducibility` in copies of `PalomarSolution.lean` and asserts that `lake comparator` rejects both with non-zero exit codes.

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
- **Mutation Testing (`B13`):** `scripts/mutate.py` executes 8 isolated real code mutations against copies of `src/schur_clifford/engine.py` across Pillars I–V (mutating HGP block formulas, Schur-defect exponents, GF(8)/GF(9) arithmetic, Q3* uniform quadratic, AGL(4,2) orbits, and $E_6$ matrices) and asserts `8 / 8` (100%) killed. Enforced in `tests/test_all.py` and CI.
- **Fuzzing & Sanitizers (`B15`, `B16`):** `native/c/fuzz_schur.c` runs 100,000 deterministic iterations verifying $\mathbb{F}_8$/$\mathbb{F}_9$ Frobenius/distributivity laws, NASM assembly equivalence, and Boolean derivative linearity, plus an optional `LLVMFuzzerTestOneInput` (`libfuzzer`) entry point; CI runs `clifford_ceiling_c11`, `fuzz_schur`, and `cbmc_harness` under `-fsanitize=address,undefined` on Linux and tests C11+Win64 NASM+CBMC+C++20 on Windows.
- **Bounded Model Checking & TLA+ (`B23`, `B25`):** `native/c/cbmc_harness.c` exhaustively checks GF(8) (512 triples), GF(9) (729 triples), and $E_6$ symplectic invariance (4,096 pairs) under C11 & ASan/UBSan and supports `cbmc -DCBMC`; `spec/SchurCliffordStateMachine.tla` + `.cfg` models the verification state machine (TLC is not preinstalled on default runners).
- **Static Analysis & Strict Typing (`B17`, `B18`):** `ruff check`, `mypy --explicit-package-bases`, `gcc/g++ -Wall -Wextra -Werror`, and `#![deny(clippy::all)]` + `cargo clippy --all-targets -- -D warnings` (zero `|| true`).

## 4. Citation & Provenance Verification

- `scripts/check_citations.py` queries Crossref and arXiv live for all 17 references in `paper/references.bib`, confirming 17/17 HTTP 200, 0 retractions, and token-Jaccard title overlap $\ge 0.70$ on every entry (`results/citation_audit.json`).
- `scripts/generate_manifests.py` and `scripts/stamp_timestamps.py` verify LF-normalized SHA-256 manifests (`MANIFEST.sha256`, `data/MANIFEST.sha256`, `CHECKSUMS.sha256`), DigiCert RFC 3161 (`.tsr`) with real cryptographic OpenSSL `ts -verify` X.509 certificate-chain verification, and 3-calendar Bitcoin OpenTimestamps (`.ots`) proofs including an automated negative tamper test.

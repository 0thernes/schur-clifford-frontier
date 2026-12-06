# Changelog

All notable changes to `schur-clifford-frontier` are documented in this file.
Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION`).

## [1.1.0] - 2026-11-27

### Added
- **Exhaustive Lean 4.35.0 Axiom Metaprogram (`lean/VerifyAllDecls.lean`):** Sweeps all `717` `SchurClifford.*` declarations in the environment via `Lean.collectAxioms`, verifying every single internal lemma and definition lies strictly within `[propext, Classical.choice, Quot.sound]` alongside `lake build --wfail` and `lake check --paranoid`.
- **Expanded Non-Vacuity & Adversarial Coverage (33 Named Targets):** Added `nv_pillar3_gf9_hypotheses_inhabited` (Pillar III $\mathbb{F}_9$), strengthened `nv_pillar4_2local_hypotheses_inhabited`, added `nv_pillar4_3copy_nogo_hypotheses_inhabited` (Pillar IV coordinatewise trilinear no-go), and added `adv_2local_nonorth_chi_refuted` (proving dropping $\chi \in C_X^\perp$ breaks strict CSS preservation on $Q_3^* = [[64,56,2]]_5$).
- **Real Code-Mutation Harness (`scripts/mutate.py`):** Isolated 8-mutant surgical code-mutation test suite over copies of `src/schur_clifford/engine.py` covering Pillars I–V (`8 / 8` mutants killed = 100% kill rate), wired into `tests/test_all.py`, `justfile`, and CI.
- **Cryptographic X.509 RFC 3161 Verification & Dual Lean Tamper Gates:** Added real `openssl ts -verify` certificate-chain verification with DigiCert Root CA in `scripts/stamp_timestamps.py`, title-Jaccard semantic overlap verification (`>= 0.70`) in `scripts/check_citations.py`, live custom-`axiom` injection tamper rejection alongside `sorry` rejection in `.github/workflows/ci.yml`, real `gitleaks detect` secret scanning, Windows native C11+Win64 NASM+CBMC+C++20 CI matrix, and full `jsonschema` Draft 2020-12 validation of `repo.yaml` in `tests/test_all.py`.
- **Expanded CBMC Harness & TLA+ Config:** Extended `native/c/cbmc_harness.c` to exhaustively verify GF(8) (512 triples), GF(9) (729 triples), and $E_6$ symplectic invariance (4,096 pairs) under both C11/ASan and `-DCBMC`; added `spec/SchurCliffordStateMachine.cfg`.

### Fixed
- **Paper Proof-Sketch Precision (`paper/main.tex`):** Aligned proof sketches of `T1a` ($y = e_{j_2}$ using only hypotheses (i)–(ii)), `T3a` (Vandermonde extraction along $c \mapsto \lambda c$ plus twisted second difference $a^2 \Delta^2_{u,v} + \Delta^2_{au,v}$), and `IsDegLe2` (characteristic-2-valid polarization $Q(x+y)=Q(x)+Q(y)+B(x,y)$ and `Pillar4TwoLocal.lean` attribution for `not_degLe3_of_diff4_ne_zero`) to match the Lean kernel proofs line-for-line (recorded in `ERRATA.md`).
- **Rust Clippy Strictness (`native/rust/src/main.rs`):** Fixed `clippy::needless_range_loop` on line 434, restored `#![deny(clippy::all)]`, and removed `|| true` from `cargo clippy --all-targets -- -D warnings` in CI.
- **Native Eshkol JIT Execution (`eshkol/run_eshkol_ad.mjs`):** Passed `-r` to `eshkol-run` (`Eshkol Compiler v1.3.6-evolve`) so native LLVM JIT executes directly without creating stray `a.out.exe` binaries.
- **Documentation & Hygiene Fixes:** Credited all three co-authors (`Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales`) consistently across Lean headers, removed dead code (`gf8MulStep`, `applyPauliMask`), fixed `0810.5108` arXiv ID typo in `docs/literature-search-log.md`, corrected Mega-Atlas denominator to `0 / 2,000`, replaced Python 3.10-only `Path.write_text(..., newline="\n")` with universal `write_bytes`, and updated `spec/SchurCliffordStateMachine.tla` header to accurately reflect non-CI TLC status.
- **Palomar Review Erratum & Statement-Fidelity Remediation (2026-12-05 & 2026-12-06):** Corrected verified $Q_3^*$ parameters from `[[64,56,3]]_5` to `[[64,56,2]]_5` (weight-2 logical $e_0 + e_{(2,2,2)}$); upgraded `T5a` in Lean to certify bijectivity of all 5 affine generators `aglGen` on `Fin 16` and direct `AglEquiv` reachability of all 32,768 `(p, q)` pairs to `pqReps21` (eliminating the unverified `Aff4` step; `717` declarations swept in `VerifyAllDecls.lean`); separated `T2c` as two concrete examples from the paper's general coordinatewise-cube quotient criterion (coinciding with $D^{*3}$ for $\operatorname{char}(F) \notin \{2,3\}$) with a char-3 remark and test; added vanishing on $C_X \times D \times D$ to the abstract and all `T4c` summaries; fixed the missing $-\Delta^3 f(z,v,w)$ term in `paper/main.tex`'s $\Delta^4 f$ formula; and credited `T5c` as a formalized auxiliary binary linear-algebra lemma. See [`ERRATA.md`](ERRATA.md).

## [1.0.0] - 2026-11-26

### Added
- **Zero-Mathlib Lean 4.35.0 Proof Suite (`lean/SchurClifford/`):**
  - 20 headline theorems (`T1a`–`T5d`) covering Conditional HGP Schur Saturation (first-block `T1a` and full both-block `T1b`), Schur-Defect Promotion, Prime-Power Refutation \#1 ($\mathbb{F}_8$ $[[12,4,2]]_8$) and $\mathbb{F}_8$/$\mathbb{F}_9$ Frobenius Ceilings (under full $C_X$ support), Conditional Two-Local Escape & Concrete 56/56 Linear-Factor Mode Selection on $Q_3^* = [[64,56,2]]_5$ (corrected from `[[64,56,3]]_5` in erratum) vs. $\mathrm{HGP}13$ Rigidity, Finite 21-Representative $\mathrm{AGL}(4,2)$ Reduction (`T5a`), 7-Input Quartic Rank-14 Checks (`T5b`), Arbitrary-$n$ Binary Hyperplane Lemma (`T5c`), and Independent $E_6$ $\mathrm{Sp}(6,\mathbb{F}_2)$ Irreducibility ($0/135$ Lagrangians, `T5d`).
  - 5 non-vacuity witnesses (`NonVacuity.lean`) and 5 adversarial hypothesis-sharpness refutations (`AdversarialTests.lean`).
  - Palomar `module`-isolated `PalomarChallenge.lean` / `PalomarSolution.lean`, `comparator.json`, and 30-target `VerifyAxioms.lean` audit.
- **Six Independent Exact Zero-Float Verification Engines:**
  - Python (`src/schur_clifford/engine.py`), independent brute-force naive oracle (`reference/oracle.py`), ISO C11 + dual-ABI Win64/SysV x86-64 NASM kernel (`native/c/`, `native/asm/`), ISO C++20 (`native/cpp/`), safe Rust with `#![forbid(unsafe_code)]` (`native/rust/`), and Zig 0.17.0 (`native/zig/`), all producing identical SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`.
  - 100,000-iteration C11 fuzz harness with optional libFuzzer entry point, CBMC bounded model-checking harness (`native/c/cbmc_harness.c`), and TLA+ state-machine specification (`spec/SchurCliffordStateMachine.tla`).
- **Auxiliary Numerical Companions (`epistemic_tier: numerical_approximation`):**
  - Vendored Tsotchke QGTL C differential-geometry bridge + Quantum RNG stress test (`native/c/tsotchke_quantum_bridge.c`).
  - Vendored Moonlab 1.2.1 WASM 3-qubit $E_6$ Clifford state-vector verifier (`scripts/run_moonlab_e6.mjs`).
  - Eshkol / R7RS Scheme dual-number automatic differentiation (`eshkol/clifford_ceiling_ad.esk`, `eshkol/run_eshkol_ad.mjs`).
- **Manuscript, Figures, Blueprint & Archival Provenance:**
  - AMS-LaTeX white paper (`paper/main.tex`, `dist/Donahue_2026_schur_clifford_frontier.pdf`, clean-room `dist/arxiv_submission.tar.gz`) with 17/17 live-verified retraction-free citations (`results/citation_audit.json`), 4 publication vector PDF figures, and WCAG 2.2 AA observatory + searchable SVG Lean Blueprint (`site/`).
  - Full Build Standard v1.2.0 governance, Playbook v1.3 verification artifacts, 3-cycle forensic hardening audit (`HARDENING_LOG.md`, `HARDENING_INDEX.md`), LF-normalized SHA-256 manifests, and DigiCert RFC 3161 (`.tsr`) + Bitcoin OpenTimestamps (`.ots`) proofs.

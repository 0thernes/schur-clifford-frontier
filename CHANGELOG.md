# Changelog

All notable changes to `schur-clifford-frontier` are documented in this file.
Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION`).

## [1.0.0] - 2026-11-26

### Added
- **Zero-Mathlib Lean 4.35.0 Proof Suite (`lean/SchurClifford/`):**
  - 20 headline theorems (`T1a`–`T5d`) covering Universal HGP Schur Saturation, Schur-Defect Promotion, Prime-Power Refutation \#1 ($\mathbb{F}_8$ $[[12,4,2]]_8$) and $\mathbb{F}_8$/$\mathbb{F}_9$ Frobenius Ceilings, Two-Local Escape & Complete 56/56 Mode Addressability on $Q_3^* = [[64,56,3]]_5$ vs. $\mathrm{HGP}13$ Rigidity, Exact 21-Orbit $\mathrm{AGL}(4,2)$ Collapse ($32{,}768$ cocycles), Universal Quartic Full-Rank-14 ($16{,}384$ cocycles), Arbitrary-$n$ Rank-2 Stabilizer Hyperplane, and Independent $E_6$ $\mathrm{Sp}(6,\mathbb{F}_2)$ Irreducibility ($0/135$ Lagrangians).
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

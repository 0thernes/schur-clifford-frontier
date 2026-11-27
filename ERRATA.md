# Errata & Post-Publication Corrections

This file records every mathematical, formalization, computational, or typographic
correction made after the initial archival release (`v1.0.0`). In accordance with
independent research integrity standards, errors are documented transparently
rather than silently overwritten.

## Summary Status

- **Current release:** `v1.1.0` (2026-11-27)
- **Open mathematical errata:** None
- **Retracted theorems:** None (all 20 headline theorems and 33 named Lean targets remain 100% kernel-checked)

## Errata Ledger

| Date | Release | Severity | Location | Description | Resolution |
| --- | --- | --- | --- | --- | --- |
| 2026-11-26 | `v1.0.0` | Info | Initial release | Baseline archival release verified by Lean 4.35.0, 6-kernel comparator CI, and 6-way exact SHA-256 consensus (`ba16da52...`). | Baseline established (`swh:1:snp:1e58851ad4961ba1ea57bb6a9c0705bfadf12bad`). |
| 2026-11-27 | `v1.1.0` | Minor (Prose) | `paper/main.tex` (`IsDegLe2`, `T1a`, `T3a` proof sketches) | Three manuscript proof sketches drifted slightly from the Lean proof terms: `T1a` cited $y_t$ instead of $y = e_{j_2}$; `T3a` described scaling $r \mapsto \lambda r$ instead of Vandermonde $c \mapsto \lambda c$ plus twisted $\Delta^2$; `IsDegLe2` referenced $B(x,x)$ instead of characteristic-2-valid polarization $Q(x+y)=Q(x)+Q(y)+B(x,y)$ and attributed `not_degLe3_of_diff4_ne_zero` to `Core.lean` instead of `Pillar4TwoLocal.lean`. All underlying Lean proofs were already valid. | Corrected all three descriptions in `paper/main.tex` (`v1.1.0`) to match `Core.lean`, `Pillar1HGP.lean`, `Pillar3PrimePower.lean`, and `Pillar4TwoLocal.lean` verbatim. |
| 2026-11-27 | `v1.1.0` | Minor (Docs) | `docs/literature-search-log.md` | Listed arXiv ID `2206.07750` in prose instead of `0810.5108` (Eastin–Knill, the actual fourth arXiv eprint in `paper/references.bib`). | Corrected to `0810.5108` and added automated title-Jaccard overlap (`>= 0.70`) enforcement in `scripts/check_citations.py`. |
| 2026-11-27 | `v1.1.0` | Minor (Tooling) | `native/rust/src/main.rs:434`, `.github/workflows/ci.yml` | `clippy::needless_range_loop` on `gf8.mul[s]` was bypassed in `v1.0.0` CI via `|| true`. | Fixed loop iterator in `main.rs`, restored `#![deny(clippy::all)]`, and enforced strict `cargo clippy --all-targets -- -D warnings` with no `|| true`. |
| 2026-11-27 | `v1.1.0` | Minor (Tooling) | `eshkol/run_eshkol_ad.mjs` | Invoked `eshkol-run <file>` without `-r`, causing AOT compilation into `a.out.exe` instead of direct LLVM JIT execution. | Fixed to `eshkol-run -r <file>`, verified live on `Eshkol Compiler v1.3.6-evolve` with zero stray binaries. |
| 2026-11-27 | `v1.1.0` | Minor (Docs) | `spec/SchurCliffordStateMachine.tla`, Mega-Atlas refs | `spec/SchurCliffordStateMachine.tla` header inaccurately said "checked via TLC" despite TLC not running in CI; Mega-Atlas denominator was stated as `1,900` rather than `2,000`. | Corrected `.tla` header honestly, added `SchurCliffordStateMachine.cfg`, and updated all Mega-Atlas cross-references to `0 / 2,000`. |
| 2026-11-27 | `v1.1.0` | Major (Archive Metadata) | `0thernes-research-archive` (`0TH-2026-026` `v1.0.0` entry) | Initial archive catalog entry `0TH-2026-026` misattributed `arXiv:2611.31953v1` to "Luo et al." instead of Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales and had mismatched title/summaries. | Corrected `0TH-2026-026` metadata, submodule pin, PDF, checksums, and SWHID in `0thernes-research-archive` upon `v1.1.0` publication. |

## Reporting an Error

If you discover any mathematical gap, statement-fidelity mismatch, or counterexample,
please open a GitHub Issue or email `0_0@0thernes.art`. Every confirmed erratum
will be appended to this ledger with full attribution.

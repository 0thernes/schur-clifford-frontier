# Forensic Hardening Master Index & Table of Contents (`HARDENING_INDEX.md`)

Structured directory-by-directory, subsystem-by-subsystem audit index governing the **3 full cycles of forensic hardening** recorded in [`HARDENING_LOG.md`](HARDENING_LOG.md) against Build Standard v1.2.0 (`A01–A45`, `B01–B45`, hard rules `R1–R8`) and Playbook v1.3 (43-item Gold Standard Release Checklist + 10-pass review scorecard).

## Audit Scope & Subsystem Table of Contents

| Section | Directory / Scope | Owned Files Audited | Primary Verification Gate |
| --- | --- | --- | --- |
| **§1. Formal Proofs (Lean 4.35.0)** | `lean/`, `lean/SchurClifford/`, `formalization.yaml` | `Core`, `Pillar1HGP`..`Pillar5Galois`, `NonVacuity`, `AdversarialTests`, `Challenge`, `Solution`, `PalomarChallenge`, `PalomarSolution`, `VerifyAxioms`, `comparator.json`, `lakefile.toml`, `lean-toolchain` | `lake build` (17/17, 0 warnings), `PalomarChallenge`, `VerifyAxioms.lean` (30/30 standard axioms), `leanchecker --fresh`, CI 6-kernel `lake comparator --paranoid` + live `sorry` tamper test |
| **§2. Six Exact Algebraic Engines** | `src/`, `reference/`, `native/{asm,c,cpp,rust,zig}/` | `engine.py`, `oracle.py`, `gf8_schur_kernel.asm`, `clifford_ceiling_c11.c`, `fuzz_schur.c`, `cbmc_harness.c`, `Makefile`, `schur_tensor_cpp20.cpp`, `Cargo.toml`/`Cargo.lock`/`main.rs`, `schur_verifier.zig` | 6/6 bit-for-bit SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`, `-Wall -Wextra -Werror`, 100k fuzz + libFuzzer, ASan/UBSan, `clippy -D warnings`, `zig test` |
| **§3. Quarantined Numerical Companions** | `third_party/`, `native/c/tsotchke_quantum_bridge.c`, `scripts/run_moonlab_e6.mjs`, `eshkol/` | QGTL (commit `770994aa`), QRNG, Moonlab 1.2.1 WASM, `clifford_ceiling_ad.esk`, `run_eshkol_ad.mjs` | Explicit `"epistemic_tier": "numerical_approximation"`, analytic discrepancy $\le 5.33 \times 10^{-15}$, `0` QRNG failures, zero proof coupling |
| **§4. Design & Bounded Formal Models** | `spec/SchurCliffordStateMachine.tla`, `native/c/cbmc_harness.c` | TLA+ pipeline spec (`B23`), CBMC memory/overflow harness (`B25`) | Syntax/header audit, Build Standard `B23` & `B25` detection |
| **§5. Manuscript, Citations & Figures** | `paper/`, `dist/`, `docs/media/` | `main.tex`, `references.bib`, `figures/fig1..4.pdf`, `Donahue_2026_schur_clifford_frontier.pdf`, `arxiv_submission.tar.gz`, `fig1..4.png`, `social-preview.svg` | Tectonic 0 Overfull hboxes, 0 LaTeX/hyperref warnings, clean-room `arxiv_submission.tar.gz` build, 17/17 live Crossref/arXiv verified (`0` retractions), verbatim `PalomarSolution` names |
| **§6. Interactive Observatory & Blueprint** | `site/`, `scripts/build_blueprint.py` | `site/index.html`, `site/blueprint/index.html` | Self-contained zero-CDN static HTML/SVG, WCAG 2.2 AA contrast & landmarks, GitHub Pages `deploy-pages` |
| **§7. Test, Lint, Type & Script Suite** | `tests/`, `scripts/`, `examples/`, `pyproject.toml`, `requirements.lock.txt` | `test_all.py`, `generate_data.py`, `generate_figures.py`, `check_citations.py`, `check_readme_axioms.py`, `generate_manifests.py`, `stamp_timestamps.py`, `generate_llms_full.py`, `examples/quickstart.py` | `pytest -v` 100% pass, `ruff check` 0 errors, `mypy` 0 errors, Hypothesis + metamorphic + semantic mutant tests |
| **§8. Governance, Agent Entry Points & CI** | Root `*.md`, `repo.yaml`, `VERSION`, `CITATION.cff`, `REUSE.toml`, `justfile`, `.cursor/`, `.github/`, `docs/` | All Build Standard v1.2.0 (`A01–A45`, `B01–B45`) and Playbook v1.3 artifacts | JSON Schema validation of `repo.yaml` (`90/90`), `Audit-Repo.ps1` **100.0%**, YAML validity across `.github/`, zero `0thernes LLC`, zero broken relative links, zero placeholders |
| **§9. Cryptographic Provenance & Archive** | `MANIFEST.sha256`, `data/MANIFEST.sha256`, `CHECKSUMS.sha256`, `MANIFEST.sha256.{tsr,ots}` | LF-normalized SHA-256 manifests, DigiCert RFC 3161 `.tsr`, 3-calendar Bitcoin `.ots`, GitHub Release + SLSA provenance + `0thernes-research-archive` | `stamp_timestamps.py --verify --negative-test`, live green GitHub Actions CI |

## Finding Taxonomy Reference (10 Classes)

Every finding across Cycles 1, 2, and 3 in [`HARDENING_LOG.md`](HARDENING_LOG.md) is tagged with one of the 10 mandatory classes:
`bug` · `error` · `issue` · `problem` · `concern` · `dilemma` · `conflict` · `gap` · `hole` · `blindspot`.

# Verification & Audit Run Log (`docs/run-log.md`)

Append-only chronological audit trail of major verification, build, and hardening runs (Build Standard v1.2.0 `B40`).

| Timestamp (UTC) | Stage | Command / Target | Outcome | Key Evidence / Digest |
| --- | --- | --- | --- | --- |
| 2026-11-26T21:10Z | Data & 6-Engine Build | `generate_data.py`, C11+NASM, C++20, Rust (`clippy -D warnings`), Zig 0.17 | PASS (6/6 identical) | SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439` |
| 2026-11-26T21:25Z | Tsotchke & Eshkol Companions | `tsotchke_quantum_bridge`, `run_moonlab_e6.mjs`, `run_eshkol_ad.mjs` | PASS (`numerical_approximation`) | QGTL err `1.11e-16`, QRNG `10,000` trials `0` fail, Moonlab err `2.22e-16` / `5.33e-15`, Eshkol AD err `8.88e-16` |
| 2026-11-26T21:40Z | Live Citation Audit | `scripts/check_citations.py` | PASS (17/17 verified) | 13 Crossref DOIs + 4 arXiv IDs live HTTP 200, `0` retracted (`results/citation_audit.json`) |
| 2026-11-26T21:50Z | Vector Figures & Blueprint Site | `generate_figures.py`, `build_blueprint.py` | PASS | 4 vector PDFs + 4 PNG previews + `social-preview.svg` + `site/index.html` & `site/blueprint/index.html` |
| 2026-11-27T13:19Z | C11+NASM Win64 Fuzz (post-libFuzzer update) | `nasm -f win64 -DWIN64` + `gcc -std=c11 -Wall -Wextra -Werror -DUSE_ASM_KERNEL` + `fuzz_schur 100000` | PASS | `{"fuzz_iterations":100000,"status":"ok"}` |
| 2026-11-27T13:19Z | Paper & Clean-Room arXiv Tarball | `tectonic -X compile main.tex` + temp extraction of `dist/arxiv_submission.tar.gz` | PASS | 0 Overfull hboxes, 0 LaTeX/hyperref warnings, `CLEAN_ROOM_ARXIV_EXIT=0` (`347,302` B) |
| 2026-11-27T14:16Z | Zero-Mathlib Lean 4.35.0 Suite & `leanchecker --fresh` | `lake build` + `PalomarChallenge` + `VerifyAxioms.lean` + `leanchecker --fresh SchurClifford` & `PalomarSolution` | PASS (17/17 jobs, 0 warnings, 30/30 axioms clean) | `LEANCHECKER_SC_EXIT=0`, `LEANCHECKER_PS_EXIT=0`; `check_readme_axioms.py` byte-for-byte PASS |
| 2026-11-27T14:20Z | 3-Cycle Forensic Hardening & `Audit-Repo.ps1` | Cycles 1–3 (`HARDENING_LOG.md`, `HARDENING_INDEX.md`) | PASS (0 open issues across all 10 taxonomy classes) | `Audit-Repo.ps1` **100.0%** structure / completion / core |
| 2026-11-27T14:53Z | Cryptographic Timestamps, SWH & Live 6-Kernel GitHub CI | `stamp_timestamps.py --stamp --verify --negative-test`, SWH Save Code Now, GitHub Actions [Run 46018823496](https://github.com/0thernes/schur-clifford-frontier/actions/runs/46018823496) & Pages [Run 46018823603](https://github.com/0thernes/schur-clifford-frontier/actions/runs/46018823603) | PASS (8/8 CI & Pages jobs green) | DigiCert `.tsr` + 3-calendar `.ots` (tamper rejected), 6-kernel `lake comparator --paranoid` + live `sorry` rejection, SLSA provenance, SWH `swh:1:snp:af0f7b5f797fe58b35127de75b21236e5195a4ad` |

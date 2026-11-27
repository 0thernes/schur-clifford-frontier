# Configuration & Toolchain Reference (`docs/configuration.md`)

All core mathematical computations and Lean 4 proofs are **100% deterministic** and require **zero external API keys or secrets**.

## Environment Variables (see `.env.example`)

| Variable | Default | Purpose |
| --- | --- | --- |
| `SCHUR_CROSSREF_MAILTO` | `0_0@0thernes.art` | Polite `User-Agent` contact header for live Crossref queries in `scripts/check_citations.py`. |
| `SCHUR_HTTP_TIMEOUT` | `20` | Network timeout (seconds) for citation audit and RFC 3161 / OpenTimestamps stamping. |
| `SCHUR_SEED` | `5999719363738815561` (`0x5343485552434C49`) | Deterministic PRNG seed for C11 fuzzing and vendored QRNG stress tests. |

## Pinned Toolchains & Lockfiles

- **Lean 4:** `lean/lean-toolchain` pins `leanprover/lean4:v4.35.0` (zero external Lake dependencies).
- **Python:** `pyproject.toml` + `requirements.lock.txt` (tested on Python 3.11–3.13).
- **Rust:** `native/rust/Cargo.toml` + `native/rust/Cargo.lock` (edition 2021, zero external crates, `#![forbid(unsafe_code)]`).
- **C11 / C++20 / NASM:** `native/c/Makefile` auto-detects Windows (`-f win64 -DWIN64`), Linux (`-f elf64 -DSYSV`), and macOS (`-f macho64 -DSYSV`).
- **Zig:** `native/zig/schur_verifier.zig` targets Zig `0.17.0` (`-O ReleaseSafe`).
- **Node.js:** `scripts/run_moonlab_e6.mjs` and `eshkol/run_eshkol_ad.mjs` require Node.js 20+ (no `npm` packages needed).
- **LaTeX:** Tectonic v0.15+ compiles `paper/main.tex` and `dist/arxiv_submission.tar.gz` reproducibly.

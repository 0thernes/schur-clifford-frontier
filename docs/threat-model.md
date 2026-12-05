# Threat Model (`docs/threat-model.md`)

`schur-clifford-frontier` is an offline formal-verification and mathematical computation repository with a static GitHub Pages documentation site (`site/`). This threat model enumerates the realistic integrity, soundness, and software-safety threats (Build Standard v1.2.0 `B36`).

## 1. Assets to Protect

1. **Formal Soundness (`lean/`):** Guarantee that every theorem in `PalomarChallenge.lean` is proved strictly from Lean 4.35.0 standard axioms without hidden `sorry`, `admit`, `native_decide`, custom axioms, or definition smuggling.
2. **Exact Computational Integrity (`src/`, `reference/`, `native/`):** Guarantee bit-for-bit agreement on SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439` across all six independent implementations without memory corruption or undefined behavior.
3. **Supply-Chain & Archival Provenance (`MANIFEST.sha256`, `.tsr`, `.ots`, CI):** Prevent silent post-hoc modification of frozen PDFs, arXiv tarballs, certificates, or Lean axiom logs.
4. **Static Observatory Security (`site/`):** Prevent DOM XSS or malicious external script inclusion in the browser-rendered observatory and SVG Lean Blueprint.

## 2. Threat Matrix & Mitigations

| Threat | Attack Vector | Mitigation in Repository |
| --- | --- | --- |
| Proof smuggling / axiom injection | Hidden `axiom`, `sorry`, `Lean.ofReduceBool`, or altered statement in `Solution.lean` | Six-kernel `lake comparator --config comparator.json --paranoid` inside `bubblewrap`; `VerifyAxioms.lean` (33 named targets) + exhaustive `VerifyAllDecls.lean` sweep (718 `SchurClifford.*` decls) + byte-for-byte `README.md` check (`scripts/check_readme_axioms.py`); dual live CI `sorry` & custom-`axiom` tamper rejection tests; `NonVacuity.lean` (7) & `AdversarialTests.lean` (6). |
| Prose-to-proof drift | Paper claiming a stronger theorem than the Lean statement | Mandatory line-by-line `docs/statement-fidelity.md`, `CLAIMS.md`, `ERRATA.md`, and `LIMITATIONS.md`; red-team review (`docs/reviews/red-team-review.md`). |
| Native C / ASM memory corruption or UB | Out-of-bounds access, integer overflow, ABI register clobbering in `native/c/` or `native/asm/` | `-std=c11 -Wall -Wextra -Werror`, dual-ABI Win64/SysV NASM checks tested on both Ubuntu & Windows CI, 100k fuzz harness (`fuzz_schur.c` + libFuzzer entry point), CI `-fsanitize=address,undefined` on C11/fuzz/`cbmc_harness`, plus cross-check against safe Rust (`#![forbid(unsafe_code)]`, `#![deny(clippy::all)]`) and Zig `ReleaseSafe`. |
| Numerical confusion / floating-point contamination | Float64 rounding errors leaking into exact algebraic theorems | Strict epistemic quarantine: QGTL, QRNG, Moonlab WASM, and native Eshkol (`eshkol-run -r`) AD are isolated under `"epistemic_tier": "numerical_approximation"` and never touch Lean proofs or the 6-engine canonical SHA-256 digest. |
| Artifact / timestamp tampering | Silent editing of PDF or certificates after publication | LF-normalized `MANIFEST.sha256` & `data/MANIFEST.sha256` checked via `sha256sum -c`, DigiCert RFC 3161 `.tsr` verified cryptographically via OpenSSL `ts -verify` X.509 chain, 3-calendar Bitcoin `.ots`, automated negative tamper test (`stamp_timestamps.py --negative-test`), and GitHub Actions SLSA `attest-build-provenance`. |
| Secret leakage / dependency compromise | Accidental commit of tokens or unpinned packages | `.gitignore` blocks `.env`; `requirements.lock.txt` and `native/rust/Cargo.lock` pin dependencies; zero external Rust/Lean dependencies; CI runs real `gitleaks detect` and `pip-audit` report-only scans. |
| Static site XSS | Untrusted HTML/script execution in `site/` | Zero third-party CDNs or external JS; pure self-contained static HTML/SVG/CSS generated deterministically by `scripts/build_blueprint.py`. |

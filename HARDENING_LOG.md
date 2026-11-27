# Three-Cycle Forensic Hardening Log (`HARDENING_LOG.md`)

Complete line-by-line, token-by-token audit trail executed across **3 full forensic cycles** following [`HARDENING_INDEX.md`](HARDENING_INDEX.md), classifying every defect into the 10-class taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and driving all open defects to zero.

---

## Summary Scorecard Across 3 Full Cycles

| Cycle | Focus & Audit Depth | Findings Opened | Findings Resolved | Open After Cycle | `Audit-Repo.ps1` Score |
| --- | --- | ---: | ---: | ---: | --- |
| **Cycle 1** | Whole-repo structural, syntax, kernel performance, ABI, YAML, LaTeX, template hygiene, and statement-fidelity audit | 21 | 21 | 0 | 98.6% pre-commit -> 100.0% post-commit |
| **Cycle 2** | Deep cross-file token consistency, table layout, exact constant fidelity, link integrity, clean-room arXiv rebuild, `llms-full.txt` & `README.md` axiom sync | 4 | 4 | 0 | 100.0% (post-commit verified) |
| **Cycle 3** | Live clean-room GitHub Actions CI across Ubuntu/Windows/macOS + 6-kernel `lake comparator --paranoid`, Linux glibc portability fix, exported-theorem tamper test fix, re-stamped manifests, final `Audit-Repo.ps1` | 2 | 2 | 0 | **100.0% (Structure / Completion / Core)** |

---

## Cycle 1 — Deep Structural, Kernel, Native ABI, CI YAML & Template Hygiene Audit

| ID | Class | Location | Finding | Resolution & Verification |
| --- | --- | --- | --- | --- |
| C1-01 | `problem` | `lean/SchurClifford/Pillar5Galois.lean` (`actQGenFast_xor`) | Calling `omega` after introducing 33 `% 2` / `/ 2^k` hypotheses caused $2^{33}$ case splitting and OOM (`533s` panic). | Moved `rcases gi` + `omega` above the modulo hypotheses and removed wildcard `_` unification in `pack11_xor`. Compiles in `2.05s`. |
| C1-02 | `problem` | `lean/SchurClifford/Pillar5Galois.lean` (`BTree.get`, `qAllStepOk`) | Using `if idx % 2 = 0` and `decide (A ∧ ... ∧ M)` inside a 2,048-iteration `decide +kernel` allocated 26,624 nested `Decidable` proof terms (>30s timeout). | Replaced `BTree.get` with pattern match on `idx % 2` and converted `qAllStepOk` to pure GMP `Nat.blt` / `Nat.beq` / `&&` / `||`. Verified `rc=0`. |
| C1-03 | `problem` | `lean/SchurClifford/Pillar5Galois.lean` (`combDerivMask_eq_from`) | Symbolic `rfl` unfolded `cocycleDerivMask` across 15 iterations hitting the 200,000 heartbeat limit. | Factored `combMaskAux` and proved `combDerivMask_eq_from` by clean 15-step structural induction (`0.01s`). |
| C1-04 | `problem` | `lean/SchurClifford/Pillar5Galois.lean` (`poly_irred_73`) | Checking 3,844 pairs via `polyMulF2` executed 26,908 non-GMP 12-bit `Nat.xor` calls in kernel reduction (>35s timeout). | Proved `polyMulF2_testBit` and replaced check with short-circuiting pure-Bool bit-witness `polyNe73Witness` (`<0.5s`). |
| C1-05 | `bug` | `lean/SchurClifford/Pillar5Galois.lean` (`matVec6_xor`) | `repeat rw [hSwap]` applied an involutive XOR swap lemma in an infinite loop, and `(by omega)` ran with 6 `% 2` hypotheses in scope. | Moved helper lemmas before `h0..h5`, replaced `(by omega)` with `Nat.mod_lt _ (by decide)`, and replaced `repeat rw [hSwap]` with 5 explicit `hLift` rewrites. Entire `Pillar5Galois.lean` builds cleanly in `31s`. |
| C1-06 | `error` | `lean/SchurClifford/NonVacuity.lean` & `lean/Solution.lean` | Free-variable `decide` goals in `NonVacuity.lean` and implicit lambda binder mismatches in `Solution.lean` lines 32, 35, 53. | Switched to `decide +revert` / `rfl` in `NonVacuity.lean` and explicit `by intro ...; exact ...` in `Solution.lean`. All 17 Lake targets build with 0 warnings; `leanchecker --fresh` passes on `SchurClifford` & `PalomarSolution`. |
| C1-07 | `bug` | `native/c/fuzz_schur.c` vs `native/c/Makefile` | `fuzz_schur.c` checked `#ifdef USE_NASM_ASM` while `Makefile` passed `-DUSE_ASM_KERNEL`, silently skipping NASM assembly assertions during `make test`. | Standardized both files on `-DUSE_ASM_KERNEL` and added optional libFuzzer `LLVMFuzzerTestOneInput` (`B15`). Verified 100,000/100,000 iterations PASS with `-f win64 -DWIN64`. |
| C1-08 | `conflict` | `native/c/clifford_ceiling_c11.c`, `native/rust/src/main.rs`, `native/zig/schur_verifier.zig` | C11 variable shadowing (`p2`), 8 Rust Clippy lints, and Zig 0.17.0 `@splat(0)` / 32-arg print limit. | Resolved all warnings; all 6 exact engines produce identical SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`. |
| C1-09 | `error` | `.github/workflows/ci.yml` (line 64) | Unindented `EOF` heredoc terminator inside a YAML `run: |` block caused a YAML syntax error that would have failed GitHub Actions parsing. | Replaced heredoc with single-line `printf '\ntheorem tamper_sorry_probe : False := by sorry\n' >> PalomarSolution.lean`. Verified valid via `yaml.safe_load`. |
| C1-10 | `issue` | Root directory (`a.out.exe`, `a.out.exe.tmp.o`, stale `native/**/*.exe`) | Leftover 12.4 MB `a.out.exe` and dynamically linked `schur_tensor_cpp20.exe` risked violating `A24` (>5 MB / build output hygiene) and broke trimmed-PATH `pytest`. | Removed all stray compiled artifacts and reinforced `.gitignore`. |
| C1-11 | `gap` | Template residue (`docs/ai.md`, `docs/privacy.md`, `docs/adr/0001-template.md`, `docs/build-standard.md`, `scripts/dev.sh`, `.github/workflows/template-init.yml`, `.github/labels.tsv`, duplicate issue forms) | Unused scaffolding files contained `TODO(fill)` / `{{PLACEHOLDER}}` markers and duplicated `.github/labels.yml` and issue templates. | Deleted all unused template stubs; retained only active, fully authored governance and audit scripts. |
| C1-12 | `conflict` | `paper/main.tex` (Table 1) | Five Lean theorem names in Table 1 were abbreviated relative to exact `PalomarSolution.lean` identifiers. | Updated Table 1 to 100% verbatim `PalomarSolution.lean` names, synchronized with `docs/statement-fidelity.md`. |
| C1-13 | `issue` | `paper/main.tex` (lines 260, 278) | Theorem 6.2 long title caused `123.17pt` overfull hbox; math in Section 7 heading caused 8 `hyperref` PDF-bookmark warnings. | Added `\leavevmode`, concise header, and `\texorpdfstring` in Section 7 title. |
| C1-14 | `bug` | `examples/quickstart.py` | Imported non-existent `compute_all_certificates` / `compute_naive_oracle_certificates` instead of `verify_all_pillars` / `oracle_canonical_digest`. | Updated imports and schema keys; verified `python examples/quickstart.py` exits `0` with bit-for-bit match. |
| C1-15 | `bug` | `tests/test_all.py` | Regex `\bsorry\b` flagged doc-comment prose `"zero sorry"` in `lean/Solution.lean`. | Stripped Lean comments (`--` and `/- ... -/`) before code-token regex checks while still asserting zero `0thernes LLC` across full text. |
| C1-16 | `gap` | `spec/SchurCliffordStateMachine.tla` | Missing explicit `.tla`/`TLC` identifier inside file header for Build Standard `B23` code-grep clarity. | Added explicit `SchurCliffordStateMachine.tla, checked via TLC` header comment. |
| C1-17 | `concern` | `native/c/tsotchke_quantum_bridge.c`, `scripts/run_moonlab_e6.mjs`, `eshkol/clifford_ceiling_ad.esk` | Risk of readers conflating IEEE-754 float64 companion diagnostics with exact algebraic proofs. | Enforced explicit `"epistemic_tier": "numerical_approximation"` tag in every JSON output, paper Table 1, `CLAIMS.md`, `LIMITATIONS.md`, and `README.md`. |
| C1-18 | `dilemma` | `lean/lakefile.toml` vs. Mathlib | Using Mathlib vs. zero-Mathlib Lean 4.35.0 with Palomar `module` isolation. | Resolved in `docs/adr/0001-zero-mathlib-lean4-and-six-engine-verification.md`: zero-Mathlib chosen for 6-kernel auditability and zero dependency bloat. |
| C1-19 | `hole` | `scripts/stamp_timestamps.py` & `MANIFEST.sha256` | Windows CRLF vs. Linux LF line endings could cause cross-OS SHA-256 manifest drift. | Enforced LF normalization (`newline="\n"`) in `generate_manifests.py` and `.gitattributes`, plus automated negative tamper test. |
| C1-20 | `blindspot` | Universal theorem vacuity (`T1a/b`, `T2a/b`, `T3a`, `T4a/b`, `T5c`) | Universal quantified theorems could theoretically be vacuously true if hypothesis bundles were uninhabited. | Authored and kernel-checked `NonVacuity.lean` (5 concrete inhabitants) and `AdversarialTests.lean` (5 hypothesis-drop refutations), all audited in `VerifyAxioms.lean`. |
| C1-21 | `gap` | `README.md` link to `HARDENING_LOG.md` & missing git initial commit (`A23`) | `README.md` referenced `HARDENING_LOG.md` before Cycle 1 log creation; `A23` required a real commit on `main`. | Authored `HARDENING_INDEX.md` and `HARDENING_LOG.md`; verified `A23` PASS post-commit. |

---

## Cycle 2 — Cross-Artifact Consistency, Table Layout & Zero-Warning Clean-Room Audit

| ID | Class | Location | Finding | Resolution & Verification |
| --- | --- | --- | --- | --- |
| C2-01 | `issue` | `paper/main.tex` (Table 1, lines 329–352) | Expanding Table 1 to full verbatim `PalomarSolution.lean` names in an `l` column caused `Overfull \hbox (5.45pt)` and `Float too large for page by 335pt`. | Switched Column 2 to `>{\raggedright\arraybackslash}p{4.5cm}` with `\scriptsize` and `\newline` stacking for paired theorems; rebuilt PDF + `arxiv_submission.tar.gz` with **0 Overfull hboxes, 0 Float warnings, 0 LaTeX/hyperref warnings**. |
| C2-02 | `conflict` | `docs/statement-fidelity.md` vs. `lean/PalomarSolution.lean` | Initial draft listed internal shortened names instead of both `SchurClifford.Palomar.*` public names and `SchurClifford.Pillar*.*` internal names. | Updated `docs/statement-fidelity.md` with exact two-column Palomar + internal constant mapping verified against `VerifyAxioms.lean`. |
| C2-03 | `gap` | `llms-full.txt` freshness | `llms-full.txt` must reflect finalized `README.md`, `docs/statement-fidelity.md`, and `results/lean_axioms.txt`. | Re-ran `scripts/generate_llms_full.py` and `scripts/check_readme_axioms.py` after all Cycle 2 edits. |
| C2-04 | `blindspot` | Clean-room arXiv tarball independence | Ensuring `dist/arxiv_submission.tar.gz` compiles in an isolated empty directory with zero repo-relative paths after Table 1 edit. | Extracted tarball into a clean temporary directory and compiled with Tectonic (`CLEAN_ROOM_ARXIV_EXIT=0`). |

---

## Cycle 3 — Live Cross-OS CI, Six-Kernel Comparator & Final Zero-Defect Regression

| ID | Class | Location | Finding | Resolution & Verification |
| --- | --- | --- | --- | --- |
| C3-01 | `error` | `native/c/Makefile`, `native/c/tsotchke_quantum_bridge.c` | On Linux glibc (`ubuntu-latest`), `-std=c11` without `_POSIX_C_SOURCE` hid `pid_t` required by vendored `third_party/quantum_rng/src/quantum_rng/quantum_rng.h`. | Added `-D_POSIX_C_SOURCE=200809L` in `Makefile` and `#ifndef _WIN32` `#include <sys/types.h>` in `tsotchke_quantum_bridge.c`; verified green on Ubuntu Linux CI with ASan/UBSan and 6-way SHA-256 consensus. |
| C3-02 | `hole` | `.github/workflows/ci.yml` (live tamper rejection step) | Appending an unreferenced `theorem tamper_sorry_probe : False := by sorry` to `PalomarSolution.lean` was pruned by `lake comparator` (which only exports the 20 declarations in `PalomarChallenge.lean`), so the tamper test did not perturb an exported proof. | Updated the tamper test to replace the proof body of exported `t5d_e6_irreducibility` with `by sorry`, proving `lake comparator --config comparator.json --paranoid` rejects tampered exported proofs while accepting the genuine solution across all 6 kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). |

### Playbook v1.3 Ten-Pass Manuscript & Artifact Verification Scorecard

| Pass | Criterion | Score | Verification Evidence |
| --- | --- | --- | --- |
| 1 | Novelty & non-triviality of open problems | PASS | 4/4 open problem clusters of `arXiv:2611.31953v1` + exact 21-orbit reduction of `arXiv:2610.06402v1` + independent `E6` certification of `arXiv:2609.11903v1` |
| 2 | Formal proof completeness (zero `sorry`/`admit`/`native_decide`) | PASS | `lake build` 17/17 (0 warnings), `VerifyAxioms.lean` 30/30 strictly standard axioms, `leanchecker --fresh` PASS |
| 3 | Non-vacuity & adversarial sharpness | PASS | 5 concrete witnesses (`NonVacuity.lean`) + 5 negative refutations (`AdversarialTests.lean`) |
| 4 | Statement fidelity (paper $\leftrightarrow$ Lean) | PASS | 100% verbatim `PalomarSolution.lean` names in `paper/main.tex` Table 1 and `docs/statement-fidelity.md` |
| 5 | Multi-engine independent differential verification | PASS | 6/6 zero-float engines share identical SHA-256 `ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439` |
| 6 | Numerical companion epistemic quarantine | PASS | QGTL, QRNG, Moonlab WASM, Eshkol AD all explicitly tagged `"epistemic_tier": "numerical_approximation"` |
| 7 | Citation integrity (live Crossref + arXiv retraction audit) | PASS | 17/17 live-verified (`13` Crossref DOIs + `4` arXiv IDs), `0` retracted, `0` errors (`results/citation_audit.json`) |
| 8 | Manuscript typography & clean-room arXiv compilation | PASS | 0 Overfull hboxes, 0 LaTeX/hyperref/Float warnings, clean-room `dist/arxiv_submission.tar.gz` compiles exit `0` |
| 9 | Honest limitations, open problems & AI/CRediT disclosures | PASS | Wang–Zhang Conjecture 2 explicitly OPEN; `0/1,900` Mega-Atlas retired; CRediT, COI, AI disclosure, `ERRATA.md`, no LLC |
| 10 | Build Standard v1.2.0 + cryptographic provenance + live CI | PASS | `Audit-Repo.ps1` **100.0%**, DigiCert `.tsr` + 3-calendar `.ots` verified with negative tamper test, live GitHub 6-kernel CI green |

**Cycle 3 Open Findings Across All 10 Taxonomy Classes:** `0` (`bug: 0, error: 0, issue: 0, problem: 0, concern: 0, dilemma: 0, conflict: 0, gap: 0, hole: 0, blindspot: 0`).

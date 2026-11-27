# Adversarial Red-Team & Self-Audit Review (`docs/reviews/red-team-review.md`)

This adversarial red-team review systematically attacks every mathematical proof, Lean formalization boundary, native implementation, and epistemic claim in `schur-clifford-frontier` (Build Standard v1.2.0 `B45`, Playbook v1.3).

## Attack Surface Checklist

### 1. Vacuity & Weakened-Statement Attacks on Lean Proofs
- **Attack:** Could universal theorems (`T1a/b`, `T2a/b`, `T3a`, `T4a/b`, `T5c`) hold vacuously because their hypothesis bundles are unsatisfiable?
  - **Defense:** `lean/SchurClifford/NonVacuity.lean` explicitly constructs concrete inhabitants of every single universal hypothesis bundle and proves their types inside the Lean 4.35.0 kernel (all 5 witnesses audited in `VerifyAxioms.lean`).
- **Attack:** Are any hypotheses redundant or hiding a stronger assumption than stated in `paper/main.tex`?
  - **Defense:** `lean/SchurClifford/AdversarialTests.lean` proves 5 explicit negative refutations showing that dropping any hypothesis (full support of $H_1$, full kernel support of $H_2$, full row rank of $H_2$, Frobenius saturation over $\mathbb{F}_8$, or $\chi \in C_X^\perp$) falsifies the conclusion.
- **Attack:** Could `PalomarSolution.lean` sneak in `Lean.ofReduceBool` via `native_decide`, custom `axiom`, or `sorry`?
  - **Defense:** `lean/comparator.json` restricts permitted axioms strictly to standard Lean axioms; CI runs 6 independent kernels (`lake comparator --config comparator.json --paranoid`) plus a live `sorry`-injection tamper test asserting non-zero rejection; `scripts/check_readme_axioms.py` verifies `README.md` against `results/lean_axioms.txt` byte-for-byte.

### 2. Native Code & Assembly Attacks
- **Attack:** Could the x86-64 NASM assembly kernel (`native/asm/gf8_schur_kernel.asm`) have an ABI bug between Windows x64 (`rcx, rdx`) and Linux SysV (`rdi, rsi`), or macro flag drift?
  - **Finding caught during hardening (`bug` + `conflict`):** `native/c/fuzz_schur.c` initially checked `#ifdef USE_NASM_ASM` while `native/c/Makefile` passed `-DUSE_ASM_KERNEL`, silently compiling the fuzz harness without exercising the NASM symbols when built via `make`!
  - **Resolution:** Standardized both `fuzz_schur.c` and `clifford_ceiling_c11.c` on `-DUSE_ASM_KERNEL`, verified with `nasm -f win64 -DWIN64` on Windows (100,000/100,000 fuzz iterations PASS) and `nasm -f elf64 -DSYSV` in Linux CI.
- **Attack:** Could C/C++ implementations rely on undefined behavior or signed overflow?
  - **Defense:** Strict `-Wall -Wextra -Werror`, Linux CI runs under `-fsanitize=address,undefined`, `native/c/cbmc_harness.c` provides bounded model checks, and exact JSON digests are cross-checked against `#![forbid(unsafe_code)]` Rust and Zig `-O ReleaseSafe`.

### 3. Epistemic Overclaiming Attacks
- **Attack:** Does the paper blur the partial Pillar V reduction into claiming Wang & Zhang Conjecture 2 is solved, or claim Mega-Atlas retirements?
  - **Defense:** `paper/main.tex` (Abstract, Section 7 Open Problem 7.1, Section 9 Limitations), `CLAIMS.md`, `LIMITATIONS.md`, and `docs/mega-atlas-cross-reference.md` explicitly state that Conjecture 2 remains **OPEN** and that **`0 / 1,900`** Mega-Atlas grand problems are retired.
- **Attack:** Could float64 diagnostics (QGTL, QRNG, Moonlab WASM, Eshkol AD) be mistaken for exact proofs?
  - **Defense:** Every numerical companion JSON file carries `"epistemic_tier": "numerical_approximation"`, is isolated in Table 1 (`Aux-1..3`), and never feeds into Lean or the 6-engine SHA-256 digest.

### 4. Bibliographic & Formatting Attacks
- **Attack:** Could any citation in `paper/references.bib` be hallucinated, mistitled, or retracted?
  - **Defense:** `scripts/check_citations.py` verified 17/17 references live against Crossref (13 DOIs) and arXiv (4 preprints) with 0 errors and 0 retractions (`results/citation_audit.json`).
- **Attack:** Does `dist/arxiv_submission.tar.gz` actually compile in a clean directory without repo-relative paths?
  - **Defense:** Extracted into an empty temporary directory and compiled with Tectonic (`CLEAN_ROOM_ARXIV_EXIT=0`, 0 Overfull hboxes, 0 LaTeX/hyperref warnings).

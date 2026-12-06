# Adversarial Red-Team & Self-Audit Review (`docs/reviews/red-team-review.md`)

This adversarial red-team review systematically attacks every mathematical proof, Lean formalization boundary, native implementation, and epistemic claim in `schur-clifford-frontier` (Build Standard v1.2.0 `B45`, Playbook v1.3).

## Attack Surface Checklist

### 1. Vacuity & Weakened-Statement Attacks on Lean Proofs
- **Attack:** Could universal theorems (`T1a/b`, `T2a/b`, `T3a`, `T3d`, `T4a/b`, `T4c`, `T5c`) hold vacuously because their hypothesis bundles are unsatisfiable?
  - **Defense:** `lean/SchurClifford/NonVacuity.lean` explicitly constructs concrete inhabitants of every single universal hypothesis bundle (7 complete witnesses including `nv_pillar3_gf9_hypotheses_inhabited` and `nv_pillar4_3copy_nogo_hypotheses_inhabited`) and proves their types inside the Lean 4.35.0 kernel (all audited in `VerifyAxioms.lean` and swept across all 717 `SchurClifford.*` declarations in `VerifyAllDecls.lean`).
- **Attack:** Are any hypotheses redundant or hiding a stronger assumption than stated in `paper/main.tex`?
  - **Defense:** `lean/SchurClifford/AdversarialTests.lean` proves 6 explicit negative refutations showing that dropping key hypotheses (HGP saturation conditions, Schur-defect cubic non-degree-2 witness, Frobenius saturation over $\mathbb{F}_8$, uniformity of strictly preserving weighted-square phases on $Q_3^* = [[64,56,2]]_5$, $\chi \in C_X^\perp$ in 2-local escape via `adv_2local_nonorth_chi_refuted`, or $E_6$ Lagrangian non-invariance) falsifies the false variant.
- **Attack:** Could `PalomarSolution.lean` sneak in `Lean.ofReduceBool` via `native_decide`, custom `axiom`, or `sorry`?
  - **Defense:** `lean/comparator.json` restricts permitted axioms strictly to standard Lean axioms; `VerifyAllDecls.lean` audits all 717 `SchurClifford.*` declarations; CI runs 6 independent kernels (`lake comparator --config comparator.json --paranoid`) plus **dual live tamper tests** injecting both `sorry` and a custom `axiom` into exported `t5d_e6_irreducibility` and asserting non-zero rejection; `scripts/check_readme_axioms.py` verifies `README.md` against `results/lean_axioms.txt` byte-for-byte.

### 2. Native Code & Assembly Attacks
- **Attack:** Could the x86-64 NASM assembly kernel (`native/asm/gf8_schur_kernel.asm`) have an ABI bug between Windows x64 (`rcx, rdx`) and Linux SysV (`rdi, rsi`), or macro flag drift?
  - **Finding caught during hardening (`bug` + `conflict`):** `native/c/fuzz_schur.c` initially checked `#ifdef USE_NASM_ASM` while `native/c/Makefile` passed `-DUSE_ASM_KERNEL`, silently compiling the fuzz harness without exercising the NASM symbols when built via `make`!
  - **Resolution:** Standardized both `fuzz_schur.c` and `clifford_ceiling_c11.c` on `-DUSE_ASM_KERNEL`, verified with `nasm -f win64 -DWIN64` on Windows (100,000/100,000 fuzz iterations PASS) and `nasm -f elf64 -DSYSV` in Linux CI.
- **Attack:** Could C/C++ implementations rely on undefined behavior or signed overflow?
  - **Defense:** Strict `-Wall -Wextra -Werror`, Linux CI runs under `-fsanitize=address,undefined`, `native/c/cbmc_harness.c` provides bounded model checks, and exact JSON digests are cross-checked against `#![forbid(unsafe_code)]` Rust and Zig `-O ReleaseSafe`.

### 3. Epistemic Overclaiming Attacks
- **Attack:** Does the paper blur the partial Pillar V reduction into claiming Wang & Zhang Conjecture 2 is solved, or claim Mega-Atlas retirements?
  - **Defense:** `paper/main.tex` (Abstract, Section 7 Open Problem 7.1, Section 9 Limitations), `CLAIMS.md`, `LIMITATIONS.md`, and `docs/mega-atlas-cross-reference.md` explicitly state that Conjecture 2 remains **OPEN** and that **`0 / 2,000`** Mega-Atlas grand problems are retired.
- **Attack:** Could float64 diagnostics (QGTL, QRNG, Moonlab WASM, Eshkol AD) be mistaken for exact proofs?
  - **Defense:** Every numerical companion JSON file carries `"epistemic_tier": "numerical_approximation"`, is isolated in Table 1 (`Aux-1..3`), and never feeds into Lean or the 6-engine SHA-256 digest.

### 4. Bibliographic, Proof-Sketch & Formatting Attacks
- **Attack:** Could any citation in `paper/references.bib` be hallucinated, mistitled, or retracted?
  - **Defense:** `scripts/check_citations.py` verified 17/17 references live against Crossref (13 DOIs) and arXiv (4 preprints) with 0 errors, 0 retractions, and token-Jaccard title overlap $\ge 0.70$ (`results/citation_audit.json`).
- **Attack:** Did any manuscript proof sketches drift from the actual Lean kernel proof terms?
  - **Defense (`v1.1.0` red-team audit catch):** Three minor prose drifts (`T1a` $y_t$ vs $y=e_{j_2}$, `T3a` $r \mapsto \lambda r$ vs Vandermonde $c \mapsto \lambda c$ + twisted $\Delta^2$, `IsDegLe2` $B(x,x)$ vs char-2 polarization) were caught during the `v1.1.0` hardening audit, corrected in `paper/main.tex`, and transparently logged in `ERRATA.md`.
- **Attack:** Does `dist/arxiv_submission.tar.gz` actually compile in a clean directory without repo-relative paths?
  - **Defense:** Extracted into an empty temporary directory and compiled with Tectonic (`CLEAN_ROOM_ARXIV_EXIT=0`, 0 Overfull hboxes, 0 LaTeX/hyperref warnings).

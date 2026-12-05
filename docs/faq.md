# Frequently Asked Questions (`docs/faq.md`)

## 1. Does this paper solve Wang & Zhang's Conjecture 2 (`C_k(4) <= GSC(4)`)?

**No.** Pillar V (`T5a`–`T5b`) certifies a finite 21-representative reduction of all $32{,}768$ encoded $(p, q)$ pairs and derivative rank 14 on the 7 listed quartic representative inputs in Lean (with full $\mathrm{AGL}(4,2)$ BFS orbit partition and orbit-wide rank transport verified in our six exact engines). Resolving the remaining 14 non-quartic representatives with potentially non-Clifford target corrections $U Z^c U^\dagger \notin \mathcal{C}_2(4)$ remains explicitly **open** (see `paper/main.tex` Open Problem 7.1, `CLAIMS.md`, and `LIMITATIONS.md`).

## 2. Does Refutation \#1 contradict Guzmán-Vega et al. (`arXiv:2611.31953v1`)?

**No.** Guzmán-Vega et al. proved the Schur-saturation Clifford ceiling over **prime fields $\mathbb{F}_p$** and explicitly asked in Section 6.1 (OP2) whether it generalizes to non-prime fields $\mathbb{F}_{p^r}$ ($r \ge 2$). Refutation \#1 (`t3b_gf8_refutation1`) addresses OP2 by showing that naive classical saturation $D * D = \mathbb{F}_8^n$ is insufficient over $\mathbb{F}_8$ (our $[[12,4,2]]_8$ code has $\dim(D*D)=12$ yet admits the strictly CSS-preserving additive-degree-3 phase $\sum x_i^7$, whose standard trace phase also has $\operatorname{Tr}(\Delta^3 F) = 1 \ne 0$), while **full coordinate support of $C_X$** together with Frobenius saturation $D * D^{(2)} = \mathbb{F}_8^n$ restores the additive-degree-2 ceiling (`t3a_gf8_frobenius_ceiling`).

## 3. Why zero Mathlib in Lean 4.35.0?

Zero-Mathlib Lean eliminates multi-gigabyte cache downloads, insulates proofs from Mathlib churn, enables clean Palomar `module` isolation, and allows six independent type-checkers (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) to verify the entire proof artifact from first principles in seconds.

## 4. Are QGTL, Quantum RNG, Moonlab WASM, or Eshkol AD used inside any Lean proof?

**No.** All four are strictly quarantined auxiliary diagnostics tagged `"epistemic_tier": "numerical_approximation"`. Removing them changes zero Lean theorems and zero bits of the 6-engine exact canonical SHA-256 digest (`ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`).

## 5. Why do the two-local escape gates on $Q_3^*$ not violate Eastin–Knill?

Eastin–Knill forbids universal *single-site transversal* (1-local) fault-tolerant gate sets. Pillar IV's phases $F_\chi(x) = Q_{\mathrm{unif}}(x)\langle \chi, x\rangle$ and $Q_{\mathrm{unif}}(x)^2$ on $Q_3^* = [[64,56,2]]_5$ are **2-local** within a code block (coupling pairs of physical qudits); they break the 1-local additive-degree-2 ceiling while remaining strictly CSS-preserving, and require flag gadgets or multi-block folding for circuit-level fault tolerance.

## 6. How can I verify every theorem in under one minute?

Run `cd lean && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution`, then verify `python scripts/check_readme_axioms.py` and `python examples/quickstart.py`. See [REPLICATION.md](../REPLICATION.md).

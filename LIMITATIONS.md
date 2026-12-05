# Limitations, Threats to Validity, and Real-vs-Metaphor Disclosures

This document records explicit boundaries of `schur-clifford-frontier` (Build Standard v1.2.0 `B41` and Playbook v1.3).

## 1. Review and Publication Status

- This repository accompanies an **independent research preprint** by Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`).
- It has **not** undergone external journal peer review. No DOI or journal acceptance is claimed unless independently minted and added via `ERRATA.md` / `CHANGELOG.md`.

## 2. Explicit Scope Boundaries & Open Problems

1. **Wang & Zhang Conjecture 2 Remains Open:** Pillar V (`T5a`–`T5b`) reduces all $32{,}768$ four-qubit Galois cocycles to exactly 21 $\mathrm{AGL}(4,2)$-orbits and proves universal full derivative rank 14 on all 7 quartic orbits ($16{,}384$ cocycles). It does **not** prove or disprove $\mathcal{C}_k(4) \subseteq \mathsf{GSC}(4)$ for all $k \ge 5$, because low-degree and cubic cocycles with non-Clifford target corrections $U Z^c U^\dagger \notin \mathcal{C}_2(4)$ remain open.
2. **Mega-Atlas Grand Open Problems:** This work retires **0 of the 2,000** canonical grand open problems in the cross-archive Mega-Atlas (see `docs/mega-atlas-cross-reference.md`). All formal resolutions address the 2026 arXiv frontier problems of Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales (`arXiv:2611.31953v1`), Wang & Zhang (`arXiv:2610.06402v1`), and de Silva & Lautsch (`arXiv:2609.11903v1`).
3. **Physical Fault-Tolerance Caveat for Pillar IV (Two-Local Gates):** The 2-local cubic ($F_\chi = Q_{\mathrm{unif}}\langle \chi, x\rangle$) and quartic ($Q_{\mathrm{unif}}^2$) escape gates strictly preserve the CSS codespace and achieve 56/56 individual mode addressability on $Q_3^* = [[64,56,3]]_5$, but because they couple pairs of physical qudits within a single code block, they are **not** single-site transversal. Achieving circuit-level fault tolerance requires flag gadgets, code switching, or multi-block folding beyond the algebraic scope of Pillar IV.
4. **General Prime Powers $\mathbb{F}_{p^r}$ ($r \ge 3, p \ge 3$):** Pillar III completely settles $\mathbb{F}_8$ ($2^3$) and $\mathbb{F}_9$ ($3^2$). Characterizing the minimal Frobenius-saturation ideal for arbitrary prime powers $p^r$ ($r \ge 3, p \ge 3$) is left for future work.
5. **Bounded Model Checking & TLA+ Scope:** `native/c/cbmc_harness.c` is compiled and executed exhaustively under C11 and ASan/UBSan in CI (and ready for `cbmc -DCBMC`), while `spec/SchurCliffordStateMachine.tla` (+ `.cfg`) models the high-level verification state machine (TLC is not preinstalled on default GitHub runners). Mathematical soundness rests strictly on the zero-Mathlib Lean 4.35.0 kernel proofs (718 declarations swept via `VerifyAllDecls.lean`) and Palomar Comparator, not on bounded checks alone. See `docs/statement-fidelity.md` for explicit paper-to-Lean bridges (LP/BB and intermediate ranks, polynomial-degree-to-Clifford-hierarchy bridge, `⟨aglGen⟩ = AGL(4,2)` bitmask bridge, and Lagrangian/E_6 identification).

## 3. Real vs. Metaphor (No Anthropomorphic or Inflated Language)

| Term Used | Literal Technical Meaning in This Repository | What It Does **Not** Mean |
| --- | --- | --- |
| **Clifford ceiling** | Vanishing of all strictly CSS-preserving 1-local diagonal phases of additive degree $\ge 3$ (`IsDegLe2`). | Does not imply impossibility of fault-tolerant universal computation via magic-state distillation, code switching, or non-1-local gates. |
| **Escape / Breach** | Explicit algebraic construction of a strictly CSS-preserving gate with $\Delta^3 \ne 0$ (or $\Delta^4 \ne 0$) once a hypothesis of the 1-local prime-field theorem (prime field or 1-locality) is relaxed. | Does not contradict Guzmán-Vega et al.'s theorem inside its stated hypotheses. |
| **Six-kernel verification** | Running `lake comparator --paranoid` invoking six independent Lean type-checkers (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) against `PalomarChallenge.lean` and `PalomarSolution.lean`. | Does not validate external prose unless cross-checked against `docs/statement-fidelity.md`. |
| **Quantum RNG (`third_party/quantum_rng`)** | Deterministic ChaCha20/seeded stress-test API compiled from vendored `tsotchke/quantum_rng` in offline CI (`epistemic_tier: numerical_approximation`). | Does **not** draw live hardware quantum entropy during deterministic CI runs, and plays zero role in any Lean proof. |
| **Numerical companions (QGTL / Moonlab / Eshkol)** | IEEE-754 float64 checks verifying continuous Fubini-Study / Berry curvature, 3-qubit state-vector $E_6$ Pauli conjugation, and forward-mode dual-number AD to $\sim 10^{-15}$. | Strictly quarantined as `numerical_approximation`; never used as axioms or proof steps. |

## 4. AI-Assistance Disclosure

This project was developed under human direction (Alexander Stephen Donahue) with substantial AI assistance (Google Gemini / Antigravity) across theorem discovery, zero-Mathlib Lean 4 formalization, multi-language implementation, forensic hardening, and manuscript preparation. Every mathematical proof is machine-checked from first principles by the Lean 4.35.0 kernel and six independent kernels without relying on AI trust.

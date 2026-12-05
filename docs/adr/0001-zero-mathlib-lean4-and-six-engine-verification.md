# ADR 0001: Zero-Mathlib Lean 4.35.0, Palomar Module Isolation, Six-Engine Exact Consensus, and Quarantined Numerical Companions

- **Status:** Accepted
- **Date:** 2026-11-26
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)

## Context

Formalizing five linked open-problem clusters across prime fields, prime-power finite fields ($\mathbb{F}_8, \mathbb{F}_9$), 2-local diagonal phases on $Q_3^* = [[64,56,2]]_5$, and the 32,768-element $\mathrm{AGL}(4,2)$ Galois cocycle space presents a classic verification dilemma:

1. Importing Mathlib speeds up boilerplate ring/matrix tactics, but pulls millions of lines of transitive dependencies, slows clean-room CI, complicates multi-kernel verification (`nanoda`, `lean4lean`, `con-leche`, `con-ron`), and risks subtle definition mismatches against external checkers.
2. Large finite checks (e.g., 2,048 Boolean quotient functions or 262,144 $\mathbb{F}_8$ transitions) tempt authors to use `native_decide`, which adds `Lean.ofReduceBool` to the trusted code base (relying on the C compiler instead of the Lean kernel).
3. Continuous geometric diagnostics (QGTL Fubini-Study metric, Moonlab WASM state vectors, Eshkol dual-number AD) use IEEE-754 floating-point arithmetic, which must never contaminate exact algebraic proofs.

## Decision

1. **Zero-Mathlib Lean 4.35.0 with Palomar `module` Headers:** Build `CRing`, `CField`, `F5`, `F8`, `F9`, `F11`, CSS subspaces, discrete finite differences, and divide-and-conquer kernel reduction (`checkPow2`, `BTree`, `decide +kernel`) strictly on Lean 4.35.0 core with zero external dependencies, zero `native_decide`, and zero custom axioms, exporting frozen theorem signatures in `PalomarChallenge.lean` for 6-kernel `lake comparator --paranoid`.
2. **Six Independent Exact Zero-Float Engines:** Cross-check every finite invariant in Python, an independent brute-force naive oracle, ISO C11 + dual-ABI x86-64 NASM, ISO C++20, safe Rust (`#![forbid(unsafe_code)]`), and Zig 0.17.0, requiring bit-for-bit identical SHA-256 canonical JSON (`ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`).
3. **Strict Epistemic Quarantine for Float64 Companions:** Label all QGTL, QRNG, Moonlab WASM, and Eshkol AD outputs with `"epistemic_tier": "numerical_approximation"` and exclude them from Lean proof inputs and exact digests.

## Consequences

- **Positive:** All six independent Lean kernels can verify `PalomarSolution.lean` in clean-room CI without Mathlib caches; zero `Lean.ofReduceBool` enters the axiom footprint; every finite computation is independently corroborated across six memory models and compilers.
- **Trade-off:** Pure-kernel verification of `Pillar5Galois.lean` requires careful GMP-friendly arithmetic (avoiding `Nat.xor`/`Nat.land` inside large `decide +kernel` reductions and replacing $O(N)$ `Array.get!` with $O(\log N)$ `BTree` lookup), which is well worth the airtight soundness guarantee.

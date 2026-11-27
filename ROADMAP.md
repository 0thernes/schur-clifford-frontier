# Roadmap

## Completed in `v1.0.0`

- **Pillar I (`T1a`–`T1c`):** Universal Schur-product characterization of the
  1-local Clifford ceiling and explicit saturation of $\mathrm{HGP}(H_{\mathrm{rep}3}, H_{\mathrm{rep}3}) = [[13,1,3]]_p$
  for all primes $p \ge 5$ (zero-Mathlib Lean 4.35.0).
- **Pillar II (`T2a`–`T2c`):** Universal 1-local defect algebra, exact defect
  classification $\dim \mathcal{D} = 1$ on $\mathrm{RS}_{10}$ over $\mathbb{F}_{11}$,
  and generalized Reed-Solomon cubic escape criterion.
- **Pillar III (`T3a`–`T3b`):** Universal prime-power Frobenius bypass
  over $\mathbb{F}_{p^r}$ ($r \ge 2$) with explicit $\mathbb{F}_8$ and
  $\mathbb{F}_9$ CSS-preserving non-Clifford witnesses.
- **Pillar IV (`T4a`–`T4d`):** Universal 2-local level-3 and level-4 escape,
  complete 56/56 mode addressability on $Q_3^* = [[64,56,3]]_5$, universal 3-copy
  CCZ / 1-local no-go, and sharp contrast with 2-local cubic rigidity on
  $\mathrm{HGP}[[13,1,3]]_5$.
- **Pillar V (`T5a`–`T5d`):** Exact 21-orbit $\mathrm{AGL}(4,2)$ collapse of
  all 32,768 four-qubit Galois cocycles, universal quartic full-rank-14 theorem
  (16,384 cocycles), universal rank-2 stabilizer hyperplane for arbitrary $n$,
  and independent $E_6$ $\mathrm{Sp}(6,\mathbb{F}_2)$ irreducibility certificate.
- **Multi-Engine Verification:** 6-way bit-for-bit SHA-256 agreement (Python,
  Naive Oracle, C11+x86-64 NASM, C++20, safe Rust, Zig 0.17) + Tsotchke
  QGTL/QRNG, Moonlab WASM, and Eshkol AD numerical companion checks.

## Planned Future Directions (`v1.1+`)

1. **Cubic & Quadratic Orbit Resolution (`n = 4` $\mathcal{C}_k \stackrel{?}{=} \mathcal{GSC}$):**
   Extend Pillar V's derivative-rank obstruction to the remaining 14 non-quartic
   $\mathrm{AGL}(4,2)$ orbits (Wang & Zhang Conjecture 2 remains open).
2. **Higher-Dimensional Lifted Product & Quantum Tanner Codes:** Test whether
   2-local uniform invariants $Q_{\mathrm{unif}}$ persist on asymptotically good
   qLDPC families over prime and prime-power fields.
3. **Fault-Tolerant Circuit Synthesis:** Compile the 56 individually addressable
   2-local cubic gates $F_{\chi_{-\gamma}}$ on $Q_3^*$ into depth-minimized
   transversal / folded physical schedules with circuit-level noise decoding.

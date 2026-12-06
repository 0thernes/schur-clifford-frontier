# Roadmap

## Completed in `v1.0.0`

- **Pillar I (`T1a`–`T1d`):** Partial progress on OP1(a): conditional HGP Schur saturation over any field $F$ (`T1a` first-block, `T1b` full both-block), explicit saturation of $\mathrm{HGP}(H_{\mathrm{rep}3}, H_{\mathrm{rep}3}) = [[13,1,3]]_5$ (`T1c`), and 3 sharp hypothesis-drop obstructions (`T1d`), plus 3 computed LP/BB instances over $\mathbb{F}_5$ (family-level LP/BB remains open).
- **Pillar II (`T2a`–`T2c`):** Universal Schur-defect auto-CSS promotion (`T2a`), cubic additive-degree-$>2$ criterion (`T2b`), and two concrete separation examples (`[[4,1,2]]_5` vs. $\mathrm{RS}[[10,1,3]]_{11}$, `T2c`), accompanied in the paper by the coordinatewise-cube quotient criterion (coinciding with $D^{*3}$ for $\operatorname{char}(F) \notin \{2,3\}$).
- **Pillar III (`T3a`–`T3d`):** Universal $\mathbb{F}_8$ Frobenius ceiling (`T3a`) and $\mathbb{F}_9$ disjunction ceiling (`T3d`) under full $C_X$ coordinate support, plus $\mathbb{F}_8$ Refutation \#1 ($[[12,4,2]]_8$, `T3b`) and two-way separation witnesses (`T3c`, `T3d`).
- **Pillar IV (`T4a`–`T4d`):** Conditional general 2-local cubic/quartic CSS preservation and witness-gated additive-degree escape (`T4a`–`T4b`), concrete verified 56/56 linear-factor mode selection on $Q_3^* = [[64,56,2]]_5$ (corrected from `[[64,56,3]]_5` in erratum), vanishing of weights for coordinatewise trilinear forms vanishing on $C_X \times D \times D$ & $Q_3^*$ weighted-square no-go (`T4c`), and sharp contrast with 2-local homogeneous cubic rigidity on $\mathrm{HGP}[[13,1,3]]_5$ (`T4d`).
- **Pillar V (`T5a`–`T5d`):** Bijective `aglGen` generators on `Fin 16` and direct `AglEquiv` 21-representative reduction of all 32,768 encoded four-qubit cocycles (`T5a`), explicit derivative-rank-14 checks on 7 quartic representative inputs (`T5b`; full $\mathrm{AGL}(4,2)$ BFS orbit partition and transport verified in exact engines), formalized auxiliary arbitrary-$n$ binary linear-algebra hyperplane lemma (`T5c`), and independent $E_6$ $\mathrm{Sp}(6,\mathbb{F}_2)$ irreducibility certificate (`T5d`).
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
3. **Fault-Tolerant Circuit Synthesis:** Compile the 56 linear-factor-selected
   2-local cubic phases $F_{\chi_{-\gamma}}$ on $Q_3^* = [[64,56,2]]_5$ (and higher-distance generalizations) into depth-minimized
   folded physical schedules with circuit-level noise decoding.

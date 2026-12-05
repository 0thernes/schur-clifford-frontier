# Statement Fidelity Audit (`docs/statement-fidelity.md`)

Every headline theorem, non-vacuity witness, adversarial sharpness refutation, and open problem in `paper/main.tex` is mapped below to its exact Lean 4.35.0 constant in `lean/PalomarChallenge.lean`, `lean/PalomarSolution.lean`, and `lean/SchurClifford/`, ensuring zero prose-to-proof drift.

## Headline Theorems (20 Targets)

| Paper Ref | Claim ID | Palomar Public Constant (`SchurClifford.Palomar.*`) | Internal Proof Constant (`SchurClifford.*`) | Quantified Scope in Lean |
| --- | --- | --- | --- | --- |
| Thm 3.1 (Block 1) | `T1a` | `t1a_hgp_block1_saturation` | `Pillar1.t1a_hgp_block1_basis_saturation` | Arbitrary `CField F`, arbitrary `r1 n1 r2 n2 : Nat`, arbitrary `H1 H2` satisfying (i)–(ii) |
| Thm 3.1 (Full) | `T1b` | `t1b_hgp_full_saturation` | `Pillar1.t1b_hgp_full_schur_saturation` | Arbitrary `CField F`, arbitrary `r1 n1 r2 n2 : Nat`, arbitrary `H1 H2` satisfying (i)–(iii) |
| Thm 3.2 (Concrete) | `T1c` | `t1c_hgp_rep3_saturated` | `Pillar1.t1c_hgp_rep3_13_1_3_saturated` | Explicit `HGP(H_rep3, H_rep3) = [[13,1,3]]_5` over `Fin 5` |
| Thm 3.2 (Sharpness) | `T1d` | `t1d_hgp_sharpness` | `Pillar1.t1d_hgp_sharpness_obstructions` | Explicit counterexample pairs dropping (i), (ii), or (iii) |
| Thm 4.1(a) | `T2a` | `t2a_schur_defect_auto_css` | `Pillar2.t2a_schur_defect_auto_css_promotion` | Arbitrary `CRing R`, arbitrary `n d : Nat`, `1 <= d`, arbitrary `CX <= D`, any `alpha in A_d` |
| Thm 4.1(b) | `T2b` | `t2b_cubic_defect_nonclifford` | `Pillar2.t2b_cubic_defect_logical_nonclifford` | Arbitrary `CRing R`, arbitrary `CX <= D`, `alpha in A_3`, `6 * F(r) != 0` |
| Thm 4.2 | `T2c` | `t2c_defect_separation` | `Pillar2.t2c_defect_trivial_vs_nontrivial_separation` | `[[4,1,2]]_5` trivial (`kappa_3 = 2`, `F = 0` on `D`) vs. `RS[[10,1,3]]_11` (`kappa_3 = 4`, `F(x^2) = 10 != 0`) |
| Thm 5.1 | `T3a` | `t3a_gf8_frobenius_ceiling` | `Pillar3.t3a_gf8_frobenius_schur_ceiling` | Arbitrary `n : Nat`, arbitrary subspaces `CX, D <= GF8^n` with full `CX` support and `D * D^(2) = GF8^n` |
| Thm 5.2(a) | `T3b` | `t3b_gf8_refutation1` | `Pillar3.t3b_gf8_classical_saturated_nonclifford_refutation` | Explicit `[[12,4,2]]_8` code over `GF8`: classical saturated, Frobenius unsaturated, `x^7` strictly CSS & `Not (IsDegLe2)` |
| Thm 5.2(b) | `T3c` | `t3c_gf8_reverse_sep` | `Pillar3.t3c_gf8_reverse_separation_cyc7` | Explicit cyclic length-7 code over `GF8`: classically unsaturated, Frobenius-saturated, Clifford-ceiled |
| Thm 5.3 | `T3d` | `t3d_gf9_disjunction_ceiling` | `Pillar3.t3d_gf9_disjunction_ceiling_and_separation` | Arbitrary `n : Nat`, subspaces over `GF9` satisfying `(D*D=GF9^n) \/ (D*D^(3)=GF9^n)` + witnesses `(6,5)` & `(5,8)` |
| Thm 6.1(a) | `T4a` | `t4a_universal_2local_escape` | `Pillar4.t4a_universal_2local_level3_escape_and_addressability` | Arbitrary `CRing R`, `CX, D` with `unifQuad` strictly CSS, any `chi in CX^perp` |
| Thm 6.1(b) | `T4b` | `t4b_universal_level4_escape` | `Pillar4.t4b_universal_2local_level4_escape` | Arbitrary `CRing R`, `CX, D` with `unifQuad` strictly CSS, `24 * Q_unif(u)^2 != 0` |
| Thm 6.2(a) | `T4a-Q3*` | `t4a_q3_star_56_modes_escape` | `Pillar4.t4a_q3_star_all_56_modes_escape` | Exhaustive kernel proof across all 56/56 logical modes on `Q3* = [[64,56,3]]_5` + level-4 `Q_unif^2` |
| Thm 6.2(b) | `T4c` | `t4c_1local_and_3copy_nogo` | `Pillar4.t4c_1local_addressability_and_3copy_ccz_nogo` | Arbitrary `CField F` (3-copy CCZ no-go) + explicit `Q3*` 1-local quadratic constancy (`dim = 1`) |
| Thm 6.2(c) | `T4d` | `t4d_hgp13_rigidity` | `Pillar4.t4d_hgp13_2local_cubic_rigidity` | Explicit `HGP[[13,1,3]]_5` over `Fin 5`: all 2-local homogeneous cubics vanish on `D` (29-term dual tensor cert) |
| Thm 7.1(a) | `T5a` | `t5a_agl42_collapse_21` | `Pillar5.t5a_agl42_21_orbit_collapse` | All `32,768` pairs `(p, q mod RM(1,4))` under `AGL(4,2)`: 8 `q`-orbits, 21 `(p,q)`-orbits, invariant separation, sum = 32,768 |
| Thm 7.1(b) | `T5b` | `t5b_quartic_full_rank_14` | `Pillar5.t5b_quartic_universal_full_rank_14` | All 7 quartic `AGL(4,2)` orbits (16,384 cocycles): 14x15 right-inverse certificates verified in kernel |
| Thm 7.2(a) | `T5c` | `t5c_rank2_hyperplane` | `Pillar5.t5c_rank2_stabilizer_hyperplane` | Arbitrary `n : Nat`, arbitrary distinct `u1 != u2 : Fin n -> Bool`, linear hyperplane + involutive complement bijection |
| Thm 7.2(b) | `T5d` | `t5d_e6_irreducibility` | `Pillar5.t5d_e6_sp6_f2_irreducibility` | Explicit `e6A`, `e6B in Sp(6, F2)`: `ord(B)=12`, `M^6+M^3+I=0`, `z^6+z^3+1` irreducible, NO proper nonzero invariant subspace |

## Non-Vacuity & Adversarial Refutation Targets (13 Targets + Exhaustive 742-Decl Sweep)

### Non-Vacuity Witnesses (7 Targets — `SchurClifford.NonVacuity.*`)
- `SchurClifford.NonVacuity.nv_pillar1_hgp_hypotheses_inhabited` (Pillar I: HGP hypotheses (i)–(iii) inhabited)
- `SchurClifford.NonVacuity.nv_pillar2_defect_hypotheses_inhabited` (Pillar II: Schur-defect hypotheses inhabited)
- `SchurClifford.NonVacuity.nv_pillar3_gf8_hypotheses_inhabited` (Pillar III: $\mathbb{F}_8$ Frobenius ceiling hypotheses inhabited)
- `SchurClifford.NonVacuity.nv_pillar3_gf9_hypotheses_inhabited` (Pillar III: $\mathbb{F}_9$ disjunction ceiling hypotheses inhabited)
- `SchurClifford.NonVacuity.nv_pillar4_2local_hypotheses_inhabited` (Pillar IV: `T4a` & `T4b` hypotheses strictly inhabited with `StrictCSSPreserving unifQuad`, `chi ∈ C_X^⊥`, `u ∈ D`, and `24 · Q_unif(u)^2 ≠ 0`)
- `SchurClifford.NonVacuity.nv_pillar4_3copy_nogo_hypotheses_inhabited` (Pillar IV: 3-copy CCZ no-go hypotheses inhabited)
- `SchurClifford.NonVacuity.nv_pillar5_rank2_hypotheses_inhabited` (Pillar V: arbitrary-$n$ rank-2 hyperplane hypotheses inhabited)

### Adversarial Hypothesis-Sharpness Refutations (6 Targets — `SchurClifford.AdversarialTests.*`)
- `SchurClifford.AdversarialTests.adv_hgp_false_variant_refuted`
- `SchurClifford.AdversarialTests.adv_defect_false_variant_refuted`
- `SchurClifford.AdversarialTests.adv_gf8_naive_classical_ceiling_refuted`
- `SchurClifford.AdversarialTests.adv_q3_1local_addressability_refuted`
- `SchurClifford.AdversarialTests.adv_2local_nonorth_chi_refuted` (proves dropping $\chi \in C_X^\perp$ breaks strict CSS preservation of $Q_{\mathrm{unif}}\langle \chi, x\rangle$ on $Q_3^*$)
- `SchurClifford.AdversarialTests.adv_e6_lagrangian_invariance_refuted`

### Exhaustive Environment Sweep (`lean/VerifyAllDecls.lean`)
- `Lean.collectAxioms` verifies all **718** `SchurClifford.*` declarations in the compiled environment strictly within `[propext, Classical.choice, Quot.sound]`.

## Paper-to-Lean Formalization Bridges (Explicitly Disclosed)

1. **Exact Numerical Subspace Dimensions & LP/BB Ranks (`T1`–`T3`):** The compared Lean theorems certify full saturation vs. non-saturation (`∀ w, InSchurProd ... w` vs. `¬ ∀ w, ...`) and explicit witness/vanishing properties; exact intermediate subspace dimensions (`κ_3 = 2, 4`, classical/Frobenius ranks `11, 5, 6, 8`) and LP/BB saturation (`12/12`, `15/15`, `26/26`) are established in `paper/main.tex` and the 6 exact native engines outside the compared Lean declarations.
2. **Additive Polynomial Degree vs. Physical Clifford Hierarchy (`T2`–`T4`):** Lean proves `StrictCSSPreserving` and `IsDegLe2` / `¬ IsDegLe2` / `¬ IsDegLe3` for phase polynomials over rings/fields; identifying diagonal phase polynomials of degree `≤ 2` (`≤ 3`) with physical Clifford hierarchy levels $\mathcal{C}_2$ ($\mathcal{C}_3$) on CSS codespaces is the standard paper/literature bridge (Cui–Gottesman–Krishna 2017; Guzmán-Vega et al. 2026).
3. **`AGL(4,2)` Group Generation & Bitmask Cocycle Encoding (`T5a`–`T5b`):** Lean proves orbit collapse under `AglEquiv` generated by the 5 explicit `Aff4` generators `aglGen` on bitmask-encoded `(p, q)` pairs and verifies the 14-row right-inverse certificates for all 7 quartic representatives; verifying `⟨aglGen⟩ = AGL(4,2)` and matching bitmask encodings to Wang & Zhang's four-qubit Galois cocycles are documented in `paper/main.tex` and the 6 exact engines.
4. **Lagrangian Corollaries & `E_6` Identification (`T5d`):** Lean proves `e6A`, `e6B` preserve `symp6`, `ord(e6B) = 12`, `e6M^6 + e6M^3 + I = 0`, `z^6 + z^3 + 1` is irreducible over `𝔽_2`, and no proper nonzero subspace of `𝔽_2^6` is invariant under both `e6A` and `e6B`; deducing `0/135` invariant Lagrangians (since every Lagrangian is a 3D proper subspace) and identifying `⟨e6A, e6B⟩` with de Silva & Lautsch's `E_6` image is the paper bridge.

## Non-Proof / Open Boundaries

- **Auxiliary Companions (`Aux-1..3`):** QGTL, QRNG, Moonlab WASM, and Eshkol AD are strictly tagged `numerical_approximation` and are **not** claimed as Lean theorems.
- **Open Problem 7.1 (`OP-1`):** Wang & Zhang Conjecture 2 (`C_k(4) <= GSC(4)`) is explicitly documented as OPEN in `paper/main.tex`, `CLAIMS.md`, and `LIMITATIONS.md`.

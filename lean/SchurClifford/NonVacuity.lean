module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford.Core
public import SchurClifford.Pillar1HGP
public import SchurClifford.Pillar2Defect
public import SchurClifford.Pillar3PrimePower
public import SchurClifford.Pillar4TwoLocal
public import SchurClifford.Pillar5Galois

/-!
# Non-Vacuity Witnesses (Playbook v1.3 Gold Standard Checklist Item #8)

Every universal theorem in Pillars I–V (`T1a`/`T1b`, `T2a`/`T2b`, `T3a`, `T3d`,
`T4a`/`T4b`, `T4c`, and `T5c`) has its exact hypothesis bundle explicitly inhabited
by a concrete, machine-checked witness below, proving no universal theorem is vacuously true.
-/

namespace SchurClifford.NonVacuity

open SchurClifford
open SchurClifford.Pillar1
open SchurClifford.Pillar2
open SchurClifford.Pillar3
open SchurClifford.Pillar4
open SchurClifford.Pillar5

/-- Non-vacuity witness 1 (**T1a / T1b**): `H_rep3` over `𝔽₅` inhabits all three hypotheses
(`hSuppH1`, `hSuppK2`, and `hFullRowH2`). -/
public theorem nv_pillar1_hgp_hypotheses_inhabited :
    (∀ i1 : Fin 3, ∃ d1 : Fin 2, H_rep3 d1 i1 ≠ (0 : Fin 5)) ∧
    (∀ j2 : Fin 3, ∃ k : Fin 3 → Fin 5, inKer H_rep3 k ∧ k j2 ≠ (0 : Fin 5)) ∧
    (∀ t : Fin 2, ∃ y : Fin 3 → Fin 5,
      ∀ t' : Fin 2, finSum (fun c2 : Fin 3 => rMul (y c2) (H_rep3 t' c2)) =
        if t' = t then (1 : Fin 5) else (0 : Fin 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i1
    rcases i1 with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv' with rfl | rfl | rfl
    · exact ⟨0, by decide +revert⟩
    · exact ⟨0, by decide +revert⟩
    · exact ⟨1, by decide +revert⟩
  · intro j2
    refine ⟨fun _ => 1, ?_, by decide +revert⟩
    intro r
    rcases r with ⟨rv, hrv⟩
    have hrv' : rv = 0 ∨ rv = 1 := by omega
    rcases hrv' with rfl | rfl <;> decide +revert
  · intro t
    rcases t with ⟨tv, htv⟩
    have htv' : tv = 0 ∨ tv = 1 := by omega
    rcases htv' with rfl | rfl
    · refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
      intro t'
      rcases t' with ⟨tv', htv'⟩
      have h' : tv' = 0 ∨ tv' = 1 := by omega
      rcases h' with rfl | rfl <;> decide +revert
    · refine ⟨fun i => if i.val = 2 then 4 else 0, ?_⟩
      intro t'
      rcases t' with ⟨tv', htv'⟩
      have h' : tv' = 0 ∨ tv' = 1 := by omega
      rcases h' with rfl | rfl <;> decide +revert

/-- Non-vacuity witness 2 (**T2a / T2b**): `RS [[10,1,3]]₁₁` inhabits `hCSS`, `InSchurDefect CX D 3 α`,
`D.mem r`, and `6 * localPowerPhase α 3 r ≠ 0`. -/
public theorem nv_pillar2_defect_hypotheses_inhabited :
    (∀ {x}, rs10_CX.mem x → rs10_D.mem x) ∧
    InSchurDefect rs10_CX rs10_D 3 rs10_alpha ∧
    rs10_D.mem (fun i => rMul (rs10_pt i) (rs10_pt i)) ∧
    rNatMul (R := Fin 11) 6 (localPowerPhase rs10_alpha 3 (fun i => rMul (rs10_pt i) (rs10_pt i))) ≠ (0 : Fin 11) := by
  refine ⟨?_, rs10_alpha_in_defect, ?_, ?_⟩
  · intro x ⟨a, b, hx⟩
    exact ⟨a, b, 0, by intro i; rw [hx i]; change rAdd a (rMul b (rs10_pt i)) = rAdd (rAdd a (rMul b (rs10_pt i))) (rMul rZero _); rw [rZero_mul, rAdd_zero]⟩
  · exact ⟨0, 0, 1, by
      intro i
      change rMul (rs10_pt i) (rs10_pt i) = rAdd (rAdd rZero (rMul rZero (rs10_pt i))) (rMul rOne (rMul (rs10_pt i) (rs10_pt i)))
      rw [rZero_mul, rAdd_zero, rOne_mul, rZero_add]⟩
  · rw [t2c_defect_trivial_vs_nontrivial_separation.2.2.1]; decide

/-- Non-vacuity witness 3 (**T3a**): `f8_cyc7` inhabits `hSuppCX` and `hFrobSat` over `𝔽₈`. -/
public theorem nv_pillar3_gf8_hypotheses_inhabited :
    (∀ j : Fin 7, ∃ c : Fin 7 → GF8, f8_cyc7_CX.mem c ∧ c j ≠ rZero) ∧
    (∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w) := by
  refine ⟨?_, t3c_gf8_reverse_separation_cyc7.2.1⟩
  intro j
  refine ⟨fun _ => rOne, ?_, by decide +revert⟩
  exact ⟨rOne, rfl⟩

/-- Non-vacuity witness 4 (**T3d**): `f9_cyc8_D` over `𝔽₉` directly inhabits `hSuppCX` (using `CX = f9_cyc8_D`,
containing the all-ones generator `k = 0`) and the Frobenius disjunct `D * D^(3) = 𝔽₉⁸`. -/
public theorem nv_pillar3_gf9_hypotheses_inhabited :
    (∀ j : Fin 8, ∃ c : Fin 8 → GF9, f9_cyc8_D.mem c ∧ c j ≠ rZero) ∧
    ((∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem f9_cyc8_D.mem w) ∨
     (∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem (frob3Img f9_cyc8_D.mem) w)) := by
  refine ⟨?_, Or.inr t3d_gf9_disjunction_ceiling_and_separation.2.2.2⟩
  intro j
  refine ⟨f9_cyc8_gen 0, ?_, ?_⟩
  · refine ⟨fun k => if k = (0 : Fin 3) then rOne else rZero, ?_⟩
    funext i
    rw [finSum_single (0 : Fin 3)]
    · simp [rOne_mul]
    · intro k hk; simp [hk, rZero_mul]
  · change f9_cyc8_gen 0 j ≠ rZero
    rcases j with ⟨jv, hjv⟩
    have hjv' : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 := by omega
    rcases hjv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert

/-- Non-vacuity witness 5 (**T4a / T4b**): `Q₃* = [[64,56,2]]₅` directly inhabits EVERY universal
hypothesis of `t4a` and `t4b`: `StrictCSSPreserving q3_CX q3_D unifQuad`, orthogonality
`∀ c ∈ q3_CX, ⟨χ₀, c⟩ = 0`, `charVec 0 ∈ q3_D`, and non-vanishing `24 * Q_unif(charVec 0)² ≠ 0`. -/
public theorem nv_pillar4_2local_hypotheses_inhabited :
    StrictCSSPreserving q3_CX q3_D (unifQuad (R := Fin 5)) ∧
    (∀ c, q3_CX.mem c → dot (charVec (gNeg (0 : Fin 64))) c = rZero) ∧
    q3_D.mem (charVec (0 : Fin 64)) ∧
    rNatMul (R := Fin 5) 24 (twoLocalQuartic (charVec (0 : Fin 64))) ≠ rZero := by
  refine ⟨q3_unifQuad_preserving, ?_, ?_, ?_⟩
  · intro c ⟨coeff, hc⟩
    rw [hc]
    have hEq : dot (charVec (gNeg (0 : Fin 64)))
        (fun g => finSum (fun t : Fin 4 => rMul (coeff t) (charVec (q3_A t) g))) =
        finSum (fun t : Fin 4 => rMul (coeff t) (dot (charVec (gNeg (0 : Fin 64))) (charVec (q3_A t)))) := by
      unfold dot
      have h1 : (fun g => rMul (charVec (gNeg (0 : Fin 64)) g)
          (finSum (fun t : Fin 4 => rMul (coeff t) (charVec (q3_A t) g)))) =
          (fun g => finSum (fun t : Fin 4 => rMul (coeff t) (rMul (charVec (gNeg (0 : Fin 64)) g) (charVec (q3_A t) g)))) := by
        funext g
        rw [← finSum_mul_left]
        apply finSum_congr; intro t
        rw [← rMul_assoc, rMul_comm (charVec (gNeg (0 : Fin 64)) g) (coeff t), rMul_assoc]
      rw [h1, finSum_comm]
      apply finSum_congr; intro t
      rw [finSum_mul_left]
    rw [hEq]
    apply finSum_eq_zero; intro t
    have hne : gAdd (gNeg (0 : Fin 64)) (q3_A t) ≠ (0 : Fin 64) := by
      rcases t with ⟨tv, htv⟩
      have htv' : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 := by omega
      rcases htv' with rfl | rfl | rfl | rfl <;> decide +revert
    have horth := q3_char_orth_full (gNeg (0 : Fin 64)) (q3_A t)
    simp only [hne, ↓reduceIte] at horth
    rw [horth, rMul_zero]
  · intro t
    have hne : gAdd (q3_A t) (0 : Fin 64) ≠ (0 : Fin 64) := by
      rcases t with ⟨tv, htv⟩
      have htv' : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 := by omega
      rcases htv' with rfl | rfl | rfl | rfl <;> decide +revert
    have horth := q3_char_orth_full (q3_A t) (0 : Fin 64)
    simp only [hne, ↓reduceIte] at horth
    exact horth
  · have hdot : dot (charVec (0 : Fin 64)) (charVec (0 : Fin 64)) = (4 : Fin 5) := by
      have horth := q3_char_orth_full (0 : Fin 64) (0 : Fin 64)
      have hz : gAdd (0 : Fin 64) (0 : Fin 64) = (0 : Fin 64) := by decide
      simp only [hz, ↓reduceIte] at horth
      exact horth
    unfold twoLocalQuartic
    rw [hdot]
    decide

/-- Non-vacuity witness 6 (**T4c**, coordinatewise trilinear no-go): `[[12,4,2]]₈` over `CField GF8` directly inhabits
full `C_X`-support and classical Schur saturation `D * D = 𝔽₈¹²`. -/
public theorem nv_pillar4_3copy_nogo_hypotheses_inhabited :
    (∀ j : Fin 12, ∃ c : Fin 12 → GF8, f8_12_CX.mem c ∧ c j ≠ rZero) ∧
    (∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem f8_12_D.mem w) := by
  refine ⟨?_, t3b_gf8_classical_saturated_nonclifford_refutation.1⟩
  intro j
  exact ⟨fun _ => rOne, ⟨rOne, rfl⟩, by decide +revert⟩

/-- Non-vacuity witness 7 (**T5c**, binary hyperplane lemma): explicit distinct 3-bit strings
`(true, false, false)` vs `(false, false, false)` inhabit `u1 i0 ≠ u2 i0`. -/
public theorem nv_pillar5_rank2_hypotheses_inhabited :
    ∃ (u1 u2 : Fin 3 → Bool) (i0 : Fin 3), u1 i0 ≠ u2 i0 :=
  ⟨fun i => decide (i = 0), fun _ => false, 0, by decide⟩

end SchurClifford.NonVacuity

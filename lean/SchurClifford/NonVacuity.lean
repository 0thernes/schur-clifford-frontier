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

Every universal theorem in Pillars I–V has its hypothesis bundle explicitly inhabited
by a concrete, machine-checked witness below, proving no universal theorem is vacuously true.
-/

namespace SchurClifford.NonVacuity

open SchurClifford
open SchurClifford.Pillar1
open SchurClifford.Pillar2
open SchurClifford.Pillar3
open SchurClifford.Pillar4
open SchurClifford.Pillar5

/-- Non-vacuity witness for **T1a / T1b**: `H_rep3` over `𝔽₅` inhabits all three hypotheses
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

/-- Non-vacuity witness for **T2a / T2b**: `RS [[10,1,3]]₁₁` inhabits `hCSS`, `InSchurDefect CX D 3 α`,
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

/-- Non-vacuity witness for **T3a**: `f8_cyc7` inhabits `hSuppCX` and `hFrobSat` over `𝔽₈`. -/
public theorem nv_pillar3_gf8_hypotheses_inhabited :
    (∀ j : Fin 7, ∃ c : Fin 7 → GF8, f8_cyc7_CX.mem c ∧ c j ≠ rZero) ∧
    (∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w) := by
  refine ⟨?_, t3c_gf8_reverse_separation_cyc7.2.1⟩
  intro j
  refine ⟨fun _ => rOne, ?_, by decide +revert⟩
  exact ⟨rOne, rfl⟩

/-- Non-vacuity witness for **T4a / T4b**: `Q₃* = [[64,56,3]]₅` inhabits `StrictCSSPreserving q3_CX q3_D unifQuad`
and logical mode `γ = 0` satisfies `isLogicalMode 0 = true` and orthogonality to `q3_CX`. -/
public theorem nv_pillar4_2local_hypotheses_inhabited :
    isLogicalMode (0 : Fin 64) = true ∧
    StrictCSSPreserving q3_CX q3_D (twoLocalEscape (charVec (gNeg (0 : Fin 64)))) ∧
    StrictCSSPreserving q3_CX q3_D (twoLocalQuartic (R := Fin 5)) := by
  have h0 : isLogicalMode (0 : Fin 64) = true := by decide
  exact ⟨h0, (t4a_q3_star_all_56_modes_escape.2.1 0 h0).1, t4a_q3_star_all_56_modes_escape.2.2.1⟩

/-- Non-vacuity witness for **T5c**: explicit distinct 3-bit strings `(true, false, false)` vs `(false, false, false)`
inhabit `u1 i0 ≠ u2 i0` for `t5c_rank2_stabilizer_hyperplane`. -/
public theorem nv_pillar5_rank2_hypotheses_inhabited :
    ∃ (u1 u2 : Fin 3 → Bool) (i0 : Fin 3), u1 i0 ≠ u2 i0 :=
  ⟨fun i => decide (i = 0), fun _ => false, 0, by decide⟩

end SchurClifford.NonVacuity

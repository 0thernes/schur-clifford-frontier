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
# Adversarial Definition & Sharpness Tests (Playbook v1.3 Gold Standard Checklist Item #12)

Machine-checked negative / adversarial tests verifying that:
1. Dropping any hypothesis of T1b breaks Schur saturation (`adv_hgp_false_variant_refuted`).
2. Dropping the non-triviality hypothesis of T2b (`6 * F_α(r) ≠ 0`) breaks non-Cliffordness (`adv_defect_false_variant_refuted`).
3. Replacing Frobenius saturation by classical Schur saturation in T3a is FALSE over `𝔽₈` (`adv_gf8_naive_classical_ceiling_refuted`).
4. No non-uniform strictly preserving weighted-square phase exists on `Q₃* = [[64,56,2]]₅` (`adv_q3_1local_addressability_refuted`).
5. Dropping orthogonality `χ ∈ C_X^⊥` in T4a breaks strict CSS preservation on `Q₃* = [[64,56,2]]₅` (`adv_2local_nonorth_chi_refuted`).
6. Claiming `E₆` preserves a Lagrangian subspace of `𝔽₂⁶` is FALSE (`adv_e6_lagrangian_invariance_refuted`).
-/

namespace SchurClifford.AdversarialTests

open SchurClifford
open SchurClifford.Pillar1
open SchurClifford.Pillar2
open SchurClifford.Pillar3
open SchurClifford.Pillar4
open SchurClifford.Pillar5

/-- Adversarial Refutation 1: Dropping `hSuppH1`, `hFullRowH2`, or `hSuppK2` from T1b refutes saturation. -/
public theorem adv_hgp_false_variant_refuted :
    ¬ (∀ w : Fin (3 * 3 + 2 * 2) → Fin 5,
        InSchurProd (hgpInDual H_zcol H_rep3) (hgpInDual H_zcol H_rep3) w) ∧
    ¬ (∀ w : Fin (3 * 3 + 2 * 2) → Fin 5,
        InSchurProd (hgpInDual H_rep3 H_dup) (hgpInDual H_rep3 H_dup) w) ∧
    ¬ (∀ w : Fin (2 * 2 + 2 * 2) → Fin 5,
        InSchurProd (hgpInDual H_id2 H_id2) (hgpInDual H_id2 H_id2) w) :=
  t1d_hgp_sharpness_obstructions

/-- Adversarial Refutation 2: Positive Schur defect `κ₃ > 0` alone does NOT imply non-Cliffordness (`[[4,1,2]]₅`). -/
public theorem adv_defect_false_variant_refuted :
    ∃ α : Fin 4 → Fin 5,
      InSchurDefect block4_CX block4_D 3 α ∧
      α ≠ vZero ∧
      ∀ r : Fin 4 → Fin 5, block4_D.mem r → localPowerPhase α 3 r = (0 : Fin 5) := by
  refine ⟨fun i => match i with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 0,
    t2c_defect_trivial_vs_nontrivial_separation.1.1, ?_,
    t2c_defect_trivial_vs_nontrivial_separation.1.2.2 _ t2c_defect_trivial_vs_nontrivial_separation.1.1⟩
  intro hEq
  have h0 : (1 : Fin 5) = (0 : Fin 5) := congrFun hEq (0 : Fin 4)
  exact absurd h0 (by decide)

/-- Adversarial Refutation 3: Classical Schur saturation (`D * D = 𝔽₈ⁿ`) does NOT enforce the Clifford ceiling over `𝔽₈`. -/
public theorem adv_gf8_naive_classical_ceiling_refuted :
    ¬ (∀ {n : Nat} {CX D : Subspace GF8 n} (α : Fin n → GF8),
        (∀ w : Fin n → GF8, InSchurProd D.mem D.mem w) →
        StrictCSSPreserving CX D (localPowerPhase α 7) →
        IsDegLe2 (R := GF8)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → GF8 // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => localPowerPhase α 7 a.val)) := by
  intro hFalse
  have hDeg := hFalse (CX := f8_12_CX) (D := f8_12_D) (fun _ => rOne)
    t3b_gf8_classical_saturated_nonclifford_refutation.1
    t3b_gf8_classical_saturated_nonclifford_refutation.2.2.1
  exact t3b_gf8_classical_saturated_nonclifford_refutation.2.2.2 hDeg

/-- Adversarial Refutation 4: No non-uniform strictly preserving weighted-square phase exists on `Q₃* = [[64,56,2]]₅`. -/
public theorem adv_q3_1local_addressability_refuted :
    ¬ (∃ α : Fin 64 → Fin 5,
        StrictCSSPreserving q3_CX q3_D (localPowerPhase α 2) ∧
        α (1 : Fin 64) ≠ α (0 : Fin 64)) := by
  rintro ⟨α, hPres, hNe⟩
  exact hNe (t4c_1local_addressability_and_3copy_ccz_nogo.2 α hPres (1 : Fin 64))

/-- Adversarial Refutation 5: Dropping orthogonality `χ ∈ C_X^⊥` from T4a breaks strict CSS preservation
of `twoLocalEscape χ` on `Q₃* = [[64,56,2]]₅` (explicit witness `χ = χ_{-a₀}`, `r = χ₀`, `c = χ_{a₀}`). -/
public theorem adv_2local_nonorth_chi_refuted :
    ¬ StrictCSSPreserving q3_CX q3_D (twoLocalEscape (charVec (gNeg (q3_A 0)))) := by
  intro hPres
  let r : Fin 64 → Fin 5 := charVec (0 : Fin 64)
  let c : Fin 64 → Fin 5 := charVec (q3_A 0)
  let χ : Fin 64 → Fin 5 := charVec (gNeg (q3_A 0))
  have hr : q3_D.mem r := by
    intro t
    have hne : gAdd (q3_A t) (0 : Fin 64) ≠ (0 : Fin 64) := by
      rcases t with ⟨tv, htv⟩
      have htv' : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 := by omega
      rcases htv' with rfl | rfl | rfl | rfl <;> decide +revert
    have horth := q3_char_orth_full (q3_A t) (0 : Fin 64)
    simp only [hne, ↓reduceIte] at horth
    exact horth
  have hc : q3_CX.mem c := by
    refine ⟨fun t => if t = (0 : Fin 4) then rOne else rZero, ?_⟩
    funext g
    rw [finSum_single (0 : Fin 4)]
    · simp [c, rOne_mul]
    · intro t ht; simp [ht, rZero_mul]
  have hEq := hPres r c hr hc
  have hQ := q3_unifQuad_preserving r c hr hc
  unfold twoLocalEscape at hEq
  unfold unifQuad at hQ
  rw [hQ, dot_add_right] at hEq
  have hrr : dot r r = (4 : Fin 5) := by
    have horth := q3_char_orth_full (0 : Fin 64) (0 : Fin 64)
    have hz : gAdd (0 : Fin 64) (0 : Fin 64) = (0 : Fin 64) := by decide
    simp only [hz, ↓reduceIte] at horth
    exact horth
  have hχr : dot χ r = rZero := by
    have horth := q3_char_orth_full (gNeg (q3_A 0)) (0 : Fin 64)
    have hne : gAdd (gNeg (q3_A 0)) (0 : Fin 64) ≠ (0 : Fin 64) := by decide
    simp only [hne, ↓reduceIte] at horth
    exact horth
  have hχc : dot χ c = (4 : Fin 5) := by
    have horth := q3_char_orth_full (gNeg (q3_A 0)) (q3_A 0)
    have hz : gAdd (gNeg (q3_A 0)) (q3_A 0) = (0 : Fin 64) := by decide
    simp only [hz, ↓reduceIte] at horth
    exact horth
  rw [hrr, hχr, hχc] at hEq
  exact absurd hEq (by decide)

/-- Adversarial Refutation 6: No proper nonzero subspace (in particular, no 3-dim Lagrangian) is `E₆`-invariant. -/
public theorem adv_e6_lagrangian_invariance_refuted :
    ¬ (∃ L : Nat → Prop,
        L 0 ∧
        (∀ x y, L x → L y → L (x ^^^ y)) ∧
        (∀ x, L x → L (matVec6 e6A x)) ∧
        (∀ x, L x → L (matVec6 e6B x)) ∧
        (∃ v : Fin 64, v.val ≠ 0 ∧ L v.val) ∧
        (∃ w : Fin 64, ¬ L w.val)) := by
  rintro ⟨L, h0, hXor, hA, hB, hPos, ⟨w, hNotW⟩⟩
  exact hNotW (t5d_e6_sp6_f2_irreducibility.2.2.2.2 L h0 hXor hA hB hPos w)

end SchurClifford.AdversarialTests

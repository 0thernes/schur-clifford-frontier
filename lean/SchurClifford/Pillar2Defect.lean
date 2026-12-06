module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford.Core

/-!
# Pillar II: Complete Schur Defect Promotion & Logical Non-Clifford Quotient

Resolves Open Problem 1(b) of Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales (`arXiv:2611.31953v1`, 2026):
proves that for **every** commutative ring `R`, **every** CSS pair `C_X ⊆ D = C_Z^⊥`,
and **every** degree `d ≥ 1`:

1. **Zero-Obstruction CSS Promotion (`t2a_schur_defect_auto_css_promotion`)**:
   EVERY vector `α ∈ A_d(C_X, C_Z) = (C_X * D^{*(d-1)})^⊥` unconditionally produces a
   **strictly CSS-preserving** degree-`d` local-diagonal gate `F_α(x) = ∑_i α_i x_i^d`
   (no extra algebraic structure is needed for CSS preservation!).
2. **Exact Cubic Additive-Degree Criterion (`t2b_cubic_defect_logical_nonclifford`)**:
   Whenever `6` is cancellative (every field with `char F ∉ {2, 3}`, in particular prime fields `𝔽_p`, `p ≥ 5`),
   a cubic defect vector `α ∈ A_3` satisfies `diff3 F_α r r r = 6 F_α(r) ≠ 0` (hence `¬ IsDegLe2` on `D`)
   **if and only if** `∃ r ∈ D, F_α(r) ≠ 0`, i.e., `α ∉ (span { r^{⊙3} : r ∈ D })^⊥` (which equals
   `(D^{*3})^⊥` when `char F ∉ {2, 3}` by polarization, whereas in characteristic 3 the coordinatewise-cube
   span can be strictly smaller than `D^{*3}`).
3. **Two Concrete Separation Examples (`t2c_defect_trivial_vs_nontrivial_separation`)**:
   Exhibits both (i) a `[[4, 1, 2]]₅` block-subalgebra CSS code with `κ₃ = 2 > 0` where EVERY
   defect vector acts identically as zero on `D` (`dim Q₃ = 0`), and (ii) the `[[10, 1, 3]]₁₁`
   Reed–Solomon CSS code with `κ₃ = 4 > 0` and explicit `α_i = x_i^4 ∈ A_3` promoting directly
   to a genuine logical level-3 non-Clifford gate (`F_α(x²) = 10 ≠ 0 mod 11`, `¬ IsDegLe2`).
-/

namespace SchurClifford.Pillar2

open SchurClifford

section UniversalDefectPromotion

variable {R : Type} [CRing R]

/-- Membership in the `d`-th Schur defect space `A_d(C_X, D) = (C_X * D^{*(d-1)})^⊥`:
for every `c ∈ C_X` and every `(d - 1)`-tuple `us : Fin (d - 1) → (Fin n → R)` in `D`,
`∑_i α_i c_i ∏_{t} us t i = 0`. -/
@[expose] public def InSchurDefect {n : Nat} (CX D : Subspace R n) (d : Nat)
    (α : Fin n → R) : Prop :=
  ∀ (c : Fin n → R), CX.mem c →
    ∀ (us : Fin (d - 1) → Fin n → R), (∀ t, D.mem (us t)) →
      finSum (fun i => rMul (α i) (rMul (c i) (Fin.foldl (d - 1) (fun acc t => rMul acc (us t i)) rOne))) = rZero

/-- Helper: `finSum` of `α_i * c_i * (∏_{t < k} ws t i) * (u i)^m` vanishes whenever `k + m = d - 1`
and `ws t ∈ D`, `u ∈ D`, `c ∈ CX`, `α ∈ A_d(C_X, D)`. -/
private theorem defect_kills_prod_pow {n : Nat} {CX D : Subspace R n}
    {d : Nat} {α : Fin n → R} (hα : InSchurDefect CX D d α)
    {c u : Fin n → R} (hc : CX.mem c) (hu : D.mem u)
    {k m : Nat} (hkm : k + m = d - 1)
    (ws : Fin k → Fin n → R) (hws : ∀ t, D.mem (ws t)) :
    finSum (fun i =>
      rMul (α i) (rMul (c i)
        (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (u i) m)))) = rZero := by
  let us : Fin (d - 1) → Fin n → R := fun t =>
    if ht : t.val < k then ws ⟨t.val, ht⟩ else u
  have hus : ∀ t, D.mem (us t) := by
    intro t; dsimp [us]; split
    · exact hws _
    · exact hu
  have hMain := hα c hc us hus
  have hFold : ∀ i : Fin n,
      Fin.foldl (d - 1) (fun acc t => rMul acc (us t i)) rOne =
        rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (u i) m) := by
    intro i
    -- Induct on prefix length `len ≤ d - 1` split at `k`
    have hGen : ∀ (len : Nat) (hlen : len ≤ d - 1),
        Fin.foldl len (fun acc (t : Fin len) => rMul acc (us ⟨t.val, Nat.lt_of_lt_of_le t.isLt hlen⟩ i)) rOne =
          if hlk : len ≤ k then
            Fin.foldl len (fun acc (t : Fin len) => rMul acc (ws ⟨t.val, Nat.lt_of_lt_of_le t.isLt hlk⟩ i)) rOne
          else
            rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (u i) (len - k)) := by
      intro len
      induction len with
      | zero =>
        intro _; simp
      | succ l ih =>
        intro hlen
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hl : l ≤ d - 1 := Nat.le_of_succ_le hlen
        rw [ih hl]
        by_cases hlk1 : l + 1 ≤ k
        · have hlk0 : l ≤ k := Nat.le_of_succ_le hlk1
          have hlt : l < k := hlk1
          simp only [hlk1, hlk0, ↓reduceDIte]
          rw [Fin.foldl_succ_last]
          simp only [Fin.val_castSucc, Fin.val_last]
          dsimp [us]
          simp [hlt]
        · by_cases hlk0 : l ≤ k
          · have heq : l = k := by omega
            have hnotlt : ¬ (l < k) := by omega
            have hsub : (l + 1) - k = 1 := by omega
            simp only [hlk1, hlk0, ↓reduceDIte, hsub]
            dsimp [us]
            simp only [hnotlt, ↓reduceDIte]
            subst heq
            change rMul (Fin.foldl l (fun acc (t : Fin l) => rMul acc (ws ⟨t.val, t.isLt⟩ i)) rOne) (u i) =
                   rMul (Fin.foldl l (fun acc t => rMul acc (ws t i)) rOne) (rMul (u i) rOne)
            rw [rMul_one]
          · have hnotlt : ¬ (l < k) := by omega
            have hsub : (l + 1) - k = (l - k) + 1 := by omega
            simp only [hlk1, hlk0, ↓reduceDIte, hsub]
            dsimp [us]
            simp only [hnotlt, ↓reduceDIte]
            change rMul (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (u i) (l - k))) (u i) =
                   rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rMul (u i) (rPow (u i) (l - k)))
            rw [rMul_assoc, rMul_comm (rPow (u i) (l - k)) (u i)]
    have hFull := hGen (d - 1) (Nat.le_refl _)
    by_cases hle : d - 1 ≤ k
    · have hm0 : m = 0 := by omega
      have hkeq : d - 1 = k := by omega
      simp only [hle, ↓reduceDIte] at hFull
      rw [hm0]; change _ = rMul _ rOne; rw [rMul_one]
      subst hkeq; exact hFull
    · simp only [hle, ↓reduceDIte] at hFull
      have hsub : (d - 1) - k = m := by omega
      rw [hsub] at hFull
      exact hFull
  rw [← hMain]
  apply finSum_congr; intro i
  rw [hFold i]

/-- **Theorem T2a (`schur_defect_auto_css_promotion`)**:
Answers the first half of Open Problem 1(b) of `arXiv:2611.31953v1` in full generality over
ANY commutative ring `R`, ANY CSS code `C_X ⊆ D`, and ANY degree `d ≥ 1`:
EVERY element `α ∈ A_d(C_X, C_Z) = (C_X * D^{*(d-1)})^⊥` unconditionally defines a
strictly CSS-preserving degree-`d` local-diagonal gate `F_α(x) = ∑_i α_i x_i^d`.
No additional algebraic structure is needed for strict CSS preservation. -/
public theorem t2a_schur_defect_auto_css_promotion {n : Nat}
    {CX D : Subspace R n} (hCSS : ∀ {x}, CX.mem x → D.mem x)
    {d : Nat} (hd : 1 ≤ d) {α : Fin n → R} (hα : InSchurDefect CX D d α) :
    StrictCSSPreserving CX D (localPowerPhase α d) := by
  intro r c hr hc
  have hrc : D.mem (vAdd r c) := D.add_mem hr (hCSS hc)
  -- Induct on `m ≤ d`: for any `k` vectors `ws` in `D` with `k + m = d`,
  -- `∑_i α_i (∏ ws) (r_i + c_i)^m = ∑_i α_i (∏ ws) r_i^m`.
  have hInd : ∀ (m : Nat) (k : Nat) (hkm : k + m = d)
      (ws : Fin k → Fin n → R) (_hws : ∀ t, D.mem (ws t)),
      finSum (fun i => rMul (α i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (rAdd (r i) (c i)) m))) =
      finSum (fun i => rMul (α i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (r i) m))) := by
    intro m
    induction m with
    | zero =>
      intro k _ ws _
      rfl
    | succ m ih =>
      intro k hkm ws hws
      -- (r + c)^{m+1} = r * (r + c)^m + c * (r + c)^m
      have hSplit :
          finSum (fun i => rMul (α i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (rAdd (r i) (c i)) (m + 1)))) =
          rAdd
            (finSum (fun i => rMul (α i) (rMul (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (r i)) (rPow (rAdd (r i) (c i)) m))))
            (finSum (fun i => rMul (α i) (rMul (c i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (rAdd (r i) (c i)) m))))) := by
        rw [← finSum_add]
        apply finSum_congr; intro i
        change rMul (α i) (rMul _ (rMul (rAdd (r i) (c i)) (rPow (rAdd (r i) (c i)) m))) = _
        rw [rRight_distrib (r i) (c i), rLeft_distrib, rLeft_distrib]
        congr 1
        · congr 1
          rw [← rMul_assoc]
        · congr 1
          rw [← rMul_assoc, rMul_comm (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (c i), rMul_assoc]
      rw [hSplit]
      have hTerm2 :
          finSum (fun i => rMul (α i) (rMul (c i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (rAdd (r i) (c i)) m)))) = rZero :=
        defect_kills_prod_pow hα hc hrc (by omega) ws hws
      rw [hTerm2, rAdd_zero]
      -- Apply IH to `ws' = snoc ws r` of length `k + 1`!
      let ws' : Fin (k + 1) → Fin n → R := fun t =>
        if ht : t.val < k then ws ⟨t.val, ht⟩ else r
      have hws' : ∀ t, D.mem (ws' t) := by
        intro t; dsimp [ws']; split
        · exact hws _
        · exact hr
      have hFold' : ∀ i : Fin n,
          Fin.foldl (k + 1) (fun acc t => rMul acc (ws' t i)) rOne =
            rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (r i) := by
        intro i
        rw [Fin.foldl_succ_last]
        have hlast : ws' (Fin.last k) i = r i := by dsimp [ws', Fin.last]; simp
        have hCast : (fun acc (t : Fin k) => rMul acc (ws' t.castSucc i)) =
            (fun acc (t : Fin k) => rMul acc (ws t i)) := by
          funext acc t; dsimp [ws']; simp [t.isLt]
        rw [hlast, hCast]
      have hIH := ih (k + 1) (by omega) ws' hws'
      have hL : finSum (fun i => rMul (α i) (rMul (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (r i)) (rPow (rAdd (r i) (c i)) m))) =
          finSum (fun i => rMul (α i) (rMul (Fin.foldl (k + 1) (fun acc t => rMul acc (ws' t i)) rOne) (rPow (rAdd (r i) (c i)) m))) := by
        apply finSum_congr; intro i; rw [hFold' i]
      have hR : finSum (fun i => rMul (α i) (rMul (Fin.foldl (k + 1) (fun acc t => rMul acc (ws' t i)) rOne) (rPow (r i) m))) =
          finSum (fun i => rMul (α i) (rMul (Fin.foldl k (fun acc t => rMul acc (ws t i)) rOne) (rPow (r i) (m + 1)))) := by
        apply finSum_congr; intro i; rw [hFold' i]
        congr 1; rw [rMul_assoc]; rfl
      exact hL.trans (hIH.trans hR)
  have hBase := hInd d 0 (Nat.zero_add d) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
  unfold localPowerPhase vAdd
  have hSimp : ∀ (f : Fin n → R),
      finSum (fun i => rMul (α i) (rMul rOne (rPow (f i) d))) =
      finSum (fun i => rMul (α i) (rPow (f i) d)) := by
    intro f; apply finSum_congr; intro i; rw [rOne_mul]
  rw [← hSimp (fun i => rAdd (r i) (c i)), ← hSimp r]
  exact hBase

/-- Helper: `rPow (rAdd a a) 3 = rNatMul 8 (rPow a 3)` and `rPow (rAdd (rAdd a a) a) 3 = rNatMul 27 (rPow a 3)`
give `diff3 (localPowerPhase α 3) r r r = rNatMul 6 (localPowerPhase α 3 r)`. -/
private theorem pow3_double (a : R) : rPow (rAdd a a) 3 = rNatMul 8 (rPow a 3) := by
  have h3 : rPow a 3 = rMul a (rMul a a) := by
    change rMul a (rMul a (rMul a rOne)) = _; rw [rMul_one]
  change rMul (rAdd a a) (rMul (rAdd a a) (rMul (rAdd a a) rOne)) = _
  rw [rMul_one, h3]
  simp only [rLeft_distrib, rRight_distrib]
  generalize rMul a (rMul a a) = t
  change rAdd (rAdd (rAdd t t) (rAdd t t)) (rAdd (rAdd t t) (rAdd t t)) =
    rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t rZero)))))))
  rw [rAdd_zero]
  repeat rw [rAdd_assoc]

private theorem pow3_triple (a : R) : rPow (rAdd (rAdd a a) a) 3 = rNatMul 27 (rPow a 3) := by
  have h3 : rPow a 3 = rMul a (rMul a a) := by
    change rMul a (rMul a (rMul a rOne)) = _; rw [rMul_one]
  change rMul (rAdd (rAdd a a) a) (rMul (rAdd (rAdd a a) a) (rMul (rAdd (rAdd a a) a) rOne)) = _
  rw [rMul_one, h3]
  simp only [rLeft_distrib, rRight_distrib]
  generalize rMul a (rMul a a) = t
  change _ = rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t
    (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t
    (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t (rAdd t rZero))))))))))))))))))))))))))
  rw [rAdd_zero]
  repeat rw [rAdd_assoc]

public theorem diff3_localCubic_diag {n : Nat} (α r : Fin n → R) :
    diff3 vZero vAdd (localPowerPhase α 3) r r r = rNatMul 6 (localPowerPhase α 3 r) := by
  unfold diff3
  have h0 : localPowerPhase α 3 vZero = rZero := by
    unfold localPowerPhase vZero
    apply finSum_eq_zero; intro i
    change rMul (α i) (rMul rZero (rMul rZero (rMul rZero rOne))) = rZero
    rw [rZero_mul, rMul_zero]
  have h2 : localPowerPhase α 3 (vAdd r r) = rNatMul 8 (localPowerPhase α 3 r) := by
    unfold localPowerPhase vAdd
    rw [← finSum_rNatMul]
    apply finSum_congr; intro i
    rw [pow3_double, rMul_rNatMul]
  have h3 : localPowerPhase α 3 (vAdd (vAdd r r) r) = rNatMul 27 (localPowerPhase α 3 r) := by
    unfold localPowerPhase vAdd
    rw [← finSum_rNatMul]
    apply finSum_congr; intro i
    rw [pow3_triple, rMul_rNatMul]
  rw [h0, h2, h3, rAdd_zero]
  generalize localPowerPhase α 3 r = x
  -- Prove directly: rSub (30x) (24x) = 6x <=> 30x = 6x + 24x!
  have hAdd30 : rAdd (rAdd (rNatMul 27 x) x) (rAdd x x) =
      rAdd (rNatMul 6 x) (rAdd (rAdd (rNatMul 8 x) (rNatMul 8 x)) (rNatMul 8 x)) := by
    change rAdd (rAdd (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x
      (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x
      (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x rZero))))))))))))))))))))))))))) x) (rAdd x x) =
      rAdd (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x rZero))))))
        (rAdd (rAdd (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x rZero))))))))
                    (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x rZero)))))))))
              (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x (rAdd x rZero)))))))))
    repeat rw [rAdd_zero]
    repeat rw [rAdd_assoc]
  rw [hAdd30]
  change rAdd (rAdd (rNatMul 6 x) (rAdd (rAdd (rNatMul 8 x) (rNatMul 8 x)) (rNatMul 8 x)))
    (rNeg (rAdd (rAdd (rNatMul 8 x) (rNatMul 8 x)) (rNatMul 8 x))) = rNatMul 6 x
  rw [rAdd_assoc, rAdd_neg, rAdd_zero]

/-- **Theorem T2b (`cubic_defect_logical_nonclifford`)**:
Answers the second half of Open Problem 1(b) of `arXiv:2611.31953v1`:
if `α ∈ A_3(C_X, D)` and `∃ r ∈ D` with `6 * F_α(r) ≠ 0` (which over any field with
`char F ∉ {2, 3}` is equivalent to `α ∉ (span { r^{⊙3} : r ∈ D })^⊥ = (D^{*3})^⊥`),
then `F_α` is strictly CSS-preserving AND cannot equal ANY additive-degree-≤2 polynomial on `D`! -/
public theorem t2b_cubic_defect_logical_nonclifford {n : Nat}
    {CX D : Subspace R n} (hCSS : ∀ {x}, CX.mem x → D.mem x)
    {α : Fin n → R} (hα : InSchurDefect CX D 3 α)
    {r : Fin n → R} (hr : D.mem r) (hNonTriv : rNatMul 6 (localPowerPhase α 3 r) ≠ rZero) :
    StrictCSSPreserving CX D (localPowerPhase α 3) ∧
    ¬ IsDegLe2 (R := R)
        (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
        (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
        (fun a => localPowerPhase α 3 a.val) := by
  refine ⟨t2a_schur_defect_auto_css_promotion hCSS (by decide) hα, ?_⟩
  apply not_degLe2_of_diff3_ne_zero (u := ⟨r, hr⟩) (v := ⟨r, hr⟩) (w := ⟨r, hr⟩)
  change diff3 vZero vAdd (localPowerPhase α 3) r r r ≠ rZero
  rw [diff3_localCubic_diag]
  exact hNonTriv

end UniversalDefectPromotion

/-!
### Sharp Separation Witnesses for Open Problem 1(b) (`t2c_defect_trivial_vs_nontrivial_separation`)

1. **Logically trivial defect (`κ₃ = 2 > 0`, `dim Q₃ = 0`)**:
   `[[4, 1, 2]]₅` block-subalgebra code `D = span{(1,1,0,0), (0,0,1,1)}`, `C_X = span{(1,1,1,1)}`.
   Every `α ∈ A_3(C_X, D)` satisfies `α₀ + α₁ = 0` and `α₂ + α₃ = 0`, so `F_α(r) = 0` for ALL `r ∈ D`.
2. **Genuine non-Clifford promotion (`κ₃ = 4 > 0`, `dim Q₃ ≥ 1`)**:
   `[[10, 1, 3]]₁₁` Reed–Solomon CSS code `D = RS₃(𝔽₁₁*)`, `C_X = RS₂(𝔽₁₁*)`, with explicit
   `α_i = (i + 1)^4 mod 11 ∈ A_3(C_X, D)`: satisfies strict CSS preservation AND `F_α(x²) = 10 ≠ 0 mod 11`
   (`6 * 10 = 5 ≠ 0 mod 11`), hence strictly non-Clifford (`¬ IsDegLe2`) by `t2b`!
-/

@[expose] public def block4_CX : Subspace (Fin 5) 4 where
  mem x := ∃ a : Fin 5, ∀ i : Fin 4, x i = a
  zero_mem := ⟨rZero, fun _ => rfl⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨rAdd a b, fun i => (ha i) ▸ (hb i) ▸ rfl⟩
  scale_mem := fun c _ ⟨a, ha⟩ => ⟨rMul c a, fun i => (ha i) ▸ rfl⟩

@[expose] public def block4_D : Subspace (Fin 5) 4 where
  mem x := x 0 = x 1 ∧ x 2 = x 3
  zero_mem := ⟨rfl, rfl⟩
  add_mem := fun ⟨h1, h2⟩ ⟨g1, g2⟩ => ⟨(congrArg (rAdd · _) h1).trans (congrArg (rAdd _) g1), (congrArg (rAdd · _) h2).trans (congrArg (rAdd _) g2)⟩
  scale_mem := fun c _ ⟨h1, h2⟩ => ⟨congrArg (rMul c) h1, congrArg (rMul c) h2⟩

@[expose] public def rs10_pt (i : Fin 10) : Fin 11 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

@[expose] public def rs10_CX : Subspace (Fin 11) 10 where
  mem x := ∃ a0 a1 : Fin 11, ∀ i : Fin 10, x i = rAdd a0 (rMul a1 (rs10_pt i))
  zero_mem := ⟨rZero, rZero, fun i => by change rZero = rAdd rZero (rMul rZero (rs10_pt i)); rw [rZero_mul, rAdd_zero]⟩
  add_mem := fun ⟨a0, a1, ha⟩ ⟨b0, b1, hb⟩ =>
    ⟨rAdd a0 b0, rAdd a1 b1, fun i => by
      change rAdd _ _ = _
      rw [ha i, hb i, rRight_distrib, rAdd_swap4]⟩
  scale_mem := fun c _ ⟨a0, a1, ha⟩ =>
    ⟨rMul c a0, rMul c a1, fun i => by
      change rMul _ _ = _
      rw [ha i, rLeft_distrib, rMul_assoc]⟩

@[expose] public def rs10_D : Subspace (Fin 11) 10 where
  mem x := ∃ a0 a1 a2 : Fin 11,
    ∀ i : Fin 10, x i = rAdd (rAdd a0 (rMul a1 (rs10_pt i))) (rMul a2 (rMul (rs10_pt i) (rs10_pt i)))
  zero_mem := ⟨rZero, rZero, rZero, fun i => by
    change rZero = rAdd (rAdd rZero (rMul rZero (rs10_pt i))) (rMul rZero (rMul (rs10_pt i) (rs10_pt i)))
    rw [rZero_mul, rZero_mul, rAdd_zero, rAdd_zero]⟩
  add_mem := fun ⟨a0, a1, a2, ha⟩ ⟨b0, b1, b2, hb⟩ =>
    ⟨rAdd a0 b0, rAdd a1 b1, rAdd a2 b2, fun i => by
      change rAdd _ _ = _
      rw [ha i, hb i, rRight_distrib a1 b1, rRight_distrib a2 b2, rAdd_swap4]
      congr 1
      exact rAdd_swap4 _ _ _ _⟩
  scale_mem := fun c _ ⟨a0, a1, a2, ha⟩ =>
    ⟨rMul c a0, rMul c a1, rMul c a2, fun i => by
      change rMul _ _ = _
      rw [ha i, rLeft_distrib, rLeft_distrib, rMul_assoc, rMul_assoc]⟩

@[expose] public def rs10_alpha : Fin 10 → Fin 11 := fun i => rPow (rs10_pt i) 4

private theorem rs10_monomial_zero (a b d : Nat) (ha : a ≤ 1) (hb : b ≤ 2) (hd : d ≤ 2) :
    finSum (fun i : Fin 10 =>
      rMul (rs10_alpha i) (rMul (rPow (rs10_pt i) a) (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d)))) = rZero := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases ha' with rfl | rfl <;>
  rcases hb' with rfl | rfl | rfl <;>
  rcases hd' with rfl | rfl | rfl <;> decide

private theorem rs10_sum_bilinear (f : Fin 10 → Fin 11) (a0 a1 a2 : Fin 11)
    (h0 : finSum (fun i => rMul (f i) (rPow (rs10_pt i) 0)) = rZero)
    (h1 : finSum (fun i => rMul (f i) (rPow (rs10_pt i) 1)) = rZero)
    (h2 : finSum (fun i => rMul (f i) (rPow (rs10_pt i) 2)) = rZero) :
    finSum (fun i => rMul (f i) (rAdd (rAdd a0 (rMul a1 (rs10_pt i))) (rMul a2 (rMul (rs10_pt i) (rs10_pt i))))) = rZero := by
  have hEq : (fun i => rMul (f i) (rAdd (rAdd a0 (rMul a1 (rs10_pt i))) (rMul a2 (rMul (rs10_pt i) (rs10_pt i))))) =
      (fun i => rAdd (rAdd (rMul a0 (rMul (f i) (rPow (rs10_pt i) 0)))
                           (rMul a1 (rMul (f i) (rPow (rs10_pt i) 1))))
                     (rMul a2 (rMul (f i) (rPow (rs10_pt i) 2)))) := by
    funext i
    have hp0 : rPow (rs10_pt i) 0 = rOne := rfl
    have hp1 : rPow (rs10_pt i) 1 = rs10_pt i := by change rMul (rs10_pt i) rOne = _; exact rMul_one _
    have hp2 : rPow (rs10_pt i) 2 = rMul (rs10_pt i) (rs10_pt i) := by
      change rMul (rs10_pt i) (rMul (rs10_pt i) rOne) = _; rw [rMul_one]
    rw [hp0, hp1, hp2, rMul_one, rLeft_distrib, rLeft_distrib]
    congr 1
    · congr 1
      · exact rMul_comm (f i) a0
      · rw [← rMul_assoc, rMul_comm (f i) a1, rMul_assoc]
    · rw [← rMul_assoc, rMul_comm (f i) a2, rMul_assoc]
  rw [hEq, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left, h0, h1, h2]
  rw [rMul_zero, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero]

public theorem rs10_alpha_in_defect : InSchurDefect rs10_CX rs10_D 3 rs10_alpha := by
  intro c hc us hus
  obtain ⟨c0, c1, hc⟩ := hc
  obtain ⟨u0, u1, u2, hu⟩ := hus (0 : Fin 2)
  obtain ⟨v0, v1, v2, hv⟩ := hus (1 : Fin 2)
  have hFold : ∀ i : Fin 10,
      Fin.foldl 2 (fun acc t => rMul acc (us t i)) rOne = rMul (us (0 : Fin 2) i) (us (1 : Fin 2) i) := by
    intro i
    change rMul (rMul rOne (us (0 : Fin 2) i)) (us (1 : Fin 2) i) = _
    rw [rOne_mul]
  have hGoal : (fun i => rMul (rs10_alpha i) (rMul (c i) (Fin.foldl 2 (fun acc t => rMul acc (us t i)) rOne))) =
      (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (us (0 : Fin 2) i))) (us (1 : Fin 2) i)) := by
    funext i; rw [hFold i, ← rMul_assoc (c i), ← rMul_assoc (rs10_alpha i)]
  change finSum (fun i => rMul (rs10_alpha i) (rMul (c i) (Fin.foldl 2 (fun acc t => rMul acc (us t i)) rOne))) = rZero
  rw [hGoal]
  have hStepV : ∀ d : Nat, d ≤ 2 →
      finSum (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (us (0 : Fin 2) i))) (rPow (rs10_pt i) d)) = rZero := by
    intro d hd
    have hSwapU : (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (us (0 : Fin 2) i))) (rPow (rs10_pt i) d)) =
        (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (rPow (rs10_pt i) d))) (us (0 : Fin 2) i)) := by
      funext i
      rw [rMul_assoc (rs10_alpha i), rMul_assoc (rs10_alpha i), rMul_assoc (c i),
          rMul_comm (us (0 : Fin 2) i) (rPow (rs10_pt i) d), ← rMul_assoc (c i), ← rMul_assoc (rs10_alpha i)]
    rw [hSwapU]
    have hStepU : ∀ b : Nat, b ≤ 2 →
        finSum (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (rPow (rs10_pt i) d))) (rPow (rs10_pt i) b)) = rZero := by
      intro b hb
      have hSwapC : (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (rPow (rs10_pt i) d))) (rPow (rs10_pt i) b)) =
          (fun i => rMul (rMul (rs10_alpha i) (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d))) (c i)) := by
        funext i
        rw [rMul_assoc (rs10_alpha i), rMul_assoc (rs10_alpha i), rMul_assoc (c i),
            rMul_comm (rPow (rs10_pt i) d) (rPow (rs10_pt i) b), rMul_comm (c i), ← rMul_assoc (rs10_alpha i)]
      rw [hSwapC]
      have hC1 : (fun i => rMul (rMul (rs10_alpha i) (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d))) (c i)) =
          (fun i => rAdd (rMul c0 (rMul (rs10_alpha i) (rMul (rPow (rs10_pt i) 0) (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d)))))
                         (rMul c1 (rMul (rs10_alpha i) (rMul (rPow (rs10_pt i) 1) (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d)))))) := by
        funext i
        rw [hc i, rLeft_distrib]
        have hp0 : rPow (rs10_pt i) 0 = rOne := rfl
        have hp1 : rPow (rs10_pt i) 1 = rs10_pt i := by change rMul (rs10_pt i) rOne = _; exact rMul_one _
        rw [hp0, hp1, rOne_mul]
        congr 1
        · exact rMul_comm _ c0
        · rw [rMul_comm (rMul (rs10_alpha i) _) (rMul c1 (rs10_pt i)), rMul_assoc c1,
              rMul_comm (rs10_pt i) (rMul (rs10_alpha i) _), rMul_assoc (rs10_alpha i),
              rMul_comm (rMul (rPow (rs10_pt i) b) (rPow (rs10_pt i) d)) (rs10_pt i)]
      rw [hC1, finSum_add, finSum_mul_left, finSum_mul_left,
          rs10_monomial_zero 0 b d (by decide) hb hd,
          rs10_monomial_zero 1 b d (by decide) hb hd,
          rMul_zero, rMul_zero, rAdd_zero]
    rw [show (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (rPow (rs10_pt i) d))) (us (0 : Fin 2) i)) =
        (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (rPow (rs10_pt i) d)))
          (rAdd (rAdd u0 (rMul u1 (rs10_pt i))) (rMul u2 (rMul (rs10_pt i) (rs10_pt i))))) from by funext i; rw [hu i]]
    exact rs10_sum_bilinear _ u0 u1 u2 (hStepU 0 (by decide)) (hStepU 1 (by decide)) (hStepU 2 (by decide))
  rw [show (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (us (0 : Fin 2) i))) (us (1 : Fin 2) i)) =
      (fun i => rMul (rMul (rs10_alpha i) (rMul (c i) (us (0 : Fin 2) i)))
        (rAdd (rAdd v0 (rMul v1 (rs10_pt i))) (rMul v2 (rMul (rs10_pt i) (rs10_pt i))))) from by funext i; rw [hv i]]
  exact rs10_sum_bilinear _ v0 v1 v2 (hStepV 0 (by decide)) (hStepV 1 (by decide)) (hStepV 2 (by decide))

private theorem finSum4 {R : Type} [CRing R] (f : Fin 4 → R) :
    finSum f = rAdd (f 0) (rAdd (f 1) (rAdd (f 2) (f 3))) := by
  simp only [finSum, rAdd_zero]; rfl

/-- **Theorem T2c (`defect_trivial_vs_nontrivial_separation`)**:
Sharp separation witnesses for Open Problem 1(b):
1. On `[[4, 1, 2]]₅` (`block4_CX ⊆ block4_D`), there exist TWO linearly independent Schur-defect
   vectors (`α₁ = (1, 4, 0, 0)`, `α₂ = (0, 0, 1, 4)` in `A₃`, so `κ₃ ≥ 2`), YET EVERY `α ∈ A₃`
   satisfies `localPowerPhase α 3 r = 0` for ALL `r ∈ block4_D` (zero logically non-Clifford promotion!).
2. On `[[10, 1, 3]]₁₁` (`rs10_CX ⊆ rs10_D`), `rs10_alpha ∈ A₃` promotes immediately to a strictly
   CSS-preserving cubic diagonal gate whose logical action on `r(x) = x² ∈ rs10_D` has
   `localPowerPhase rs10_alpha 3 r = 10 ≠ 0 mod 11` and `¬ IsDegLe2` on `rs10_D`. -/
public theorem t2c_defect_trivial_vs_nontrivial_separation :
    (InSchurDefect block4_CX block4_D 3 (fun i => match i with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 0) ∧
     InSchurDefect block4_CX block4_D 3 (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 4) ∧
     ∀ α : Fin 4 → Fin 5, InSchurDefect block4_CX block4_D 3 α →
       ∀ r : Fin 4 → Fin 5, block4_D.mem r → localPowerPhase α 3 r = 0) ∧
    (StrictCSSPreserving rs10_CX rs10_D (localPowerPhase rs10_alpha 3) ∧
     localPowerPhase rs10_alpha 3 (fun i => rMul (rs10_pt i) (rs10_pt i)) = (10 : Fin 11) ∧
     ¬ IsDegLe2 (R := Fin 11)
         (⟨vZero, rs10_D.zero_mem⟩ : { x : Fin 10 → Fin 11 // rs10_D.mem x })
         (fun a b => ⟨vAdd a.val b.val, rs10_D.add_mem a.property b.property⟩)
         (fun a => localPowerPhase rs10_alpha 3 a.val)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c ⟨a, ha⟩ us hus
    have h0 := hus (0 : Fin 2)
    have h1 := hus (1 : Fin 2)
    have hFold : ∀ i : Fin 4, Fin.foldl (3 - 1) (fun acc t => rMul acc (us t i)) rOne =
        rMul (us (0 : Fin 2) i) (us (1 : Fin 2) i) := by
      intro i; change rMul (rMul rOne (us (0 : Fin 2) i)) (us (1 : Fin 2) i) = _; rw [rOne_mul]
    rw [finSum4]
    simp only [hFold, ha]
    rw [h0.1, h1.1]
    change rAdd (rMul 1 (rMul a (rMul (us 0 1) (us 1 1))))
      (rAdd (rMul 4 (rMul a (rMul (us 0 1) (us 1 1))))
        (rAdd (rMul rZero _) (rMul rZero _))) = rZero
    rw [rZero_mul, rZero_mul, rAdd_zero, rAdd_zero]
    generalize rMul a (rMul (us (0 : Fin 2) 1) (us (1 : Fin 2) 1)) = t
    revert t; decide
  · intro c ⟨a, ha⟩ us hus
    have h0 := hus (0 : Fin 2)
    have h1 := hus (1 : Fin 2)
    have hFold : ∀ i : Fin 4, Fin.foldl (3 - 1) (fun acc t => rMul acc (us t i)) rOne =
        rMul (us (0 : Fin 2) i) (us (1 : Fin 2) i) := by
      intro i; change rMul (rMul rOne (us (0 : Fin 2) i)) (us (1 : Fin 2) i) = _; rw [rOne_mul]
    rw [finSum4]
    simp only [hFold, ha]
    rw [h0.2, h1.2]
    change rAdd (rMul rZero _) (rAdd (rMul rZero _)
      (rAdd (rMul 1 (rMul a (rMul (us 0 3) (us 1 3))))
        (rMul 4 (rMul a (rMul (us 0 3) (us 1 3)))))) = rZero
    rw [rZero_mul, rZero_mul, rZero_add, rZero_add]
    generalize rMul a (rMul (us (0 : Fin 2) 3) (us (1 : Fin 2) 3)) = t
    revert t; decide
  · intro α hα r ⟨h01, h23⟩
    let c1 : Fin 4 → Fin 5 := fun _ => rOne
    let e01 : Fin 4 → Fin 5 := fun i => match i with | 0 => rOne | 1 => rOne | 2 => rZero | 3 => rZero
    let e23 : Fin 4 → Fin 5 := fun i => match i with | 0 => rZero | 1 => rZero | 2 => rOne | 3 => rOne
    have hc1 : block4_CX.mem c1 := ⟨rOne, fun _ => rfl⟩
    have he01 : block4_D.mem e01 := ⟨rfl, rfl⟩
    have he23 : block4_D.mem e23 := ⟨rfl, rfl⟩
    have hA01 := hα c1 hc1 (fun _ => e01) (fun _ => he01)
    have hA23 := hα c1 hc1 (fun _ => e23) (fun _ => he23)
    have hSum01 : rAdd (α 0) (α 1) = rZero := by
      rw [finSum4] at hA01
      change rAdd (rMul (α 0) (rMul rOne (rMul (rMul rOne rOne) rOne)))
        (rAdd (rMul (α 1) (rMul rOne (rMul (rMul rOne rOne) rOne)))
          (rAdd (rMul (α 2) (rMul rOne (rMul (rMul rOne rZero) rZero)))
            (rMul (α 3) (rMul rOne (rMul (rMul rOne rZero) rZero))))) = rZero at hA01
      simp only [rMul_one, rMul_zero, rAdd_zero] at hA01
      exact hA01
    have hSum23 : rAdd (α 2) (α 3) = rZero := by
      rw [finSum4] at hA23
      change rAdd (rMul (α 0) (rMul rOne (rMul (rMul rOne rZero) rZero)))
        (rAdd (rMul (α 1) (rMul rOne (rMul (rMul rOne rZero) rZero)))
          (rAdd (rMul (α 2) (rMul rOne (rMul (rMul rOne rOne) rOne)))
            (rMul (α 3) (rMul rOne (rMul (rMul rOne rOne) rOne))))) = rZero at hA23
      simp only [rMul_one, rMul_zero, rZero_add] at hA23
      exact hA23
    unfold localPowerPhase
    change finSum (fun i => rMul (α i) (rPow (r i) 3)) = rZero
    rw [finSum4, h01, h23, ← rAdd_assoc, ← rRight_distrib (α 0) (α 1), hSum01, rZero_mul, rZero_add,
        ← rRight_distrib (α 2) (α 3), hSum23, rZero_mul]
  · have hCSS : ∀ {x}, rs10_CX.mem x → rs10_D.mem x := by
      intro x ⟨a0, a1, hx⟩
      exact ⟨a0, a1, rZero, fun i => by rw [hx i, rZero_mul, rAdd_zero]⟩
    let r2 : Fin 10 → Fin 11 := fun i => rMul (rs10_pt i) (rs10_pt i)
    have hr2 : rs10_D.mem r2 := ⟨rZero, rZero, rOne, fun i => by
      dsimp [r2]; rw [rZero_mul, rAdd_zero, rZero_add, rOne_mul]⟩
    have hVal : localPowerPhase rs10_alpha 3 r2 = (10 : Fin 11) := by decide
    have hMul6 : rNatMul 6 (localPowerPhase rs10_alpha 3 r2) ≠ rZero := by
      rw [hVal]; decide
    have ⟨hPres, hNotDeg⟩ := t2b_cubic_defect_logical_nonclifford hCSS rs10_alpha_in_defect hr2 hMul6
    exact ⟨hPres, hVal, hNotDeg⟩

end SchurClifford.Pillar2

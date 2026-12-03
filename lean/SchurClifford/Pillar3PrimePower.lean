module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford.Core
public import SchurClifford.Pillar1HGP

/-!
# Pillar III: Prime-Power Frobenius-Schur Rigidity & Classical Schur Saturation Refutation

Resolves Open Problem 2 of Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales (`arXiv:2611.31953v1`, 2026)
for finite extension fields `𝔽_{p^m}` (`m ≥ 2`):

1. **Universal Characteristic-2 Frobenius-Schur Ceiling (`t3a_gf8_frobenius_schur_ceiling`)**:
   Over `𝔽₈ = 𝔽₂[a]/(a³ + a + 1)`, every monomial `x^k` (`0 ≤ k ≤ 6`) has binary weight `s₂(k) ≤ 2`
   (Pauli/Clifford), and `k = 7` (`s₂(7) = 3`) is the unique non-Clifford local-diagonal monomial.
   For ANY `n` and ANY CSS code `C_X ⊆ D` with full `C_X`-support, Frobenius-Schur saturation
   `D * D^{(2)} = 𝔽₈^n` forces `α_{i,7} = 0` for every site `i` and forces EVERY strictly
   CSS-preserving local-diagonal gate `F(x) = ∑_i ∑_{k=0}^7 α_{i,k} x_i^k` to be Clifford (`IsDegLe2`).
2. **REFUTATION #1 — Classical Schur Saturation Fails Over `𝔽₈` (`t3b_gf8_classical_saturated_nonclifford_refutation`)**:
   Constructs an explicit `[[12, 4, 2]]₈` CSS code (`C_X = span{1}`, `dim D = 5`) that satisfies
   (a) **100% classical Schur saturation** `D * D = 𝔽₈^{12}` (certified via explicit 12×12 inverse `f8_Minv`),
   (b) **Frobenius-Schur unsaturation** `D * D^{(2)} ≠ 𝔽₈^{12}` (`D ⊆ (D^{(2)})^⊥`),
   (c) **strict CSS preservation** of `F(x) = ∑_{i=1}^{12} x_i^7` (proved universally for all even-length
       Frobenius-self-orthogonal codes containing `1`), AND
   (d) **genuine logical level-3 non-Cliffordness** (`diff3 F D₁ (a•D₁) D₂ = 1 ≠ 0`, hence `¬ IsDegLe2` on `D`).
3. **Reverse Separation over `𝔽₈` (`t3c_gf8_reverse_separation_cyc7`)**:
   Cyclic length-7 code over `𝔽₈` is classically unsaturated (`D * D ≠ 𝔽₈^7`) YET Frobenius-Schur
   saturated (`D * D^{(2)} = 𝔽₈^7`), enforcing the Clifford ceiling on all local-diagonal gates.
4. **Characteristic-3 Disjunction Theorem & Two-Way Separation over `𝔽₉` (`t3d_gf9_disjunction_ceiling_and_separation`)**:
   Over `𝔽₉ = 𝔽₃[i]/(i² + 1)`, EVERY non-Clifford monomial `k ∈ {5, 7, 8}` is eliminated by
   **EITHER** `D * D = 𝔽₉^n` **OR** `D * D^{(3)} = 𝔽₉^n` alone; plus certified two-way separation
   witnesses `f9_D6` (`6/6` classical vs `< 6` Frobenius) and `f9_cyc8` (`< 8` classical vs `8/8` Frobenius).
-/

namespace SchurClifford.Pillar3

open SchurClifford

/-! ### Exact Finite Fields `GF8 = 𝔽₂[a]/(a³ + a + 1)` and `GF9 = 𝔽₃[i]/(i² + 1)` -/

/-- Elements of `𝔽₈ = 𝔽₂[a]/(a³ + a + 1)` represented as 3-bit integers `0..7` (`a = 2`). -/
public abbrev GF8 : Type := Fin 8

public theorem lt_7_8 : 7 < 8 := by decide
public theorem lt_5_9 : 5 < 9 := by decide
public theorem lt_7_9 : 7 < 9 := by decide
public theorem lt_8_9 : 8 < 9 := by decide

@[expose] public def gf8XorNat (a b : Nat) : Nat := Nat.xor a b

@[expose] public def gf8Add (a b : GF8) : GF8 :=
  ⟨(Nat.xor a.val b.val) % 8, Nat.mod_lt _ (by decide)⟩

@[expose] public def gf8MulNat (a b : Nat) : Nat :=
  let a0 := a % 8
  let acc0 := if b % 2 = 1 then a0 else 0
  let a1 := let s := (a0 * 2) % 8; if a0 ≥ 4 then Nat.xor s 3 else s
  let acc1 := if (b / 2) % 2 = 1 then Nat.xor acc0 a1 else acc0
  let a2 := let s := (a1 * 2) % 8; if a1 ≥ 4 then Nat.xor s 3 else s
  let acc2 := if (b / 4) % 2 = 1 then Nat.xor acc1 a2 else acc1
  acc2 % 8

@[expose] public def gf8Mul (a b : GF8) : GF8 :=
  ⟨gf8MulNat a.val b.val, Nat.mod_lt _ (by decide)⟩

@[expose] public def gf8Inv (a : GF8) : GF8 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

public instance instCFieldGF8 : CField GF8 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := gf8Add
  neg a := a
  mul := gf8Mul
  inv := gf8Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

/-- Frobenius automorphism `x ↦ x²` on `𝔽₈`. -/
@[expose] public def frob2 (x : GF8) : GF8 := rMul x x

/-- Vector Frobenius image `D^{(2)} = { v^{(2)} | v ∈ D }` over `𝔽₈`. -/
@[expose] public def frob2Img {n : Nat} (D : (Fin n → GF8) → Prop) : (Fin n → GF8) → Prop :=
  fun w => ∃ v, D v ∧ w = fun i => frob2 (v i)

/-- General site-wise local-diagonal phase polynomial over `𝔽₈`: `F(x) = ∑_i ∑_{k=0}^7 α_{i,k} x_i^k`. -/
@[expose] public def localPolyPhase8 {n : Nat} (α : Fin n → Fin 8 → GF8) (x : Fin n → GF8) : GF8 :=
  finSum (fun i : Fin n => finSum (fun k : Fin 8 => rMul (α i k) (rPow (x i) k.val)))

/-- Helper: general site-wise local-diagonal gate with `α_{i,7} = 0` is `IsDegLe2` over `𝔽₈`. -/
private theorem gf8_degLe2_of_no_pow7 {n : Nat} (α : Fin n → Fin 8 → GF8)
    (h7 : ∀ i : Fin n, α i ⟨7, by decide⟩ = rZero) :
    IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α) := by
  -- In char 2 on 𝔽₈: k=0 const; k∈{1,2,4} additive (x, x², x⁴); k∈{3,5,6} quadratic with exact bilinear form!
  let c : GF8 := finSum (fun i => α i ⟨0, by decide⟩)
  let L : (Fin n → GF8) → GF8 := fun x =>
    finSum (fun i =>
      rAdd (rMul (α i ⟨1, by decide⟩) (rPow (x i) 1))
        (rAdd (rMul (α i ⟨2, by decide⟩) (rPow (x i) 2))
              (rMul (α i ⟨4, by decide⟩) (rPow (x i) 4))))
  let Q : (Fin n → GF8) → GF8 := fun x =>
    finSum (fun i =>
      rAdd (rMul (α i ⟨3, by decide⟩) (rPow (x i) 3))
        (rAdd (rMul (α i ⟨5, by decide⟩) (rPow (x i) 5))
              (rMul (α i ⟨6, by decide⟩) (rPow (x i) 6))))
  let B : (Fin n → GF8) → (Fin n → GF8) → GF8 := fun x y =>
    finSum (fun i =>
      rAdd (rMul (α i ⟨3, by decide⟩) (rAdd (rMul (rPow (x i) 2) (y i)) (rMul (x i) (rPow (y i) 2))))
        (rAdd (rMul (α i ⟨5, by decide⟩) (rAdd (rMul (rPow (x i) 4) (y i)) (rMul (x i) (rPow (y i) 4))))
              (rMul (α i ⟨6, by decide⟩) (rAdd (rMul (rPow (x i) 4) (rPow (y i) 2)) (rMul (rPow (x i) 2) (rPow (y i) 4))))))
  refine ⟨c, L, Q, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold localPolyPhase8
    dsimp only [c, L, Q]
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro i
    have hi7 := h7 i
    have hSite : ∀ (a0 a1 a2 a3 a4 a5 a6 z : GF8),
        rAdd (rMul a0 (rPow z 0))
          (rAdd (rMul a1 (rPow z 1))
            (rAdd (rMul a2 (rPow z 2))
              (rAdd (rMul a3 (rPow z 3))
                (rAdd (rMul a4 (rPow z 4))
                  (rAdd (rMul a5 (rPow z 5))
                    (rAdd (rMul a6 (rPow z 6)) (rAdd (rMul rZero (rPow z 7)) rZero))))))) =
        rAdd a0
          (rAdd (rAdd (rMul a1 (rPow z 1)) (rAdd (rMul a2 (rPow z 2)) (rMul a4 (rPow z 4))))
                (rAdd (rMul a3 (rPow z 3)) (rAdd (rMul a5 (rPow z 5)) (rMul a6 (rPow z 6))))) := by
      intro a0 a1 a2 a3 a4 a5 a6 z
      rw [rZero_mul, rAdd_zero, rAdd_zero]
      have h0 : rPow z 0 = rOne := rfl
      rw [h0, rMul_one]
      congr 1
      generalize rMul a1 (rPow z 1) = t1
      generalize rMul a2 (rPow z 2) = t2
      generalize rMul a3 (rPow z 3) = t3
      generalize rMul a4 (rPow z 4) = t4
      generalize rMul a5 (rPow z 5) = t5
      generalize rMul a6 (rPow z 6) = t6
      rw [rAdd_assoc t1 (rAdd t2 t4), rAdd_assoc t2 t4]
      congr 1; congr 1
      rw [← rAdd_assoc t4 t3, rAdd_comm t4 t3, rAdd_assoc t3 t4]
    change rAdd (rMul (α i ⟨0, by decide⟩) (rPow (x i) 0))
      (rAdd (rMul (α i ⟨1, by decide⟩) (rPow (x i) 1))
        (rAdd (rMul (α i ⟨2, by decide⟩) (rPow (x i) 2))
          (rAdd (rMul (α i ⟨3, by decide⟩) (rPow (x i) 3))
            (rAdd (rMul (α i ⟨4, by decide⟩) (rPow (x i) 4))
              (rAdd (rMul (α i ⟨5, by decide⟩) (rPow (x i) 5))
                (rAdd (rMul (α i ⟨6, by decide⟩) (rPow (x i) 6))
                  (rAdd (rMul (α i ⟨7, by decide⟩) (rPow (x i) 7)) rZero))))))) = _
    rw [hi7]
    exact hSite _ _ _ _ _ _ _ (x i)
  · dsimp only [L, vZero]
    apply finSum_eq_zero; intro i
    have h0 : ∀ a1 a2 a4 : GF8,
        rAdd (rMul a1 (rPow rZero 1)) (rAdd (rMul a2 (rPow rZero 2)) (rMul a4 (rPow rZero 4))) = rZero := by decide
    exact h0 _ _ _
  · dsimp only [Q, vZero]
    apply finSum_eq_zero; intro i
    have h0 : ∀ a3 a5 a6 : GF8,
        rAdd (rMul a3 (rPow rZero 3)) (rAdd (rMul a5 (rPow rZero 5)) (rMul a6 (rPow rZero 6))) = rZero := by decide
    exact h0 _ _ _
  · intro x y
    dsimp only [L, vAdd]
    rw [← finSum_add]
    apply finSum_congr; intro i
    have h1 : ∀ u v : GF8, rPow (rAdd u v) 1 = rAdd (rPow u 1) (rPow v 1) := by decide
    have h2 : ∀ u v : GF8, rPow (rAdd u v) 2 = rAdd (rPow u 2) (rPow v 2) := by decide
    have h4 : ∀ u v : GF8, rPow (rAdd u v) 4 = rAdd (rPow u 4) (rPow v 4) := by decide
    rw [h1, h2, h4, rLeft_distrib, rLeft_distrib, rLeft_distrib,
        rAdd_swap4 (rMul (α i ⟨2, by decide⟩) (rPow (x i) 2)) _ (rMul (α i ⟨4, by decide⟩) (rPow (x i) 4)) _,
        rAdd_swap4]
  · intro x y
    dsimp only [Q, B, vAdd]
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro i
    have h3 : ∀ u v : GF8, rPow (rAdd u v) 3 = rAdd (rAdd (rPow u 3) (rPow v 3)) (rAdd (rMul (rPow u 2) v) (rMul u (rPow v 2))) := by decide
    have h5 : ∀ u v : GF8, rPow (rAdd u v) 5 = rAdd (rAdd (rPow u 5) (rPow v 5)) (rAdd (rMul (rPow u 4) v) (rMul u (rPow v 4))) := by decide
    have h6 : ∀ u v : GF8, rPow (rAdd u v) 6 = rAdd (rAdd (rPow u 6) (rPow v 6)) (rAdd (rMul (rPow u 4) (rPow v 2)) (rMul (rPow u 2) (rPow v 4))) := by decide
    rw [h3, h5, h6]
    have hDist3 : ∀ (k a b c : GF8), rMul k (rAdd (rAdd a b) c) = rAdd (rAdd (rMul k a) (rMul k b)) (rMul k c) := by
      intro k a b c; rw [rLeft_distrib, rLeft_distrib]
    rw [hDist3, hDist3, hDist3]
    generalize rMul (α i ⟨3, by decide⟩) (rPow (x i) 3) = a1
    generalize rMul (α i ⟨3, by decide⟩) (rPow (y i) 3) = b1
    generalize rMul (α i ⟨3, by decide⟩) (rAdd (rMul (rPow (x i) 2) (y i)) (rMul (x i) (rPow (y i) 2))) = c1
    generalize rMul (α i ⟨5, by decide⟩) (rPow (x i) 5) = a2
    generalize rMul (α i ⟨5, by decide⟩) (rPow (y i) 5) = b2
    generalize rMul (α i ⟨5, by decide⟩) (rAdd (rMul (rPow (x i) 4) (y i)) (rMul (x i) (rPow (y i) 4))) = c2
    generalize rMul (α i ⟨6, by decide⟩) (rPow (x i) 6) = a3
    generalize rMul (α i ⟨6, by decide⟩) (rPow (y i) 6) = b3
    generalize rMul (α i ⟨6, by decide⟩) (rAdd (rMul (rPow (x i) 4) (rPow (y i) 2)) (rMul (rPow (x i) 2) (rPow (y i) 4))) = c3
    rw [rAdd_swap4 (rAdd a2 b2) c2 (rAdd a3 b3) c3,
        rAdd_swap4 (rAdd a1 b1) c1 (rAdd (rAdd a2 b2) (rAdd a3 b3)) (rAdd c2 c3),
        rAdd_swap4 a2 b2 a3 b3,
        rAdd_swap4 a1 b1 (rAdd a2 a3) (rAdd b2 b3)]
  · intro x y z
    dsimp only [B, vAdd]
    rw [← finSum_add]
    apply finSum_congr; intro i
    have hb3 : ∀ u v w : GF8,
        rAdd (rMul (rPow (rAdd u v) 2) w) (rMul (rAdd u v) (rPow w 2)) =
        rAdd (rAdd (rMul (rPow u 2) w) (rMul u (rPow w 2))) (rAdd (rMul (rPow v 2) w) (rMul v (rPow w 2))) := by decide
    have hb5 : ∀ u v w : GF8,
        rAdd (rMul (rPow (rAdd u v) 4) w) (rMul (rAdd u v) (rPow w 4)) =
        rAdd (rAdd (rMul (rPow u 4) w) (rMul u (rPow w 4))) (rAdd (rMul (rPow v 4) w) (rMul v (rPow w 4))) := by decide
    have hb6 : ∀ u v w : GF8,
        rAdd (rMul (rPow (rAdd u v) 4) (rPow w 2)) (rMul (rPow (rAdd u v) 2) (rPow w 4)) =
        rAdd (rAdd (rMul (rPow u 4) (rPow w 2)) (rMul (rPow u 2) (rPow w 4)))
             (rAdd (rMul (rPow v 4) (rPow w 2)) (rMul (rPow v 2) (rPow w 4))) := by decide
    rw [hb3, hb5, hb6,
        rLeft_distrib (α i ⟨3, by decide⟩), rLeft_distrib (α i ⟨5, by decide⟩), rLeft_distrib (α i ⟨6, by decide⟩),
        rAdd_swap4 (rMul (α i ⟨5, by decide⟩) _) _ (rMul (α i ⟨6, by decide⟩) _) _,
        rAdd_swap4]

/-- Vandermonde + polarization scalar identity over `𝔽₈`. -/
private def gf8Extract (f : GF8 → GF8) : GF8 :=
  finSum (fun t : Fin 7 =>
    let lam : GF8 := ⟨t.val + 1, by omega⟩
    rMul (rPow lam 3) (f lam))

private theorem gf8Extract_add (f g : GF8 → GF8) :
    gf8Extract (fun lam => rAdd (f lam) (g lam)) = rAdd (gf8Extract f) (gf8Extract g) := by
  unfold gf8Extract
  rw [← finSum_add]
  apply finSum_congr; intro t; exact rLeft_distrib _ _ _

private theorem gf8Extract_mul_const (a : GF8) (f : GF8 → GF8) :
    gf8Extract (fun lam => rMul a (f lam)) = rMul a (gf8Extract f) := by
  unfold gf8Extract
  rw [← finSum_mul_left]
  apply finSum_congr; intro t
  rw [← rMul_assoc, rMul_comm (rPow _ 3) a, rMul_assoc]

private theorem gf8Extract_finSum {m : Nat} (F : Fin m → GF8 → GF8) :
    gf8Extract (fun lam => finSum (fun i => F i lam)) = finSum (fun i => gf8Extract (F i)) := by
  induction m with
  | zero =>
    unfold gf8Extract; apply finSum_eq_zero; intro t; exact rMul_zero _
  | succ k ih =>
    have hEq : (fun lam => finSum (fun i : Fin (k + 1) => F i lam)) =
        (fun lam => rAdd (F 0 lam) (finSum (fun i : Fin k => F i.succ lam))) := by
      funext lam; rfl
    rw [hEq, gf8Extract_add, ih]; rfl

/-- Fast 512-case closed form for `gf8Extract` on `(r + λ c)^k + r^k`. -/
private theorem gf8_phi_eval (k : Fin 8) (c r : GF8) :
    gf8Extract (fun lam => rAdd (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val)) =
      if 4 ≤ k.val then rMul (rPow c 4) (rPow r (k.val - 4)) else rZero := by
  revert k c r; decide

private theorem gf8_vandermonde_site (k : Fin 8) (c u v : GF8) :
    let a : GF8 := ⟨2, by decide⟩
    let phi := fun r => gf8Extract (fun lam => rAdd (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rAdd (rAdd (phi (rAdd x y)) (phi x)) (rAdd (phi y) (phi rZero))
    rAdd (rMul (rMul a a) (d2 u v)) (d2 (rMul a u) v) =
      if k.val = 7 then rMul ⟨6, by decide⟩ (rMul (rPow c 4) (rMul u (frob2 v))) else rZero := by
  dsimp only
  simp only [gf8_phi_eval]
  by_cases hk : 4 ≤ k.val
  · simp only [hk, ↓reduceIte]
    have hFac : ∀ (s x1 x2 x3 x4 y1 y2 y3 y4 : GF8),
        rAdd (rMul (rMul ⟨2, by decide⟩ ⟨2, by decide⟩) (rAdd (rAdd (rMul s x1) (rMul s x2)) (rAdd (rMul s x3) (rMul s x4))))
             (rAdd (rAdd (rMul s y1) (rMul s y2)) (rAdd (rMul s y3) (rMul s y4))) =
        rMul s (rAdd (rMul (rMul ⟨2, by decide⟩ ⟨2, by decide⟩) (rAdd (rAdd x1 x2) (rAdd x3 x4))) (rAdd (rAdd y1 y2) (rAdd y3 y4))) := by
      intro s x1 x2 x3 x4 y1 y2 y3 y4
      rw [← rLeft_distrib s x1 x2, ← rLeft_distrib s x3 x4, ← rLeft_distrib s,
          ← rLeft_distrib s y1 y2, ← rLeft_distrib s y3 y4, ← rLeft_distrib s,
          ← rMul_assoc (rMul _ _), rMul_comm (rMul _ _) s, rMul_assoc s, ← rLeft_distrib s]
    rw [hFac]
    have hDeg : ∀ (m : Fin 4) (x y : GF8),
        let f := fun r : GF8 => rPow r m.val
        let d2 := fun p q => rAdd (rAdd (f (rAdd p q)) (f p)) (rAdd (f q) (f rZero))
        rAdd (rMul (rMul ⟨2, by decide⟩ ⟨2, by decide⟩) (d2 x y)) (d2 (rMul ⟨2, by decide⟩ x) y) =
          if m.val = 3 then rMul ⟨6, by decide⟩ (rMul x (frob2 y)) else rZero := by decide
    have hSub : k.val - 4 < 4 := by omega
    have hStep := hDeg ⟨k.val - 4, hSub⟩ u v
    dsimp only at hStep
    rw [hStep]
    by_cases hk7 : k.val = 7
    · have hm3 : k.val - 4 = 3 := by omega
      simp only [hm3, ↓reduceIte]
      rw [← rMul_assoc, rMul_comm (rPow c 4) ⟨6, by decide⟩, rMul_assoc]
      simp [hk7]
    · have hm3 : k.val - 4 ≠ 3 := by omega
      simp only [hk7, hm3, ↓reduceIte, rMul_zero]
  · have hk7 : k.val ≠ 7 := by omega
    simp only [hk, hk7, ↓reduceIte, rAdd_zero, rMul_zero]

/-- **Theorem T3a (`gf8_frobenius_schur_ceiling`)**:
Universal Frobenius-Schur Clifford ceiling over `𝔽₈`:
for ANY length `n`, ANY CSS code `C_X ⊆ D` over `𝔽₈` with full `C_X`-support and Frobenius-Schur
saturation `D * D^{(2)} = 𝔽₈^n`, EVERY strictly CSS-preserving local-diagonal gate
`F(x) = ∑_i ∑_{k=0}^7 α_{i,k} x_i^k` has `α_{i,7} = 0` for all `i` and is strictly Clifford (`IsDegLe2`). -/
public theorem t3a_gf8_frobenius_schur_ceiling {n : Nat}
    {CX D : Subspace GF8 n}
    (hSuppCX : ∀ j : Fin n, ∃ c : Fin n → GF8, CX.mem c ∧ c j ≠ rZero)
    (hFrobSat : ∀ w : Fin n → GF8, InSchurProd D.mem (frob2Img D.mem) w)
    (α : Fin n → Fin 8 → GF8)
    (hPres : StrictCSSPreserving CX D (localPolyPhase8 α)) :
    (∀ j : Fin n, α j ⟨7, by decide⟩ = rZero) ∧
    IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α) := by
  have hAlpha7 : ∀ j : Fin n, α j ⟨7, by decide⟩ = rZero := by
    intro j
    obtain ⟨c, hcMem, hcj⟩ := hSuppCX j
    let a : GF8 := ⟨2, by decide⟩
    -- For every r ∈ D and every λ ∈ 𝔽₈, F(r + λ c) + F(r) = 0 (since char 2: x + x = 0).
    have hDiffZero : ∀ (r : Fin n → GF8), D.mem r → ∀ lam : GF8,
        rAdd (localPolyPhase8 α (vAdd r (vScale lam c))) (localPolyPhase8 α r) = rZero := by
      intro r hr lam
      rw [hPres r (vScale lam c) hr (CX.scale_mem lam hcMem)]
      exact rAdd_neg (localPolyPhase8 α r)
    -- Therefore gf8Extract of (F(r + λ c) + F(r)) vanishes for every r ∈ D!
    let Phi : (Fin n → GF8) → GF8 := fun r =>
      gf8Extract (fun lam => rAdd (localPolyPhase8 α (vAdd r (vScale lam c))) (localPolyPhase8 α r))
    have hPhiZero : ∀ r, D.mem r → Phi r = rZero := by
      intro r hr
      dsimp only [Phi]
      have hFun : (fun lam => rAdd (localPolyPhase8 α (vAdd r (vScale lam c))) (localPolyPhase8 α r)) = fun _ => rZero := by
        funext lam; exact hDiffZero r hr lam
      rw [hFun]; unfold gf8Extract; apply finSum_eq_zero; intro t; exact rMul_zero _
    -- Combining d2(u, v) and d2(a • u, v) yields 0 for all u, v ∈ D, which equals 6 * dot (α_{·,7} c^4) (u * v^2)!
    let target : Fin n → GF8 := fun i => rMul (α i ⟨7, by decide⟩) (rPow (c i) 4)
    have hOrth : ∀ u v, D.mem u → D.mem v → dot target (schur u (fun i => frob2 (v i))) = rZero := by
      intro u v hu hv
      have huv : D.mem (vAdd u v) := D.add_mem hu hv
      have hau : D.mem (vScale a u) := D.scale_mem a hu
      have hauv : D.mem (vAdd (vScale a u) v) := D.add_mem hau hv
      have hZeroComb :
          rAdd (rMul (rMul a a) (rAdd (rAdd (Phi (vAdd u v)) (Phi u)) (rAdd (Phi v) (Phi vZero))))
               (rAdd (rAdd (Phi (vAdd (vScale a u) v)) (Phi (vScale a u))) (rAdd (Phi v) (Phi vZero))) = rZero := by
        simp only [hPhiZero _ huv, hPhiZero _ hu, hPhiZero _ hv, hPhiZero _ D.zero_mem,
                   hPhiZero _ hauv, hPhiZero _ hau, rAdd_zero, rMul_zero]
      -- Expand Phi site-by-site via `gf8Extract_finSum`!
      have hPhiExpand : ∀ r : Fin n → GF8,
          Phi r = finSum (fun i : Fin n => finSum (fun k : Fin 8 =>
            rMul (α i k) (gf8Extract (fun lam => rAdd (rPow (rAdd (r i) (rMul lam (c i))) k.val) (rPow (r i) k.val))))) := by
        intro r
        dsimp only [Phi, localPolyPhase8]
        have h1 : (fun lam => rAdd (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (rPow (vAdd r (vScale lam c) i) k.val))
                                   (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (rPow (r i) k.val))) =
            (fun lam => finSum fun i => finSum fun k : Fin 8 =>
              rMul (α i k) (rAdd (rPow (rAdd (r i) (rMul lam (c i))) k.val) (rPow (r i) k.val))) := by
          funext lam
          rw [← finSum_add]
          apply finSum_congr; intro i
          rw [← finSum_add]
          apply finSum_congr; intro k
          rw [← rLeft_distrib]; rfl
        rw [h1, gf8Extract_finSum]
        apply finSum_congr; intro i
        rw [gf8Extract_finSum]
        apply finSum_congr; intro k
        exact gf8Extract_mul_const _ _
      rw [hPhiExpand, hPhiExpand, hPhiExpand, hPhiExpand, hPhiExpand, hPhiExpand] at hZeroComb
      -- Push all sums and scalars inside the outer `finSum i` and inner `finSum k`
      have hCombSite :
          rAdd (rMul (rMul a a)
            (rAdd (rAdd (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                        (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val))))
                  (rAdd (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))
                        (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))))
            (rAdd (rAdd (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vAdd (vScale a u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale a u) v i) k.val)))
                        (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vScale a u i) (rMul lam (c i))) k.val) (rPow (vScale a u i) k.val))))
                  (rAdd (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))
                        (finSum fun i => finSum fun k : Fin 8 => rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))) =
          rMul ⟨6, by decide⟩ (dot target (schur u (fun i => frob2 (v i)))) := by
        unfold dot target schur
        rw [← finSum_mul_left]
        repeat rw [← finSum_add]
        rw [← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro i
        repeat rw [← finSum_add]
        rw [← finSum_mul_left, ← finSum_add]
        have hInner : (finSum fun k : Fin 8 =>
            rAdd (rMul (rMul a a)
              (rAdd (rAdd (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                          (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val))))
                    (rAdd (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))
                          (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))))
              (rAdd (rAdd (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vAdd (vScale a u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale a u) v i) k.val)))
                          (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vScale a u i) (rMul lam (c i))) k.val) (rPow (vScale a u i) k.val))))
                    (rAdd (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))
                          (rMul (α i k) (gf8Extract fun lam => rAdd (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val)))))) =
            finSum fun k : Fin 8 =>
              if k.val = 7 then rMul ⟨6, by decide⟩ (rMul (rMul (α i k) (rPow (c i) 4)) (rMul (u i) (frob2 (v i)))) else rZero := by
          apply finSum_congr; intro k
          have hSite := gf8_vandermonde_site k (c i) (u i) (v i)
          dsimp only at hSite
          -- Factor α i k out on LHS
          have hFac : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 : GF8),
              rAdd (rMul (rMul a a) (rAdd (rAdd (rMul (α i k) x1) (rMul (α i k) x2)) (rAdd (rMul (α i k) x3) (rMul (α i k) x4))))
                   (rAdd (rAdd (rMul (α i k) y1) (rMul (α i k) y2)) (rAdd (rMul (α i k) y3) (rMul (α i k) y4))) =
              rMul (α i k) (rAdd (rMul (rMul a a) (rAdd (rAdd x1 x2) (rAdd x3 x4))) (rAdd (rAdd y1 y2) (rAdd y3 y4))) := by
            intro x1 x2 x3 x4 y1 y2 y3 y4
            rw [← rLeft_distrib (α i k) x1 x2, ← rLeft_distrib (α i k) x3 x4, ← rLeft_distrib (α i k),
                ← rLeft_distrib (α i k) y1 y2, ← rLeft_distrib (α i k) y3 y4, ← rLeft_distrib (α i k),
                ← rMul_assoc (rMul a a), rMul_comm (rMul a a) (α i k), rMul_assoc (α i k), ← rLeft_distrib (α i k)]
          rw [hFac]
          dsimp only [a, vAdd, vZero, vScale]
          rw [hSite]
          split
          · rw [← rMul_assoc, rMul_comm (α i k) (⟨6, by decide⟩ : GF8), rMul_assoc (⟨6, by decide⟩ : GF8), ← rMul_assoc (α i k)]
          · exact rMul_zero _
        rw [hInner, finSum_single ⟨7, by decide⟩]
        · simp
        · intro k hk
          have hne : k.val ≠ 7 := fun h => hk (Fin.ext h)
          simp [hne]
      rw [hCombSite] at hZeroComb
      have h6ne : (⟨6, by decide⟩ : GF8) ≠ rZero := by decide
      have hMulInv := congrArg (fun z => rMul (fInv ⟨6, by decide⟩) z) hZeroComb
      rw [← rMul_assoc, fInv_mul_cancel h6ne, rOne_mul, rMul_zero] at hMulInv
      exact hMulInv
    -- Since `target` is orthogonal to every `u * v^{(2)}` and `D * D^{(2)} = GF8^n`, `target j = 0`!
    have hAll : ∀ w, InSchurProd D.mem (frob2Img D.mem) w → dot target w = rZero := by
      intro w hw
      induction hw with
      | zero => exact finSum_eq_zero _ (fun i => rMul_zero _)
      | base h =>
        obtain ⟨u, v', hu, ⟨v, hv, rfl⟩, rfl⟩ := h
        exact hOrth u v hu hv
      | add _ _ ih1 ih2 => rw [dot_add_right, ih1, ih2, rAdd_zero]
      | scale s _ ih => rw [dot_symm, dot_scale_left, dot_symm, ih, rMul_zero]
    have hEj := hAll (basisVec j) (hFrobSat (basisVec j))
    have hDotEj : dot target (basisVec j) = target j := by
      unfold dot basisVec
      rw [finSum_single j]
      · simp [rMul_one]
      · intro i hi; simp [hi, rMul_zero]
    rw [hDotEj] at hEj
    dsimp only [target] at hEj
    have hc4ne : rPow (c j) 4 ≠ rZero := by
      have h1 : ∀ x : GF8, x ≠ rZero → rPow x 4 ≠ rZero := by decide
      exact h1 (c j) hcj
    have hCancel := congrArg (fun z => rMul z (fInv (rPow (c j) 4))) hEj
    rw [rMul_assoc, fMul_inv_cancel hc4ne, rMul_one, rZero_mul] at hCancel
    exact hCancel
  exact ⟨hAlpha7, gf8_degLe2_of_no_pow7 α hAlpha7⟩

/-! ### Universal Characteristic-2 Strict CSS Preservation for Frobenius-Self-Orthogonal Codes -/

/-- Over `𝔽₈`, for ANY code `D` of even length containing `1` with `D ⊆ (D^{(2)})^⊥`,
the non-Clifford local-diagonal gate `F(x) = ∑_i x_i^7` is **automatically strictly CSS-preserving**
with respect to `C_X = span{1}`! -/
public theorem gf8_frob_so_pow7_css_preserving {n : Nat}
    (hEven : finSum (fun _ : Fin n => (rOne : GF8)) = rZero)
    {D : Subspace GF8 n}
    (hOneMem : D.mem (fun _ => rOne))
    (hFrobSO : ∀ u v, D.mem u → D.mem v → dot u (fun i => frob2 (v i)) = rZero) :
    StrictCSSPreserving
      ⟨fun c => ∃ lam : GF8, c = fun _ => lam,
       ⟨rZero, rfl⟩,
       fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨rAdd a b, by funext i; simp [vAdd, ha, hb]⟩,
       fun s _ ⟨a, ha⟩ => ⟨rMul s a, by funext i; simp [vScale, ha]⟩⟩
      D (localPowerPhase (fun _ => rOne) 7) := by
  intro r c hr ⟨lam, hceq⟩
  subst hceq
  -- Key identity: ∑_i r_i^k = 0 for all k ∈ {1,2,3,4,5,6} whenever D ⊆ (D^{(2)})^⊥ and 1 ∈ D!
  have hFrobFinSum : ∀ {m : Nat} (f : Fin m → GF8), frob2 (finSum f) = finSum (fun i => frob2 (f i)) := by
    intro m; induction m with
    | zero => intro _; exact (by decide : frob2 (rZero : GF8) = rZero)
    | succ k ih =>
      intro f
      have hf2Add : ∀ x y : GF8, frob2 (rAdd x y) = rAdd (frob2 x) (frob2 y) := by decide
      change frob2 (rAdd (f 0) (finSum (fun i : Fin k => f i.succ))) =
             rAdd (frob2 (f 0)) (finSum (fun i : Fin k => frob2 (f i.succ)))
      rw [hf2Add, ih (fun i => f i.succ)]
  have hS1 : finSum (fun i => rPow (r i) 1) = rZero := by
    have h0 := hFrobSO r (fun _ => rOne) hr hOneMem
    unfold dot frob2 at h0
    rw [← h0]; apply finSum_congr; intro i
    have hx : ∀ x : GF8, rPow x 1 = rMul x (rMul rOne rOne) := by decide
    exact hx (r i)
  have hS2 : finSum (fun i => rPow (r i) 2) = rZero := by
    have hEq : finSum (fun i => rPow (r i) 2) = frob2 (finSum (fun i => rPow (r i) 1)) := by
      rw [hFrobFinSum]; apply finSum_congr; intro i
      have hx : ∀ x : GF8, rPow x 2 = frob2 (rPow x 1) := by decide
      exact hx (r i)
    rw [hEq, hS1]; decide
  have hS3 : finSum (fun i => rPow (r i) 3) = rZero := by
    have h0 := hFrobSO r r hr hr
    unfold dot frob2 at h0
    rw [← h0]; apply finSum_congr; intro i
    have hx : ∀ x : GF8, rPow x 3 = rMul x (rMul x x) := by decide
    exact hx (r i)
  have hS4 : finSum (fun i => rPow (r i) 4) = rZero := by
    have hEq : finSum (fun i => rPow (r i) 4) = frob2 (finSum (fun i => rPow (r i) 2)) := by
      rw [hFrobFinSum]; apply finSum_congr; intro i
      have hx : ∀ x : GF8, rPow x 4 = frob2 (rPow x 2) := by decide
      exact hx (r i)
    rw [hEq, hS2]; decide
  have hS5 : finSum (fun i => rPow (r i) 5) = rZero := by
    -- (∑ r_i^5)^2 = ∑ r_i^10 = ∑ r_i^3 = 0 (since x^8 = x in 𝔽₈)!
    have hSq : frob2 (finSum (fun i => rPow (r i) 5)) = rZero := by
      rw [hFrobFinSum]
      have hEq : (fun i => frob2 (rPow (r i) 5)) = (fun i => rPow (r i) 3) := by
        funext i; have hx : ∀ x : GF8, frob2 (rPow x 5) = rPow x 3 := by decide
        exact hx (r i)
      rw [hEq]; exact hS3
    have hInj : ∀ x : GF8, frob2 x = rZero → x = rZero := by decide
    exact hInj _ hSq
  have hS6 : finSum (fun i => rPow (r i) 6) = rZero := by
    have hEq : finSum (fun i => rPow (r i) 6) = frob2 (finSum (fun i => rPow (r i) 3)) := by
      rw [hFrobFinSum]; apply finSum_congr; intro i
      have hx : ∀ x : GF8, rPow x 6 = frob2 (rPow x 3) := by decide
      exact hx (r i)
    rw [hEq, hS3]; decide
  -- Expand (r_i + lam)^7 = r_i^7 + lam^7 + ∑_{k=1}^6 lam^{7-k} r_i^k!
  unfold localPowerPhase vAdd
  have hBinom : ∀ x y : GF8,
      rPow (rAdd x y) 7 =
      rAdd (rPow x 7)
        (rAdd (rMul (rPow y 7) rOne)
          (rAdd (rMul (rPow y 6) (rPow x 1))
            (rAdd (rMul (rPow y 5) (rPow x 2))
              (rAdd (rMul (rPow y 4) (rPow x 3))
                (rAdd (rMul (rPow y 3) (rPow x 4))
                  (rAdd (rMul (rPow y 2) (rPow x 5))
                        (rMul (rPow y 1) (rPow x 6)))))))) := by decide
  have hOneMul : ∀ f : Fin n → GF8, finSum (fun i => rMul rOne (f i)) = finSum f := by
    intro f; apply finSum_congr; intro i; exact rOne_mul _
  rw [hOneMul, hOneMul]
  have hExp : (fun i => rPow (rAdd (r i) lam) 7) =
      fun i => rAdd (rPow (r i) 7)
        (rAdd (rMul (rPow lam 7) rOne)
          (rAdd (rMul (rPow lam 6) (rPow (r i) 1))
            (rAdd (rMul (rPow lam 5) (rPow (r i) 2))
              (rAdd (rMul (rPow lam 4) (rPow (r i) 3))
                (rAdd (rMul (rPow lam 3) (rPow (r i) 4))
                  (rAdd (rMul (rPow lam 2) (rPow (r i) 5))
                        (rMul (rPow lam 1) (rPow (r i) 6)))))))) := by
    funext i; exact hBinom (r i) lam
  rw [hExp]
  repeat rw [finSum_add]
  repeat rw [finSum_mul_left]
  rw [hEven, hS1, hS2, hS3, hS4, hS5, hS6]
  simp only [rMul_zero, rAdd_zero]

/-! ### REFUTATION #1: Concrete `[[12, 4, 2]]₈` Classically Schur-Saturated Non-Clifford Code -/

@[expose] public def f8_D_mat : Fin 5 → Fin 12 → GF8
  | 0, _ => 1
  | 1, j => #[3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2][j.val]!
  | 2, j => #[6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1][j.val]!
  | 3, j => #[3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6][j.val]!
  | 4, j => #[2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1][j.val]!

@[expose] public def f8_12_D : Subspace GF8 12 where
  mem x := ∃ c : Fin 5 → GF8, x = fun j => finSum (fun a : Fin 5 => rMul (c a) (f8_D_mat a j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun a => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun a => rAdd (c1 a) (c2 a), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro a; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun a => rMul s (c a), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro a; exact (rMul_assoc _ _ _).symm⟩

@[expose] public def f8_12_CX : Subspace GF8 12 where
  mem x := ∃ lam : GF8, x = fun _ => lam
  zero_mem := ⟨rZero, rfl⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨rAdd a b, by funext i; change rAdd _ _ = _; rw [ha, hb]⟩
  scale_mem := fun s _ ⟨a, ha⟩ => ⟨rMul s a, by funext i; change rMul _ _ = _; rw [ha]⟩

private def f8_pairs : Fin 12 → Fin 5 × Fin 5 := fun m =>
  (#[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
     ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
     ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩][m.val]!,
   #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
     ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
     ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩][m.val]!)

private def f8_Minv : Fin 12 → Fin 12 → GF8 := fun j m =>
  (#[#[1, 4, 6, 3, 2, 7, 7, 4, 3, 5, 5, 6],
     #[7, 3, 1, 1, 5, 3, 7, 3, 3, 0, 2, 6],
     #[4, 2, 1, 6, 3, 3, 6, 7, 6, 3, 6, 4],
     #[4, 1, 1, 0, 3, 1, 6, 3, 1, 3, 6, 1],
     #[1, 2, 4, 1, 2, 6, 7, 5, 4, 7, 4, 6],
     #[4, 2, 1, 2, 3, 3, 6, 6, 6, 3, 6, 2],
     #[6, 4, 4, 5, 7, 3, 7, 0, 4, 3, 3, 1],
     #[5, 5, 7, 0, 1, 6, 7, 7, 4, 2, 6, 6],
     #[4, 2, 2, 0, 3, 2, 7, 1, 3, 5, 7, 2],
     #[2, 5, 1, 4, 6, 1, 6, 2, 1, 3, 6, 7],
     #[7, 4, 7, 1, 5, 6, 7, 7, 3, 0, 0, 4],
     #[0, 6, 5, 7, 0, 3, 7, 3, 4, 6, 1, 7]][j.val]!)[m.val]!

private theorem f8_D_row_mem (a : Fin 5) : f8_12_D.mem (f8_D_mat a) := by
  refine ⟨basisVec a, ?_⟩
  funext j
  rw [finSum_single a]
  · simp [basisVec, rOne_mul]
  · intro b hb; simp [basisVec, hb, rZero_mul]

/-- Reusable finite linear-combination closure in `InSpan`. -/
public theorem inSpan_finSum {R : Type} [CRing R] {N k : Nat} {S : (Fin N → R) → Prop}
    (coeffs : Fin k → R) (vecs : Fin k → Fin N → R)
    (hMem : ∀ m : Fin k, InSpan S (vecs m)) :
    InSpan S (fun j => finSum (fun m : Fin k => rMul (coeffs m) (vecs m j))) := by
  induction k with
  | zero =>
    have hEq : (fun j : Fin N => finSum (fun m : Fin 0 => rMul (coeffs m) (vecs m j))) = vZero := rfl
    rw [hEq]; exact InSpan.zero
  | succ m ih =>
    have hSplit : (fun j : Fin N => finSum (fun t : Fin (m + 1) => rMul (coeffs t) (vecs t j))) =
        vAdd (vScale (coeffs 0) (vecs 0))
             (fun j => finSum (fun t : Fin m => rMul (coeffs t.succ) (vecs t.succ j))) := by
      funext j; rfl
    rw [hSplit]
    exact InSpan.add (InSpan.scale (coeffs 0) (hMem 0)) (ih (fun t => coeffs t.succ) (fun t => vecs t.succ) (fun t => hMem t.succ))

/-- **Theorem T3b (`gf8_classical_saturated_nonclifford_refutation` — REFUTATION #1)**:
Proves that the explicit `[[12, 4, 2]]₈` CSS code `f8_12_CX ⊆ f8_12_D` simultaneously satisfies:
1. **100% Classical Schur Saturation**: `D * D = 𝔽₈^{12}` (`σ₂ = 12/12 = 1`);
2. **Frobenius-Schur Unsaturation**: `D * D^{(2)} ≠ 𝔽₈^{12}`;
3. **Strict CSS Preservation**: `F(x) = ∑_{i=1}^{12} x_i^7` strictly preserves `C_X ⊆ D`;
4. **Genuine Logical Non-Cliffordness**: `F|_D` is strictly non-Clifford (`¬ IsDegLe2` on `D`,
   witnessed by `diff3 F D₁ (a•D₁) D₂ = 1 ≠ 0`). -/
public theorem t3b_gf8_classical_saturated_nonclifford_refutation :
    (∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem f8_12_D.mem w) ∧
    (¬ ∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem (frob2Img f8_12_D.mem) w) ∧
    StrictCSSPreserving f8_12_CX f8_12_D (localPowerPhase (fun _ => rOne) 7) ∧
    ¬ IsDegLe2 (R := GF8)
        (⟨vZero, f8_12_D.zero_mem⟩ : { x : Fin 12 → GF8 // f8_12_D.mem x })
        (fun a b => ⟨vAdd a.val b.val, f8_12_D.add_mem a.property b.property⟩)
        (fun a => localPowerPhase (fun _ => rOne) 7 a.val) := by
  have hBasisOrth : ∀ a b : Fin 5, dot (f8_D_mat a) (fun j => frob2 (f8_D_mat b j)) = rZero := by decide
  have hFrobSO : ∀ u v, f8_12_D.mem u → f8_12_D.mem v → dot u (fun j => frob2 (v j)) = rZero := by
    intro u v ⟨cu, huEq⟩ ⟨cv, hvEq⟩
    subst huEq; subst hvEq
    have hf2Sum : ∀ (f : Fin 5 → GF8), frob2 (finSum f) = finSum (fun b => frob2 (f b)) := by
      intro f
      have hf2Add : ∀ x y : GF8, frob2 (rAdd x y) = rAdd (frob2 x) (frob2 y) := by decide
      have hf2Zero : frob2 rZero = rZero := by decide
      simp only [finSum, hf2Add, hf2Zero]
    have hf2Mul : ∀ x y : GF8, frob2 (rMul x y) = rMul (frob2 x) (frob2 y) := by decide
    -- Bilinear expansion over a, b : Fin 5
    have hSwap : dot (fun j => finSum fun a : Fin 5 => rMul (cu a) (f8_D_mat a j))
                     (fun j => frob2 (finSum fun b : Fin 5 => rMul (cv b) (f8_D_mat b j))) =
        finSum (fun a : Fin 5 => rMul (cu a) (finSum (fun b : Fin 5 =>
          rMul (frob2 (cv b)) (dot (f8_D_mat a) (fun j => frob2 (f8_D_mat b j)))))) := by
      unfold dot
      -- Expand inside `finSum j` and exchange sums using finite 5-term expansion
      have hSite : ∀ j : Fin 12,
          rMul (finSum fun a : Fin 5 => rMul (cu a) (f8_D_mat a j))
               (frob2 (finSum fun b : Fin 5 => rMul (cv b) (f8_D_mat b j))) =
          finSum (fun a : Fin 5 => rMul (cu a) (finSum (fun b : Fin 5 =>
            rMul (frob2 (cv b)) (rMul (f8_D_mat a j) (frob2 (f8_D_mat b j)))))) := by
        intro j
        rw [hf2Sum]
        have hMul5L : ∀ (g : Fin 5 → GF8) (y : GF8), rMul (finSum g) y = finSum (fun a => rMul (g a) y) := by
          intro g y; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro a; exact rMul_comm _ _
        rw [hMul5L]
        apply finSum_congr; intro a
        rw [rMul_assoc, ← finSum_mul_left]
        congr 1; apply finSum_congr; intro b
        rw [hf2Mul, ← rMul_assoc, rMul_comm (f8_D_mat a j) (frob2 (cv b)), rMul_assoc]
      rw [finSum_congr hSite, finSum_comm]
      apply finSum_congr; intro a
      rw [finSum_mul_left, finSum_comm]
      congr 1; apply finSum_congr; intro b
      rw [finSum_mul_left]
    rw [hSwap]
    apply finSum_eq_zero; intro a
    rw [finSum_eq_zero _ (fun b => by rw [hBasisOrth a b, rMul_zero]), rMul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Classical Schur saturation via explicit 12×12 inverse matrix `f8_Minv`!
    apply inSpan_all_of_basis
    intro j
    have hInvEq : ∀ i : Fin 12,
        finSum (fun m : Fin 12 => rMul (f8_Minv j m) (schur (f8_D_mat (f8_pairs m).1) (f8_D_mat (f8_pairs m).2) i)) =
        basisVec j i := by
      revert j; decide
    have hFunEq : basisVec j = fun i =>
        finSum (fun m : Fin 12 => rMul (f8_Minv j m) (schur (f8_D_mat (f8_pairs m).1) (f8_D_mat (f8_pairs m).2) i)) := by
      funext i; exact (hInvEq i).symm
    rw [hFunEq]
    exact inSpan_finSum (f8_Minv j) (fun m => schur (f8_D_mat (f8_pairs m).1) (f8_D_mat (f8_pairs m).2))
      (fun m => InSpan.base ⟨_, _, f8_D_row_mem (f8_pairs m).1, f8_D_row_mem (f8_pairs m).2, rfl⟩)
  · -- (2) Frobenius-Schur unsaturation: `allOnes` is orthogonal to `D * D^{(2)}`!
    intro hFull
    have hAll : ∀ w, InSchurProd f8_12_D.mem (frob2Img f8_12_D.mem) w → dot (fun _ => rOne) w = rZero := by
      intro w hw
      induction hw with
      | zero => exact finSum_eq_zero _ (fun _ => rMul_zero _)
      | base h =>
        obtain ⟨u, v', hu, ⟨v, hv, rfl⟩, rfl⟩ := h
        have hEq : dot (fun _ => rOne) (schur u (fun i => frob2 (v i))) = dot u (fun i => frob2 (v i)) := by
          unfold dot schur; apply finSum_congr; intro i; exact rOne_mul _
        rw [hEq]; exact hFrobSO u v hu hv
      | add _ _ ih1 ih2 => rw [dot_add_right, ih1, ih2, rAdd_zero]
      | scale s _ ih => rw [dot_symm, dot_scale_left, dot_symm, ih, rMul_zero]
    have hContra := hAll (basisVec 0) (hFull (basisVec 0))
    have hVal : dot (fun _ : Fin 12 => (rOne : GF8)) (basisVec 0) = rOne := by decide
    rw [hVal] at hContra
    exact CField.one_ne_zero hContra
  · -- (3) Strict CSS preservation via universal Frobenius-SO theorem!
    have hOneMem : f8_12_D.mem (fun _ => rOne) := f8_D_row_mem 0
    have hEven : finSum (fun _ : Fin 12 => (rOne : GF8)) = rZero := by decide
    exact gf8_frob_so_pow7_css_preserving hEven hOneMem hFrobSO
  · -- (4) Genuine non-Cliffordness: `diff3 F D₁ (2•D₁) D₂ = 1 ≠ 0`!
    let u : { x : Fin 12 → GF8 // f8_12_D.mem x } := ⟨f8_D_mat 1, f8_D_row_mem 1⟩
    let v : { x : Fin 12 → GF8 // f8_12_D.mem x } := ⟨vScale ⟨2, by decide⟩ (f8_D_mat 1), f8_12_D.scale_mem _ (f8_D_row_mem 1)⟩
    let w : { x : Fin 12 → GF8 // f8_12_D.mem x } := ⟨f8_D_mat 2, f8_D_row_mem 2⟩
    apply not_degLe2_of_diff3_ne_zero (u := u) (v := v) (w := w)
    decide

/-! ### Reverse Separation over `𝔽₈`: Cyclic Length-7 Code (`D * D ≠ 𝔽₈^7`, `D * D^{(2)} = 𝔽₈^7`) -/

@[expose] public def f8_cyc7_gen (k : Fin 3) (j : Fin 7) : GF8 :=
  rPow ⟨2, by decide⟩ ((k.val * j.val) % 7)

@[expose] public def f8_cyc7_D : Subspace GF8 7 where
  mem x := ∃ c : Fin 3 → GF8, x = fun j => finSum (fun k : Fin 3 => rMul (c k) (f8_cyc7_gen k j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun k => rAdd (c1 k) (c2 k), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro k; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun k => rMul s (c k), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro k; exact (rMul_assoc _ _ _).symm⟩

@[expose] public def f8_cyc7_CX : Subspace GF8 7 where
  mem x := ∃ lam : GF8, x = fun _ => lam
  zero_mem := ⟨rZero, rfl⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨rAdd a b, by funext i; change rAdd _ _ = _; rw [ha, hb]⟩
  scale_mem := fun s _ ⟨a, ha⟩ => ⟨rMul s a, by funext i; change rMul _ _ = _; rw [ha]⟩

private def f8_cyc7_pairs : Fin 7 → Fin 3 × Fin 3 := fun m =>
  (#[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩][m.val]!,
   #[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
     ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩][m.val]!)

private def f8_cyc7_Minv : Fin 7 → Fin 7 → GF8 := fun j m =>
  (#[#[1, 1, 1, 1, 1, 1, 1],
     #[1, 5, 7, 6, 3, 4, 2],
     #[1, 7, 3, 2, 5, 6, 4],
     #[1, 6, 2, 7, 4, 5, 3],
     #[1, 3, 5, 4, 7, 2, 6],
     #[1, 4, 6, 5, 2, 3, 7],
     #[1, 2, 4, 3, 6, 7, 5]][j.val]!)[m.val]!

private theorem f8_cyc7_row_mem (k : Fin 3) : f8_cyc7_D.mem (f8_cyc7_gen k) := by
  refine ⟨basisVec k, ?_⟩
  funext j
  rw [finSum_single k]
  · simp [basisVec, rOne_mul]
  · intro b hb; simp [basisVec, hb, rZero_mul]

/-- **Theorem T3c (`gf8_reverse_separation_cyc7`)**:
The cyclic length-7 code over `𝔽₈` (`S_D = {0,1,2}`, `S_X = {0}`) is classically Schur-UNSATURATED
(`D * D ≠ 𝔽₈^7`), YET Frobenius-Schur SATURATED (`D * D^{(2)} = 𝔽₈^7`), hence EVERY strictly
CSS-preserving local-diagonal gate on it is strictly Clifford (`IsDegLe2`) by `t3a`. -/
public theorem t3c_gf8_reverse_separation_cyc7 :
    (¬ ∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem f8_cyc7_D.mem w) ∧
    (∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w) ∧
    (∀ α : Fin 7 → Fin 8 → GF8,
      StrictCSSPreserving f8_cyc7_CX f8_cyc7_D (localPolyPhase8 α) →
      IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α)) := by
  have hFrobSat : ∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w := by
    apply inSpan_all_of_basis
    intro j
    have hInvEq : ∀ i : Fin 7,
        finSum (fun m : Fin 7 => rMul (f8_cyc7_Minv j m)
          (schur (f8_cyc7_gen (f8_cyc7_pairs m).1) (fun t => frob2 (f8_cyc7_gen (f8_cyc7_pairs m).2 t)) i)) =
        basisVec j i := by
      revert j; decide
    have hFunEq : basisVec j = fun i =>
        finSum (fun m : Fin 7 => rMul (f8_cyc7_Minv j m)
          (schur (f8_cyc7_gen (f8_cyc7_pairs m).1) (fun t => frob2 (f8_cyc7_gen (f8_cyc7_pairs m).2 t)) i)) := by
      funext i; exact (hInvEq i).symm
    rw [hFunEq]
    exact inSpan_finSum (f8_cyc7_Minv j)
      (fun m => schur (f8_cyc7_gen (f8_cyc7_pairs m).1) (fun t => frob2 (f8_cyc7_gen (f8_cyc7_pairs m).2 t)))
      (fun m => InSpan.base ⟨_, _, f8_cyc7_row_mem (f8_cyc7_pairs m).1,
        ⟨_, f8_cyc7_row_mem (f8_cyc7_pairs m).2, rfl⟩, rfl⟩)
  refine ⟨?_, hFrobSat, ?_⟩
  · -- Classically unsaturated: `w_j = a^{2j}` is orthogonal to `a^{(k1+k2)j}` for all `k1, k2 ∈ {0,1,2}`!
    let w : Fin 7 → GF8 := fun j => rPow ⟨2, by decide⟩ ((2 * j.val) % 7)
    apply Pillar1.not_schur_saturated_of_orth_witness w ⟨0, by decide⟩ (by decide)
    intro u v ⟨cu, huEq⟩ ⟨cv, hvEq⟩
    subst huEq; subst hvEq
    have hGenOrth : ∀ a b : Fin 3, dot w (schur (f8_cyc7_gen a) (f8_cyc7_gen b)) = rZero := by decide
    have hExpand : dot w (schur (fun j => finSum fun a : Fin 3 => rMul (cu a) (f8_cyc7_gen a j))
                                (fun j => finSum fun b : Fin 3 => rMul (cv b) (f8_cyc7_gen b j))) =
        finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
          rMul (cv b) (dot w (schur (f8_cyc7_gen a) (f8_cyc7_gen b)))))) := by
      unfold dot schur
      have hSite : ∀ j : Fin 7,
          rMul (w j) (rMul (finSum fun a : Fin 3 => rMul (cu a) (f8_cyc7_gen a j))
                           (finSum fun b : Fin 3 => rMul (cv b) (f8_cyc7_gen b j))) =
          finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
            rMul (cv b) (rMul (w j) (rMul (f8_cyc7_gen a j) (f8_cyc7_gen b j)))))) := by
        intro j
        have hMulL : ∀ (g : Fin 3 → GF8) (y : GF8), rMul (finSum g) y = finSum (fun a => rMul (g a) y) := by
          intro g y; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro a; exact rMul_comm _ _
        have h4 : ∀ p q r s : GF8, rMul (rMul p q) (rMul r s) = rMul r (rMul q (rMul p s)) := by
          intro p q r s
          rw [rMul_comm p q, rMul_assoc q p, ← rMul_assoc p r, rMul_comm p r, rMul_assoc r p,
              ← rMul_assoc q r, rMul_comm q r, rMul_assoc]
        rw [hMulL, ← finSum_mul_left]
        apply finSum_congr; intro a
        rw [← rMul_assoc, rMul_comm (w j) (rMul (cu a) (f8_cyc7_gen a j)), rMul_assoc (cu a), rMul_assoc (cu a),
            ← finSum_mul_left]
        apply congrArg (rMul (cu a)); apply finSum_congr; intro b
        exact h4 (f8_cyc7_gen a j) (w j) (cv b) (f8_cyc7_gen b j)
      rw [finSum_congr hSite, finSum_comm]
      apply finSum_congr; intro a
      rw [finSum_mul_left, finSum_comm]; apply congrArg (rMul (cu a)); apply finSum_congr; intro b
      rw [finSum_mul_left]
    rw [hExpand]
    apply finSum_eq_zero; intro a
    rw [finSum_eq_zero _ (fun b => by rw [hGenOrth a b, rMul_zero]), rMul_zero]
  · intro α hPres
    have hSupp : ∀ j : Fin 7, ∃ c, f8_cyc7_CX.mem c ∧ c j ≠ rZero :=
      fun _ => ⟨fun _ => rOne, ⟨rOne, rfl⟩, CField.one_ne_zero⟩
    exact (t3a_gf8_frobenius_schur_ceiling hSupp hFrobSat α hPres).2

/-! ### Characteristic-3 Disjunction Theorem & Two-Way Separation over `𝔽₉ = 𝔽₃[i]/(i² + 1)` -/

/-- Elements of `𝔽₉ = 𝔽₃[i]/(i² + 1)` encoded as `a + 3*b ∈ Fin 9` (`i = 3`). -/
public abbrev GF9 : Type := Fin 9

public theorem mod3_pair_lt (a b : Nat) : a % 3 + 3 * (b % 3) < 9 :=
  Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a (by decide))
    (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ (Nat.mod_lt b (by decide))))

@[expose] public def gf9Add (x y : GF9) : GF9 :=
  ⟨((x.val % 3 + y.val % 3) % 3) + 3 * ((x.val / 3 + y.val / 3) % 3), mod3_pair_lt _ _⟩

@[expose] public def gf9Neg (x : GF9) : GF9 :=
  ⟨((3 - x.val % 3) % 3) + 3 * ((3 - x.val / 3) % 3), mod3_pair_lt _ _⟩

@[expose] public def gf9Mul (x y : GF9) : GF9 :=
  let a1 := x.val % 3; let b1 := x.val / 3
  let a2 := y.val % 3; let b2 := y.val / 3
  ⟨((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3), mod3_pair_lt _ _⟩

@[expose] public def gf9Inv (x : GF9) : GF9 :=
  match x.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨7, by decide⟩
  | _ => ⟨0, by decide⟩

public instance instCFieldGF9 : CField GF9 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := gf9Add
  neg := gf9Neg
  mul := gf9Mul
  inv := gf9Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

/-- Frobenius automorphism `x ↦ x³` on `𝔽₉`. -/
@[expose] public def frob3 (x : GF9) : GF9 := rPow x 3

/-- Vector Frobenius image `D^{(3)} = { v^{(3)} | v ∈ D }` over `𝔽₉`. -/
@[expose] public def frob3Img {n : Nat} (D : (Fin n → GF9) → Prop) : (Fin n → GF9) → Prop :=
  fun w => ∃ v, D v ∧ w = fun i => frob3 (v i)

/-- General site-wise local-diagonal phase polynomial over `𝔽₉`: `F(x) = ∑_i ∑_{k=0}^8 α_{i,k} x_i^k`. -/
@[expose] public def localPolyPhase9 {n : Nat} (α : Fin n → Fin 9 → GF9) (x : Fin n → GF9) : GF9 :=
  finSum (fun i : Fin n => finSum (fun k : Fin 9 => rMul (α i k) (rPow (x i) k.val)))

/-- Concrete `[[6, 3]]₉` Hermitian-SO witness (`D * D = 𝔽₉^6`, `D * D^{(3)} ≠ 𝔽₉^6`). -/
@[expose] public def f9_D6_mat : Fin 3 → Fin 6 → GF9
  | 0, j => #[1, 0, 0, 1, 4, 7][j.val]!
  | 1, j => #[0, 1, 0, 7, 8, 1][j.val]!
  | 2, j => #[0, 0, 1, 5, 6, 7][j.val]!

@[expose] public def f9_D6 : Subspace GF9 6 where
  mem x := ∃ c : Fin 3 → GF9, x = fun j => finSum (fun a : Fin 3 => rMul (c a) (f9_D6_mat a j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun a => rAdd (c1 a) (c2 a), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro a; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun a => rMul s (c a), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro a; exact (rMul_assoc _ _ _).symm⟩

private def f9_D6_pairs : Fin 6 → Fin 3 × Fin 3 := fun m =>
  (#[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩][m.val]!,
   #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩][m.val]!)

private def f9_D6_Minv : Fin 6 → Fin 6 → GF9 := fun j m =>
  (#[#[1, 6, 3, 0, 4, 0],
     #[0, 6, 8, 1, 6, 0],
     #[0, 4, 3, 0, 6, 1],
     #[0, 5, 7, 0, 4, 0],
     #[0, 8, 5, 0, 7, 0],
     #[0, 5, 8, 0, 5, 0]][j.val]!)[m.val]!

/-- Concrete cyclic length-8 code over `𝔽₉` (`g = 4 = 1 + i`, `D * D ≠ 𝔽₉^8`, `D * D^{(3)} = 𝔽₉^8`). -/
@[expose] public def f9_cyc8_gen (k : Fin 3) (j : Fin 8) : GF9 :=
  rPow ⟨4, by decide⟩ ((k.val * j.val) % 8)

@[expose] public def f9_cyc8_D : Subspace GF9 8 where
  mem x := ∃ c : Fin 3 → GF9, x = fun j => finSum (fun k : Fin 3 => rMul (c k) (f9_cyc8_gen k j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun k => rAdd (c1 k) (c2 k), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro k; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun k => rMul s (c k), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro k; exact (rMul_assoc _ _ _).symm⟩

private def f9_cyc8_pairs : Fin 8 → Fin 3 × Fin 3 := fun m =>
  (#[⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
     ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩][m.val]!,
   #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩,
     ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩][m.val]!)

private def f9_cyc8_Minv : Fin 8 → Fin 8 → GF9 := fun j m =>
  (#[#[2, 2, 2, 2, 2, 2, 2, 2],
     #[2, 4, 3, 7, 1, 8, 6, 5],
     #[2, 3, 1, 6, 2, 3, 1, 6],
     #[2, 7, 6, 4, 1, 5, 3, 8],
     #[2, 1, 2, 1, 2, 1, 2, 1],
     #[2, 8, 3, 5, 1, 4, 6, 7],
     #[2, 6, 1, 3, 2, 6, 1, 3],
     #[2, 5, 6, 8, 1, 7, 3, 4]][j.val]!)[m.val]!

private def gf9Extract (p : Nat) (f : GF9 → GF9) : GF9 :=
  finSum (fun t : Fin 8 =>
    let lam : GF9 := ⟨t.val + 1, by omega⟩
    rMul (rPow lam p) (f lam))

private theorem gf9Extract_add (p : Nat) (f g : GF9 → GF9) :
    gf9Extract p (fun lam => rAdd (f lam) (g lam)) = rAdd (gf9Extract p f) (gf9Extract p g) := by
  unfold gf9Extract; rw [← finSum_add]
  apply finSum_congr; intro t; exact rLeft_distrib _ _ _

private theorem gf9Extract_mul_const (p : Nat) (a : GF9) (f : GF9 → GF9) :
    gf9Extract p (fun lam => rMul a (f lam)) = rMul a (gf9Extract p f) := by
  unfold gf9Extract; rw [← finSum_mul_left]
  apply finSum_congr; intro t; rw [← rMul_assoc, rMul_comm (rPow _ p) a, rMul_assoc]

private theorem gf9Extract_finSum {m : Nat} (p : Nat) (F : Fin m → GF9 → GF9) :
    gf9Extract p (fun lam => finSum (fun i => F i lam)) = finSum (fun i => gf9Extract p (F i)) := by
  induction m with
  | zero => unfold gf9Extract; apply finSum_eq_zero; intro t; exact rMul_zero _
  | succ k ih =>
    have hEq : (fun lam => finSum (fun i : Fin (k + 1) => F i lam)) =
        (fun lam => rAdd (F 0 lam) (finSum (fun i : Fin k => F i.succ lam))) := by funext lam; rfl
    rw [hEq, gf9Extract_add, ih]; rfl

/-- Fast 729-case closed forms for `gf9Extract` (`p ∈ {2, 4, 5, 7}`) on `(r + λ c)^k - r^k`! -/
private theorem gf9_phi_eval_2 (k : Fin 9) (c r : GF9) :
    gf9Extract 2 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val)) =
      if k.val = 6 then rMul ⟨2, by decide⟩ (rPow c 6)
      else if k.val = 7 then rMul ⟨2, by decide⟩ (rMul (rPow c 6) r)
      else if k.val = 8 then rMul ⟨2, by decide⟩ (rMul (rPow c 6) (rPow r 2))
      else rZero := by revert k c r; decide

private theorem gf9_phi_eval_4 (k : Fin 9) (c r : GF9) :
    gf9Extract 4 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val)) =
      if k.val = 4 then rMul ⟨2, by decide⟩ (rPow c 4)
      else if k.val = 5 then rMul (rPow c 4) r
      else if k.val = 7 then rMul (rPow c 4) (rPow r 3)
      else if k.val = 8 then rMul ⟨2, by decide⟩ (rMul (rPow c 4) (rPow r 4))
      else rZero := by revert k c r; decide

private theorem gf9_phi_eval_5 (k : Fin 9) (c r : GF9) :
    gf9Extract 5 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val)) =
      if k.val = 3 then rMul ⟨2, by decide⟩ (rPow c 3)
      else if k.val = 4 then rMul ⟨2, by decide⟩ (rMul (rPow c 3) r)
      else if k.val = 5 then rMul ⟨2, by decide⟩ (rMul (rPow c 3) (rPow r 2))
      else if k.val = 6 then rMul (rPow c 3) (rPow r 3)
      else if k.val = 7 then rMul (rPow c 3) (rPow r 4)
      else if k.val = 8 then rMul (rPow c 3) (rPow r 5)
      else rZero := by revert k c r; decide

private theorem gf9_phi_eval_7 (k : Fin 9) (c r : GF9) :
    gf9Extract 7 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val)) =
      if k.val = 1 then rMul ⟨2, by decide⟩ c
      else if k.val = 2 then rMul c r
      else if k.val = 4 then rMul ⟨2, by decide⟩ (rMul c (rPow r 3))
      else if k.val = 5 then rMul c (rPow r 4)
      else if k.val = 7 then rMul ⟨2, by decide⟩ (rMul c (rPow r 6))
      else if k.val = 8 then rMul c (rPow r 7)
      else rZero := by revert k c r; decide

private theorem gf9_fac4 (a x1 x2 x3 x4 : GF9) :
    rSub (rAdd (rMul a x1) (rMul a x2)) (rAdd (rMul a x3) (rMul a x4)) =
    rMul a (rSub (rAdd x1 x2) (rAdd x3 x4)) := by
  rw [← rLeft_distrib a x1 x2, ← rLeft_distrib a x3 x4, ← rMul_rSub]

private theorem gf9_facFrob (a x1 x2 x3 x4 y1 y2 y3 y4 : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    rAdd (rMul i9 (rSub (rAdd (rMul a x1) (rMul a x2)) (rAdd (rMul a x3) (rMul a x4))))
         (rSub (rAdd (rMul a y1) (rMul a y2)) (rAdd (rMul a y3) (rMul a y4))) =
    rMul a (rAdd (rMul i9 (rSub (rAdd x1 x2) (rAdd x3 x4))) (rSub (rAdd y1 y2) (rAdd y3 y4))) := by
  dsimp only
  rw [gf9_fac4 a x1 x2 x3 x4, gf9_fac4 a y1 y2 y3 y4,
      ← rMul_assoc ⟨3, by decide⟩ a, rMul_comm ⟨3, by decide⟩ a, rMul_assoc a, ← rLeft_distrib a]

private theorem gf9_facSym (a d1 d2 d3 d4 : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    rAdd (rMul i9 (rAdd (rMul a d1) (rMul a d2))) (rAdd (rMul a d3) (rMul a d4)) =
    rMul a (rAdd (rMul i9 (rAdd d1 d2)) (rAdd d3 d4)) := by
  dsimp only
  rw [← rLeft_distrib a d1 d2, ← rLeft_distrib a d3 d4,
      ← rMul_assoc ⟨3, by decide⟩ a, rMul_comm ⟨3, by decide⟩ a, rMul_assoc a, ← rLeft_distrib a]

private theorem gf9_extract_k8_classical (k : Fin 9) (c u v : GF9) :
    let phi := fun r => gf9Extract 2 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    rSub (rAdd (phi (rAdd u v)) (phi rZero)) (rAdd (phi u) (phi v)) =
      if k.val = 8 then rMul ⟨1, by decide⟩ (rMul (rPow c 6) (rMul u v)) else rZero := by
  dsimp only; simp only [gf9_phi_eval_2]
  match k with
  | ⟨8, _⟩ =>
    simp only [↓reduceIte, show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 6)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 6))]
    have h2 : ∀ x y : GF9, rSub (rAdd (rPow (rAdd x y) 2) (rPow rZero 2)) (rAdd (rPow x 2) (rPow y 2)) =
        rMul ⟨2, by decide⟩ (rMul x y) := by decide
    rw [h2 u v, show (⟨1, by decide⟩ : GF9) = rOne from rfl, rOne_mul, ← rMul_assoc,
        rMul_comm (rMul (⟨2, by decide⟩ : GF9) (rPow c 6)) (⟨2, by decide⟩ : GF9),
        ← rMul_assoc (⟨2, by decide⟩ : GF9) (⟨2, by decide⟩ : GF9),
        show rMul (⟨2, by decide⟩ : GF9) ⟨2, by decide⟩ = rOne by decide, rOne_mul]
  | ⟨7, _⟩ =>
    simp only [↓reduceIte, show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 8 by decide]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 6)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 6))]
    have h1 : ∀ x y : GF9, rSub (rAdd (rAdd x y) rZero) (rAdd x y) = rZero := by decide
    rw [h1 u v, rMul_zero]
  | ⟨6, _⟩ => simp only [↓reduceIte, show (6 : Nat) ≠ 8 by decide]; exact rSub_self _
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [rAdd_zero, rSub_self]

private theorem gf9_extract_k5_classical (k : Fin 9) (hk : k.val ≠ 8) (c u v : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    let phi := fun r => gf9Extract 5 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rSub (rAdd (phi (rAdd x y)) (phi rZero)) (rAdd (phi x) (phi y))
    rSub (d2 u v) (d2 (rMul i9 u) (rMul i9 v)) =
      if k.val = 5 then rMul ⟨2, by decide⟩ (rMul (rPow c 3) (rMul u v)) else rZero := by
  dsimp only; simp only [gf9_phi_eval_5]
  match k with
  | ⟨8, _⟩ => exact absurd rfl hk
  | ⟨7, _⟩ =>
    simp only [show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
               show (7 : Nat) ≠ 6 by decide, ↓reduceIte]
    rw [gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), ← rMul_rSub]
    have h7 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 4) (rPow rZero 4)) (rAdd (rPow x 4) (rPow y 4)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 4) (rPow rZero 4))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 4) (rPow (rMul ⟨3, by decide⟩ y) 4))) = rZero := by decide
    rw [h7 u v, rMul_zero]
  | ⟨6, _⟩ =>
    simp only [show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide, ↓reduceIte]
    rw [gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), ← rMul_rSub]
    have h6 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 3) (rPow rZero 3)) (rAdd (rPow x 3) (rPow y 3)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 3) (rPow rZero 3))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 3) (rPow (rMul ⟨3, by decide⟩ y) 3))) = rZero := by decide
    rw [h6 u v, rMul_zero]
  | ⟨5, _⟩ =>
    simp only [show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 3)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), ← rMul_rSub]
    have h5 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 2) (rPow rZero 2)) (rAdd (rPow x 2) (rPow y 2)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 2) (rPow rZero 2))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 2) (rPow (rMul ⟨3, by decide⟩ y) 2))) =
        rMul ⟨1, by decide⟩ (rMul x y) := by decide
    rw [h5 u v, show (⟨1, by decide⟩ : GF9) = rOne from rfl, rOne_mul, rMul_assoc]
  | ⟨4, _⟩ =>
    simp only [show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 3)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), ← rMul_rSub]
    have h4 : ∀ x y : GF9, rSub (rSub (rAdd (rAdd x y) rZero) (rAdd x y))
        (rSub (rAdd (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) rZero)
              (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y))) = rZero := by decide
    rw [h4 u v, rMul_zero]
  | ⟨3, _⟩ => simp [rSub_self]
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [rAdd_zero, rSub_self]

private theorem gf9_extract_k7_classical (k : Fin 9) (hk : k.val ≠ 8) (c u v : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    let phi := fun r => gf9Extract 7 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rSub (rAdd (phi (rAdd x y)) (phi rZero)) (rAdd (phi x) (phi y))
    rSub (d2 u v) (d2 (rMul i9 u) (rMul i9 v)) =
      if k.val = 7 then rMul ⟨2, by decide⟩ (rMul c (rMul (frob3 u) (frob3 v))) else rZero := by
  dsimp only; simp only [gf9_phi_eval_7]
  match k with
  | ⟨8, _⟩ => exact absurd rfl hk
  | ⟨7, _⟩ =>
    simp only [show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 4 by decide,
               show (7 : Nat) ≠ 5 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) c]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), ← rMul_rSub]
    have h7 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 6) (rPow rZero 6)) (rAdd (rPow x 6) (rPow y 6)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 6) (rPow rZero 6))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 6) (rPow (rMul ⟨3, by decide⟩ y) 6))) =
        rMul ⟨1, by decide⟩ (rMul (frob3 x) (frob3 y)) := by decide
    rw [h7 u v, show (⟨1, by decide⟩ : GF9) = rOne from rfl, rOne_mul, rMul_assoc]
  | ⟨5, _⟩ =>
    simp only [show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 4 by decide,
               show (5 : Nat) ≠ 7 by decide, ↓reduceIte]
    rw [gf9_fac4 c, gf9_fac4 c, ← rMul_rSub]
    have h5 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 4) (rPow rZero 4)) (rAdd (rPow x 4) (rPow y 4)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 4) (rPow rZero 4))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 4) (rPow (rMul ⟨3, by decide⟩ y) 4))) = rZero := by decide
    rw [h5 u v, rMul_zero]
  | ⟨4, _⟩ =>
    simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) c]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), ← rMul_rSub]
    have h4 : ∀ x y : GF9,
        rSub (rSub (rAdd (rPow (rAdd x y) 3) (rPow rZero 3)) (rAdd (rPow x 3) (rPow y 3)))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) 3) (rPow rZero 3))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 3) (rPow (rMul ⟨3, by decide⟩ y) 3))) = rZero := by decide
    rw [h4 u v, rMul_zero]
  | ⟨2, _⟩ =>
    simp only [show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 7 by decide, ↓reduceIte]
    rw [gf9_fac4 c, gf9_fac4 c, ← rMul_rSub]
    have h2 : ∀ x y : GF9, rSub (rSub (rAdd (rAdd x y) rZero) (rAdd x y))
        (rSub (rAdd (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y)) rZero)
              (rAdd (rMul ⟨3, by decide⟩ x) (rMul ⟨3, by decide⟩ y))) = rZero := by decide
    rw [h2 u v, rMul_zero]
  | ⟨1, _⟩ => simp [rSub_self]
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨6, _⟩ => simp [rAdd_zero, rSub_self]

private theorem gf9_extract_k8_frob (k : Fin 9) (c u v : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    let phi := fun r => gf9Extract 4 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rSub (rAdd (phi (rAdd x y)) (phi rZero)) (rAdd (phi x) (phi y))
    rAdd (rMul i9 (d2 u v)) (d2 (rMul i9 u) v) =
      if k.val = 8 then rMul ⟨3, by decide⟩ (rMul (rPow c 4) (rMul u (frob3 v))) else rZero := by
  dsimp only; simp only [gf9_phi_eval_4]
  match k with
  | ⟨8, _⟩ =>
    simp only [show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 4)]
    rw [gf9_facFrob (rMul (⟨2, by decide⟩ : GF9) (rPow c 4))]
    have h8 : ∀ x y : GF9,
        rAdd (rMul ⟨3, by decide⟩ (rSub (rAdd (rPow (rAdd x y) 4) (rPow rZero 4)) (rAdd (rPow x 4) (rPow y 4))))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) y) 4) (rPow rZero 4))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 4) (rPow y 4))) =
        rMul ⟨6, by decide⟩ (rMul x (frob3 y)) := by decide
    rw [h8 u v, ← rMul_assoc, rMul_comm (rMul (⟨2, by decide⟩ : GF9) (rPow c 4)) (⟨6, by decide⟩ : GF9),
        ← rMul_assoc (⟨6, by decide⟩ : GF9) (⟨2, by decide⟩ : GF9),
        show rMul (⟨6, by decide⟩ : GF9) ⟨2, by decide⟩ = ⟨3, by decide⟩ by decide, rMul_assoc]
  | ⟨7, _⟩ =>
    simp only [show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 8 by decide, ↓reduceIte]
    rw [gf9_facFrob (rPow c 4)]
    have h7 : ∀ x y : GF9,
        rAdd (rMul ⟨3, by decide⟩ (rSub (rAdd (rPow (rAdd x y) 3) (rPow rZero 3)) (rAdd (rPow x 3) (rPow y 3))))
             (rSub (rAdd (rPow (rAdd (rMul ⟨3, by decide⟩ x) y) 3) (rPow rZero 3))
                   (rAdd (rPow (rMul ⟨3, by decide⟩ x) 3) (rPow y 3))) = rZero := by decide
    rw [h7 u v, rMul_zero]
  | ⟨5, _⟩ =>
    simp only [show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 8 by decide, ↓reduceIte]
    rw [gf9_facFrob (rPow c 4)]
    have h5 : ∀ x y : GF9,
        rAdd (rMul ⟨3, by decide⟩ (rSub (rAdd (rAdd x y) rZero) (rAdd x y)))
             (rSub (rAdd (rAdd (rMul ⟨3, by decide⟩ x) y) rZero) (rAdd (rMul ⟨3, by decide⟩ x) y)) = rZero := by decide
    rw [h5 u v, rMul_zero]
  | ⟨4, _⟩ => simp [rSub_self, rMul_zero, rAdd_zero]
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨6, _⟩ => simp [rAdd_zero, rSub_self, rMul_zero]

private theorem gf9_extract_k7_frob (k : Fin 9) (hk : k.val ≠ 8) (c u v : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    let phi := fun r => gf9Extract 5 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rSub (rAdd (phi (rAdd x y)) (phi rZero)) (rAdd (phi x) (phi y))
    let sym := fun x y => rAdd (d2 x y) (d2 (rMul i9 x) (rMul i9 y))
    rAdd (rMul i9 (sym u v)) (sym (rMul i9 u) v) =
      if k.val = 7 then rMul ⟨3, by decide⟩ (rMul (rPow c 3) (rMul u (frob3 v))) else rZero := by
  dsimp only; simp only [gf9_phi_eval_5]
  match k with
  | ⟨8, _⟩ => exact absurd rfl hk
  | ⟨7, _⟩ =>
    simp only [show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
               show (7 : Nat) ≠ 6 by decide, ↓reduceIte]
    rw [gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_facSym (rPow c 3)]
    have h7 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 4
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) =
        rMul ⟨3, by decide⟩ (rMul x (frob3 y)) := by decide
    rw [h7 u v, ← rMul_assoc, rMul_comm (rPow c 3) (⟨3, by decide⟩ : GF9), rMul_assoc]
  | ⟨6, _⟩ =>
    simp only [show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
               show (6 : Nat) ≠ 7 by decide, ↓reduceIte]
    rw [gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_fac4 (rPow c 3), gf9_facSym (rPow c 3)]
    have h6 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 3
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h6 u v, rMul_zero]
  | ⟨5, _⟩ =>
    simp only [show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 7 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 3)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)),
        gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)),
        gf9_facSym (rMul (⟨2, by decide⟩ : GF9) (rPow c 3))]
    have h5 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 2
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h5 u v, rMul_zero]
  | ⟨4, _⟩ =>
    simp only [show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) (rPow c 3)]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)),
        gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) (rPow c 3)),
        gf9_facSym (rMul (⟨2, by decide⟩ : GF9) (rPow c 3))]
    have h4 : ∀ x y : GF9,
        let d2 := fun p q : GF9 => rSub (rAdd (rAdd p q) rZero) (rAdd p q)
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h4 u v, rMul_zero]
  | ⟨3, _⟩ => simp [rSub_self, rAdd_zero, rMul_zero]
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [rAdd_zero, rSub_self, rMul_zero]

private theorem gf9_extract_k5_frob (k : Fin 9) (hk : k.val ≠ 8) (c u v : GF9) :
    let i9 : GF9 := ⟨3, by decide⟩
    let phi := fun r => gf9Extract 7 (fun lam => rSub (rPow (rAdd r (rMul lam c)) k.val) (rPow r k.val))
    let d2 := fun x y => rSub (rAdd (phi (rAdd x y)) (phi rZero)) (rAdd (phi x) (phi y))
    let sym := fun x y => rAdd (d2 x y) (d2 (rMul i9 x) (rMul i9 y))
    rAdd (rMul i9 (sym u v)) (sym (rMul i9 u) v) =
      if k.val = 5 then rMul ⟨3, by decide⟩ (rMul c (rMul u (frob3 v))) else rZero := by
  dsimp only; simp only [gf9_phi_eval_7]
  match k with
  | ⟨8, _⟩ => exact absurd rfl hk
  | ⟨7, _⟩ =>
    simp only [show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 4 by decide,
               show (7 : Nat) ≠ 5 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) c]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c),
        gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c),
        gf9_facSym (rMul (⟨2, by decide⟩ : GF9) c)]
    have h7 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 6
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h7 u v, rMul_zero]
  | ⟨5, _⟩ =>
    simp only [show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
    rw [gf9_fac4 c, gf9_fac4 c, gf9_fac4 c, gf9_fac4 c, gf9_facSym c]
    have h5 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 4
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) =
        rMul ⟨3, by decide⟩ (rMul x (frob3 y)) := by decide
    rw [h5 u v, ← rMul_assoc, rMul_comm c (⟨3, by decide⟩ : GF9), rMul_assoc]
  | ⟨4, _⟩ =>
    simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 5 by decide, ↓reduceIte]
    repeat rw [← rMul_assoc (⟨2, by decide⟩ : GF9) c]
    rw [gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c),
        gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c), gf9_fac4 (rMul (⟨2, by decide⟩ : GF9) c),
        gf9_facSym (rMul (⟨2, by decide⟩ : GF9) c)]
    have h4 : ∀ x y : GF9,
        let f := fun r : GF9 => rPow r 3
        let d2 := fun p q => rSub (rAdd (f (rAdd p q)) (f rZero)) (rAdd (f p) (f q))
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h4 u v, rMul_zero]
  | ⟨2, _⟩ =>
    simp only [show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 5 by decide, ↓reduceIte]
    rw [gf9_fac4 c, gf9_fac4 c, gf9_fac4 c, gf9_fac4 c, gf9_facSym c]
    have h2 : ∀ x y : GF9,
        let d2 := fun p q : GF9 => rSub (rAdd (rAdd p q) rZero) (rAdd p q)
        let sym := fun p q => rAdd (d2 p q) (d2 (rMul ⟨3, by decide⟩ p) (rMul ⟨3, by decide⟩ q))
        rAdd (rMul ⟨3, by decide⟩ (sym x y)) (sym (rMul ⟨3, by decide⟩ x) y) = rZero := by decide
    rw [h2 u v, rMul_zero]
  | ⟨1, _⟩ => simp [rSub_self, rAdd_zero, rMul_zero]
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨6, _⟩ => simp [rAdd_zero, rSub_self, rMul_zero]

/-- Helper: every degree-`k ∈ {0,1,2,3,4,6}` local-diagonal polynomial over `𝔽₉` is Clifford (`IsDegLe2`). -/
private theorem gf9_degLe2_of_no_578 {n : Nat} (α : Fin n → Fin 9 → GF9)
    (h5 : ∀ i, α i ⟨5, by decide⟩ = rZero)
    (h7 : ∀ i, α i ⟨7, by decide⟩ = rZero)
    (h8 : ∀ i, α i ⟨8, by decide⟩ = rZero) :
    IsDegLe2 (R := GF9) vZero vAdd (localPolyPhase9 α) := by
  let c : GF9 := finSum (fun i => α i ⟨0, by decide⟩)
  let L : (Fin n → GF9) → GF9 := fun x =>
    finSum (fun i => rAdd (rMul (α i ⟨1, by decide⟩) (rPow (x i) 1)) (rMul (α i ⟨3, by decide⟩) (rPow (x i) 3)))
  let Q : (Fin n → GF9) → GF9 := fun x =>
    finSum (fun i =>
      rAdd (rMul (α i ⟨2, by decide⟩) (rPow (x i) 2))
        (rAdd (rMul (α i ⟨4, by decide⟩) (rPow (x i) 4))
              (rMul (α i ⟨6, by decide⟩) (rPow (x i) 6))))
  let B : (Fin n → GF9) → (Fin n → GF9) → GF9 := fun x y =>
    finSum (fun i =>
      rAdd (rMul (α i ⟨2, by decide⟩) (rMul ⟨2, by decide⟩ (rMul (x i) (y i))))
        (rAdd (rMul (α i ⟨4, by decide⟩) (rAdd (rMul (rPow (x i) 3) (y i)) (rMul (x i) (rPow (y i) 3))))
              (rMul (α i ⟨6, by decide⟩) (rMul ⟨2, by decide⟩ (rMul (rPow (x i) 3) (rPow (y i) 3))))))
  refine ⟨c, L, Q, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold localPolyPhase9; dsimp only [c, L, Q]
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro i
    have hi5 := h5 i; have hi7 := h7 i; have hi8 := h8 i
    change rAdd (rMul (α i ⟨0, by decide⟩) (rPow (x i) 0))
      (rAdd (rMul (α i ⟨1, by decide⟩) (rPow (x i) 1))
        (rAdd (rMul (α i ⟨2, by decide⟩) (rPow (x i) 2))
          (rAdd (rMul (α i ⟨3, by decide⟩) (rPow (x i) 3))
            (rAdd (rMul (α i ⟨4, by decide⟩) (rPow (x i) 4))
              (rAdd (rMul (α i ⟨5, by decide⟩) (rPow (x i) 5))
                (rAdd (rMul (α i ⟨6, by decide⟩) (rPow (x i) 6))
                  (rAdd (rMul (α i ⟨7, by decide⟩) (rPow (x i) 7))
                    (rAdd (rMul (α i ⟨8, by decide⟩) (rPow (x i) 8)) rZero)))))))) = _
    rw [hi5, hi7, hi8, rZero_mul, rZero_mul, rZero_mul, rAdd_zero, rAdd_zero, rZero_add]
    have h0 : rPow (x i) 0 = rOne := rfl
    rw [h0, rMul_one]
    apply congrArg (rAdd (α i ⟨0, by decide⟩))
    generalize rMul (α i ⟨1, by decide⟩) (rPow (x i) 1) = t1
    generalize rMul (α i ⟨2, by decide⟩) (rPow (x i) 2) = t2
    generalize rMul (α i ⟨3, by decide⟩) (rPow (x i) 3) = t3
    generalize rMul (α i ⟨4, by decide⟩) (rPow (x i) 4) = t4
    generalize rMul (α i ⟨6, by decide⟩) (rPow (x i) 6) = t6
    rw [rAdd_assoc t1 t3, ← rAdd_assoc t3 t2, rAdd_comm t3 t2, rAdd_assoc t2 t3, rAdd_zero]
  · dsimp only [L, vZero]; apply finSum_eq_zero; intro i
    rw [show rPow (rZero : GF9) 1 = rZero by decide, show rPow (rZero : GF9) 3 = rZero by decide,
        rMul_zero, rMul_zero, rAdd_zero]
  · dsimp only [Q, vZero]; apply finSum_eq_zero; intro i
    rw [show rPow (rZero : GF9) 2 = rZero by decide, show rPow (rZero : GF9) 4 = rZero by decide,
        show rPow (rZero : GF9) 6 = rZero by decide, rMul_zero, rMul_zero, rMul_zero, rAdd_zero, rAdd_zero]
  · intro x y; dsimp only [L, vAdd]; rw [← finSum_add]; apply finSum_congr; intro i
    have h1 : ∀ u v : GF9, rPow (rAdd u v) 1 = rAdd (rPow u 1) (rPow v 1) := by decide
    have h3 : ∀ u v : GF9, rPow (rAdd u v) 3 = rAdd (rPow u 3) (rPow v 3) := by decide
    rw [h1, h3, rLeft_distrib, rLeft_distrib, rAdd_swap4]
  · intro x y; dsimp only [Q, B, vAdd]; rw [← finSum_add, ← finSum_add]; apply finSum_congr; intro i
    have h2 : ∀ u v : GF9, rPow (rAdd u v) 2 = rAdd (rAdd (rPow u 2) (rPow v 2)) (rMul ⟨2, by decide⟩ (rMul u v)) := by decide
    have h4 : ∀ u v : GF9, rPow (rAdd u v) 4 = rAdd (rAdd (rPow u 4) (rPow v 4)) (rAdd (rMul (rPow u 3) v) (rMul u (rPow v 3))) := by decide
    have h6 : ∀ u v : GF9, rPow (rAdd u v) 6 = rAdd (rAdd (rPow u 6) (rPow v 6)) (rMul ⟨2, by decide⟩ (rMul (rPow u 3) (rPow v 3))) := by decide
    rw [h2, h4, h6]
    have hDist3 : ∀ (k a b c : GF9), rMul k (rAdd (rAdd a b) c) = rAdd (rAdd (rMul k a) (rMul k b)) (rMul k c) := by
      intro k a b c; rw [rLeft_distrib, rLeft_distrib]
    rw [hDist3, hDist3, hDist3]
    generalize rMul (α i ⟨2, by decide⟩) (rPow (x i) 2) = a1
    generalize rMul (α i ⟨2, by decide⟩) (rPow (y i) 2) = b1
    generalize rMul (α i ⟨2, by decide⟩) (rMul ⟨2, by decide⟩ (rMul (x i) (y i))) = c1
    generalize rMul (α i ⟨4, by decide⟩) (rPow (x i) 4) = a2
    generalize rMul (α i ⟨4, by decide⟩) (rPow (y i) 4) = b2
    generalize rMul (α i ⟨4, by decide⟩) (rAdd (rMul (rPow (x i) 3) (y i)) (rMul (x i) (rPow (y i) 3))) = c2
    generalize rMul (α i ⟨6, by decide⟩) (rPow (x i) 6) = a3
    generalize rMul (α i ⟨6, by decide⟩) (rPow (y i) 6) = b3
    generalize rMul (α i ⟨6, by decide⟩) (rMul ⟨2, by decide⟩ (rMul (rPow (x i) 3) (rPow (y i) 3))) = c3
    rw [rAdd_swap4 (rAdd a2 b2) c2 (rAdd a3 b3) c3,
        rAdd_swap4 (rAdd a1 b1) c1 (rAdd (rAdd a2 b2) (rAdd a3 b3)) (rAdd c2 c3),
        rAdd_swap4 a2 b2 a3 b3,
        rAdd_swap4 a1 b1 (rAdd a2 a3) (rAdd b2 b3)]
  · intro x y z; dsimp only [B, vAdd]; rw [← finSum_add]; apply finSum_congr; intro i
    have hb2 : ∀ u v w : GF9, rMul ⟨2, by decide⟩ (rMul (rAdd u v) w) = rAdd (rMul ⟨2, by decide⟩ (rMul u w)) (rMul ⟨2, by decide⟩ (rMul v w)) := by decide
    have hb4 : ∀ u v w : GF9,
        rAdd (rMul (rPow (rAdd u v) 3) w) (rMul (rAdd u v) (rPow w 3)) =
        rAdd (rAdd (rMul (rPow u 3) w) (rMul u (rPow w 3))) (rAdd (rMul (rPow v 3) w) (rMul v (rPow w 3))) := by decide
    have hb6 : ∀ u v w : GF9,
        rMul ⟨2, by decide⟩ (rMul (rPow (rAdd u v) 3) (rPow w 3)) =
        rAdd (rMul ⟨2, by decide⟩ (rMul (rPow u 3) (rPow w 3))) (rMul ⟨2, by decide⟩ (rMul (rPow v 3) (rPow w 3))) := by decide
    rw [hb2, hb4, hb6,
        rLeft_distrib (α i ⟨2, by decide⟩), rLeft_distrib (α i ⟨4, by decide⟩), rLeft_distrib (α i ⟨6, by decide⟩),
        rAdd_swap4 (rMul (α i ⟨4, by decide⟩) _) _ (rMul (α i ⟨6, by decide⟩) _) _,
        rAdd_swap4]

/-- Helper: if `D * D = 𝔽₉^n`, then `D^{(3)} * D^{(3)} = 𝔽₉^n` (Frobenius is an involution/automorphism). -/
private theorem gf9_frob3_sq_sat_of_classical {n : Nat} {D : Subspace GF9 n}
    (hSat : ∀ w : Fin n → GF9, InSchurProd D.mem D.mem w) :
    ∀ w : Fin n → GF9, InSchurProd (frob3Img D.mem) (frob3Img D.mem) w := by
  intro w
  let wf : Fin n → GF9 := fun i => frob3 (w i)
  have hwMem := hSat wf
  have hMap : ∀ z, InSchurProd D.mem D.mem z →
      InSchurProd (frob3Img D.mem) (frob3Img D.mem) (fun i => frob3 (z i)) := by
    intro z hz
    induction hz with
    | zero =>
      have hf0 : frob3 rZero = rZero := by decide
      have hEq : (fun i : Fin n => frob3 (vZero i)) = vZero := by funext i; exact hf0
      rw [hEq]; exact InSpan.zero
    | base h =>
      obtain ⟨u, v, hu, hv, rfl⟩ := h
      have hEq : (fun i => frob3 (schur u v i)) = schur (fun i => frob3 (u i)) (fun i => frob3 (v i)) := by
        funext i; unfold schur; have hm : ∀ a b : GF9, frob3 (rMul a b) = rMul (frob3 a) (frob3 b) := by decide
        exact hm _ _
      rw [hEq]
      exact InSpan.base ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl⟩
    | @add u v _ _ ih1 ih2 =>
      have hEq : (fun i => frob3 (vAdd u v i)) = vAdd (fun i => frob3 (u i)) (fun i => frob3 (v i)) := by
        funext i; unfold vAdd; have ha : ∀ a b : GF9, frob3 (rAdd a b) = rAdd (frob3 a) (frob3 b) := by decide
        exact ha _ _
      rw [hEq]; exact InSpan.add ih1 ih2
    | @scale c u _ ih =>
      have hEq : (fun i => frob3 (vScale c u i)) = vScale (frob3 c) (fun i => frob3 (u i)) := by
        funext i; unfold vScale; have hm : ∀ a b : GF9, frob3 (rMul a b) = rMul (frob3 a) (frob3 b) := by decide
        exact hm _ _
      rw [hEq]; exact InSpan.scale (frob3 c) ih
  have hInv : (fun i => frob3 (wf i)) = w := by
    funext i; dsimp only [wf]; have hff : ∀ x : GF9, frob3 (frob3 x) = x := by decide
    exact hff (w i)
  rw [← hInv]
  exact hMap wf hwMem

/-- Helper: general site-extraction annihilator for `𝔽₉`. -/
private theorem gf9_vanish_of_orth {n : Nat} {S1 S2 : (Fin n → GF9) → Prop}
    (hSat : ∀ w : Fin n → GF9, InSchurProd S1 S2 w)
    (target : Fin n → GF9)
    (hOrth : ∀ u v, S1 u → S2 v → dot target (schur u v) = rZero) :
    ∀ j : Fin n, target j = rZero := by
  intro j
  have hAll : ∀ w, InSchurProd S1 S2 w → dot target w = rZero := by
    intro w hw
    induction hw with
    | zero => exact finSum_eq_zero _ (fun _ => rMul_zero _)
    | base h => obtain ⟨u, v, hu, hv, rfl⟩ := h; exact hOrth u v hu hv
    | add _ _ ih1 ih2 => rw [dot_add_right, ih1, ih2, rAdd_zero]
    | scale s _ ih => rw [dot_symm, dot_scale_left, dot_symm, ih, rMul_zero]
  have hEj := hAll (basisVec j) (hSat (basisVec j))
  have hDotEj : dot target (basisVec j) = target j := by
    unfold dot basisVec; rw [finSum_single j]
    · simp [rMul_one]
    · intro i hi; simp [hi, rMul_zero]
  rw [hDotEj] at hEj; exact hEj

private theorem gf9_Phi_expand {n : Nat} (α : Fin n → Fin 9 → GF9) (c r : Fin n → GF9) (p : Nat) :
    gf9Extract p (fun lam => rSub (localPolyPhase9 α (vAdd r (vScale lam c))) (localPolyPhase9 α r)) =
    finSum (fun i : Fin n => finSum (fun k : Fin 9 =>
      rMul (α i k) (gf9Extract p (fun lam => rSub (rPow (rAdd (r i) (rMul lam (c i))) k.val) (rPow (r i) k.val))))) := by
  unfold localPolyPhase9
  have hSub : (fun lam => rSub (finSum fun i => finSum fun k : Fin 9 => rMul (α i k) (rPow (vAdd r (vScale lam c) i) k.val))
                               (finSum fun i => finSum fun k : Fin 9 => rMul (α i k) (rPow (r i) k.val))) =
      (fun lam => finSum fun i => finSum fun k : Fin 9 =>
        rMul (α i k) (rSub (rPow (rAdd (r i) (rMul lam (c i))) k.val) (rPow (r i) k.val))) := by
    funext lam
    rw [rSub_finSum]
    apply finSum_congr; intro i
    rw [rSub_finSum]
    apply finSum_congr; intro k
    exact (rMul_rSub _ _ _).symm
  rw [hSub, gf9Extract_finSum]
  apply finSum_congr; intro i
  rw [gf9Extract_finSum]
  apply finSum_congr; intro k
  exact gf9Extract_mul_const p _ _

private theorem gf9_sub_finSum {m : Nat} (f g : Fin m → GF9) :
    rSub (finSum f) (finSum g) = finSum (fun i => rSub (f i) (g i)) := rSub_finSum f g

private theorem gf9_cancel_pow (a x : GF9) (e : Nat) (hx : x ≠ rZero) (h0 : rMul a (rPow x e) = rZero) : a = rZero := by
  have hpe : ∀ (z : GF9) (m : Nat), z ≠ rZero → rPow z m ≠ rZero := by
    intro z m hz; induction m with | zero => exact CField.one_ne_zero | succ k ih => exact fMul_ne_zero hz ih
  have hne := hpe x e hx
  have h1 := congrArg (fun t => rMul t (fInv (rPow x e))) h0
  rw [rMul_assoc, fMul_inv_cancel hne, rMul_one, rZero_mul] at h1; exact h1

private theorem t3d_branch_classical {n : Nat} {CX D : Subspace GF9 n}
    (hSuppCX : ∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero)
    (hClassSat : ∀ w, InSchurProd D.mem D.mem w)
    (α : Fin n → Fin 9 → GF9)
    (hPres : StrictCSSPreserving CX D (localPolyPhase9 α)) :
    ∀ j : Fin n, α j ⟨5, by decide⟩ = rZero ∧ α j ⟨7, by decide⟩ = rZero ∧ α j ⟨8, by decide⟩ = rZero := by
  let Phi : Nat → (Fin n → GF9) → (Fin n → GF9) → GF9 := fun p c r =>
    gf9Extract p (fun lam => rSub (localPolyPhase9 α (vAdd r (vScale lam c))) (localPolyPhase9 α r))
  have hPhiZero : ∀ p c r, CX.mem c → D.mem r → Phi p c r = rZero := by
    intro p c r hc hr; dsimp only [Phi]
    have hFun : (fun lam => rSub (localPolyPhase9 α (vAdd r (vScale lam c))) (localPolyPhase9 α r)) = fun _ => rZero := by
      funext lam; rw [hPres r (vScale lam c) hr (CX.scale_mem lam hc)]; exact rAdd_neg _
    rw [hFun]; unfold gf9Extract; apply finSum_eq_zero; intro t; exact rMul_zero _
  have h8 : ∀ j : Fin n, α j ⟨8, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    have hTarget := gf9_vanish_of_orth hClassSat (fun i => rMul (α i ⟨8, by decide⟩) (rPow (c i) 6)) (by
      intro u v hu hv
      have h0 : rSub (rAdd (Phi 2 c (vAdd u v)) (Phi 2 c vZero)) (rAdd (Phi 2 c u) (Phi 2 c v)) = rZero := by
        rw [hPhiZero 2 c _ hc (D.add_mem hu hv), hPhiZero 2 c _ hc D.zero_mem,
            hPhiZero 2 c _ hc hu, hPhiZero 2 c _ hc hv]; decide
      dsimp only [Phi] at h0
      rw [gf9_Phi_expand, gf9_Phi_expand, gf9_Phi_expand, gf9_Phi_expand,
          ← finSum_add, ← finSum_add, gf9_sub_finSum] at h0
      have hEq : (fun i => rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                                      (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                                      (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val))))) =
          (fun i => rMul (rMul (α i ⟨8, by decide⟩) (rPow (c i) 6)) (schur u v i)) := by
        funext i
        rw [← finSum_add, ← finSum_add, gf9_sub_finSum]
        have hIn : (fun k : Fin 9 =>
            rSub (rAdd (rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                       (rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                 (rAdd (rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                       (rMul (α i k) (gf9Extract 2 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val))))) =
            fun k : Fin 9 => if k.val = 8 then rMul (rMul (α i k) (rPow (c i) 6)) (rMul (u i) (v i)) else rZero := by
          funext k
          have hS := gf9_extract_k8_classical k (c i) (u i) (v i)
          dsimp only at hS
          dsimp only [vAdd, vZero]
          rw [gf9_fac4, hS]
          split
          · rw [show (⟨1, by decide⟩ : GF9) = rOne from rfl, rOne_mul, ← rMul_assoc]
          · exact rMul_zero _
        rw [hIn, finSum_single ⟨8, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 8 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq] at h0; exact h0) j
    exact gf9_cancel_pow (α j ⟨8, by decide⟩) (c j) 6 hcj hTarget
  have h5 : ∀ j : Fin n, α j ⟨5, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    let i9 : GF9 := ⟨3, by decide⟩
    have hTarget := gf9_vanish_of_orth hClassSat (fun i => rMul (α i ⟨5, by decide⟩) (rPow (c i) 3)) (by
      intro u v hu hv
      let d2 := fun x y => rSub (rAdd (Phi 5 c (vAdd x y)) (Phi 5 c vZero)) (rAdd (Phi 5 c x) (Phi 5 c y))
      have h0 : rSub (d2 u v) (d2 (vScale i9 u) (vScale i9 v)) = rZero := by
        dsimp only [d2]
        rw [hPhiZero 5 c _ hc (D.add_mem hu hv), hPhiZero 5 c _ hc D.zero_mem,
            hPhiZero 5 c _ hc hu, hPhiZero 5 c _ hc hv,
            hPhiZero 5 c _ hc (D.add_mem (D.scale_mem i9 hu) (D.scale_mem i9 hv)),
            hPhiZero 5 c _ hc (D.scale_mem i9 hu), hPhiZero 5 c _ hc (D.scale_mem i9 hv)]; decide
      dsimp only [d2, Phi] at h0
      repeat rw [gf9_Phi_expand] at h0
      repeat rw [← finSum_add] at h0
      repeat rw [gf9_sub_finSum] at h0
      have hEq : (fun i => rSub (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                      (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
                                (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                      (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))) =
          (fun i => rMul ⟨2, by decide⟩ (rMul (rMul (α i ⟨5, by decide⟩) (rPow (c i) 3)) (schur u v i))) := by
        funext i
        repeat rw [← finSum_add]
        repeat rw [gf9_sub_finSum]
        have hIn : (fun k : Fin 9 =>
            rSub (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                             (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                       (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                             (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
                 (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                             (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                       (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                             (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))) =
            fun k : Fin 9 => if k.val = 5 then rMul ⟨2, by decide⟩ (rMul (rMul (α i k) (rPow (c i) 3)) (rMul (u i) (v i))) else rZero := by
          funext k
          by_cases hk8 : k.val = 8
          · have hkeq : k = ⟨8, by decide⟩ := Fin.ext hk8
            subst hkeq; rw [h8 i]; simp only [rZero_mul]; decide
          · have hS := gf9_extract_k5_classical k hk8 (c i) (u i) (v i)
            dsimp only at hS
            dsimp only [vAdd, vZero, vScale, i9]
            rw [gf9_fac4, gf9_fac4, ← rMul_rSub, hS]
            split
            · rw [← rMul_assoc, rMul_comm (α i k) (⟨2, by decide⟩ : GF9), rMul_assoc (⟨2, by decide⟩ : GF9), ← rMul_assoc (α i k)]
            · exact rMul_zero _
        rw [hIn, finSum_single ⟨5, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq, finSum_mul_left] at h0
      have h2ne : (⟨2, by decide⟩ : GF9) ≠ rZero := by decide
      have h1 := congrArg (fun t => rMul (fInv ⟨2, by decide⟩) t) h0
      rw [← rMul_assoc, fInv_mul_cancel h2ne, rOne_mul, rMul_zero] at h1; exact h1) j
    exact gf9_cancel_pow (α j ⟨5, by decide⟩) (c j) 3 hcj hTarget
  have h7 : ∀ j : Fin n, α j ⟨7, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    let i9 : GF9 := ⟨3, by decide⟩
    have hFrobSqSat := gf9_frob3_sq_sat_of_classical hClassSat
    have hTarget := gf9_vanish_of_orth hFrobSqSat (fun i => rMul (α i ⟨7, by decide⟩) (c i)) (by
      intro u' v' ⟨u, hu, huEq⟩ ⟨v, hv, hvEq⟩; subst huEq; subst hvEq
      let d2 := fun x y => rSub (rAdd (Phi 7 c (vAdd x y)) (Phi 7 c vZero)) (rAdd (Phi 7 c x) (Phi 7 c y))
      have h0 : rSub (d2 u v) (d2 (vScale i9 u) (vScale i9 v)) = rZero := by
        dsimp only [d2]
        rw [hPhiZero 7 c _ hc (D.add_mem hu hv), hPhiZero 7 c _ hc D.zero_mem,
            hPhiZero 7 c _ hc hu, hPhiZero 7 c _ hc hv,
            hPhiZero 7 c _ hc (D.add_mem (D.scale_mem i9 hu) (D.scale_mem i9 hv)),
            hPhiZero 7 c _ hc (D.scale_mem i9 hu), hPhiZero 7 c _ hc (D.scale_mem i9 hv)]; decide
      dsimp only [d2, Phi] at h0
      repeat rw [gf9_Phi_expand] at h0
      repeat rw [← finSum_add] at h0
      repeat rw [gf9_sub_finSum] at h0
      have hEq : (fun i => rSub (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                      (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
                                (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                      (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                                            (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))) =
          (fun i => rMul ⟨2, by decide⟩ (rMul (rMul (α i ⟨7, by decide⟩) (c i)) (schur (fun t => frob3 (u t)) (fun t => frob3 (v t)) i))) := by
        funext i
        repeat rw [← finSum_add]
        repeat rw [gf9_sub_finSum]
        have hIn : (fun k : Fin 9 =>
            rSub (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                             (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                       (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                             (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
                 (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                             (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                       (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                             (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))) =
            fun k : Fin 9 => if k.val = 7 then rMul ⟨2, by decide⟩ (rMul (rMul (α i k) (c i)) (rMul (frob3 (u i)) (frob3 (v i)))) else rZero := by
          funext k
          by_cases hk8 : k.val = 8
          · have hkeq : k = ⟨8, by decide⟩ := Fin.ext hk8
            subst hkeq; rw [h8 i]; simp only [rZero_mul]; decide
          · have hS := gf9_extract_k7_classical k hk8 (c i) (u i) (v i)
            dsimp only at hS
            dsimp only [vAdd, vZero, vScale, i9]
            rw [gf9_fac4, gf9_fac4, ← rMul_rSub, hS]
            split
            · rw [← rMul_assoc, rMul_comm (α i k) (⟨2, by decide⟩ : GF9), rMul_assoc (⟨2, by decide⟩ : GF9), ← rMul_assoc (α i k)]
            · exact rMul_zero _
        rw [hIn, finSum_single ⟨7, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 7 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq, finSum_mul_left] at h0
      have h2ne : (⟨2, by decide⟩ : GF9) ≠ rZero := by decide
      have h1 := congrArg (fun t => rMul (fInv ⟨2, by decide⟩) t) h0
      rw [← rMul_assoc, fInv_mul_cancel h2ne, rOne_mul, rMul_zero] at h1; exact h1) j
    exact gf9_cancel_pow (α j ⟨7, by decide⟩) (c j) 1 hcj (by change rMul _ (rMul (c j) rOne) = rZero; rw [rMul_one]; exact hTarget)
  intro j; exact ⟨h5 j, h7 j, h8 j⟩

private theorem t3d_branch_frob3 {n : Nat} {CX D : Subspace GF9 n}
    (hSuppCX : ∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero)
    (hFrobSat : ∀ w, InSchurProd D.mem (frob3Img D.mem) w)
    (α : Fin n → Fin 9 → GF9)
    (hPres : StrictCSSPreserving CX D (localPolyPhase9 α)) :
    ∀ j : Fin n, α j ⟨5, by decide⟩ = rZero ∧ α j ⟨7, by decide⟩ = rZero ∧ α j ⟨8, by decide⟩ = rZero := by
  let Phi : Nat → (Fin n → GF9) → (Fin n → GF9) → GF9 := fun p c r =>
    gf9Extract p (fun lam => rSub (localPolyPhase9 α (vAdd r (vScale lam c))) (localPolyPhase9 α r))
  have hPhiZero : ∀ p c r, CX.mem c → D.mem r → Phi p c r = rZero := by
    intro p c r hc hr; dsimp only [Phi]
    have hFun : (fun lam => rSub (localPolyPhase9 α (vAdd r (vScale lam c))) (localPolyPhase9 α r)) = fun _ => rZero := by
      funext lam; rw [hPres r (vScale lam c) hr (CX.scale_mem lam hc)]; exact rAdd_neg _
    rw [hFun]; unfold gf9Extract; apply finSum_eq_zero; intro t; exact rMul_zero _
  let i9 : GF9 := ⟨3, by decide⟩
  have h8 : ∀ j : Fin n, α j ⟨8, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    have hTarget := gf9_vanish_of_orth hFrobSat (fun i => rMul (α i ⟨8, by decide⟩) (rPow (c i) 4)) (by
      intro u v' hu ⟨v, hv, hvEq⟩; subst hvEq
      let d2 := fun x y => rSub (rAdd (Phi 4 c (vAdd x y)) (Phi 4 c vZero)) (rAdd (Phi 4 c x) (Phi 4 c y))
      have h0 : rAdd (rMul i9 (d2 u v)) (d2 (vScale i9 u) v) = rZero := by
        dsimp only [d2]
        rw [hPhiZero 4 c _ hc (D.add_mem hu hv), hPhiZero 4 c _ hc D.zero_mem,
            hPhiZero 4 c _ hc hu, hPhiZero 4 c _ hc hv,
            hPhiZero 4 c _ hc (D.add_mem (D.scale_mem i9 hu) hv),
            hPhiZero 4 c _ hc (D.scale_mem i9 hu)]; decide
      dsimp only [d2, Phi] at h0
      repeat rw [gf9_Phi_expand] at h0
      repeat rw [← finSum_add] at h0
      repeat rw [gf9_sub_finSum] at h0
      rw [← finSum_mul_left, ← finSum_add] at h0
      have hEq : (fun i =>
          rAdd (rMul i9 (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                                     (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                               (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                                     (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val))))))
               (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                           (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                     (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                           (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))) =
          (fun i => rMul ⟨3, by decide⟩ (rMul (rMul (α i ⟨8, by decide⟩) (rPow (c i) 4)) (schur u (fun t => frob3 (v t)) i))) := by
        funext i
        repeat rw [← finSum_add]
        repeat rw [gf9_sub_finSum]
        rw [← finSum_mul_left, ← finSum_add]
        have hIn : (fun k : Fin 9 =>
            rAdd (rMul i9 (rSub (rAdd (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                                      (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                                (rAdd (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                                      (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val))))))
                 (rSub (rAdd (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                             (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                       (rAdd (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                             (rMul (α i k) (gf9Extract 4 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))) =
            fun k : Fin 9 => if k.val = 8 then rMul ⟨3, by decide⟩ (rMul (rMul (α i k) (rPow (c i) 4)) (rMul (u i) (frob3 (v i)))) else rZero := by
          funext k
          have hS := gf9_extract_k8_frob k (c i) (u i) (v i)
          dsimp only at hS
          dsimp only [vAdd, vZero, vScale, i9]
          rw [gf9_facFrob, hS]
          split
          · rw [← rMul_assoc, rMul_comm (α i k) (⟨3, by decide⟩ : GF9), rMul_assoc (⟨3, by decide⟩ : GF9), ← rMul_assoc (α i k)]
          · exact rMul_zero _
        rw [hIn, finSum_single ⟨8, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 8 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq, finSum_mul_left] at h0
      have h3ne : (⟨3, by decide⟩ : GF9) ≠ rZero := by decide
      have h1 := congrArg (fun t => rMul (fInv ⟨3, by decide⟩) t) h0
      rw [← rMul_assoc, fInv_mul_cancel h3ne, rOne_mul, rMul_zero] at h1; exact h1) j
    exact gf9_cancel_pow (α j ⟨8, by decide⟩) (c j) 4 hcj hTarget
  have h7 : ∀ j : Fin n, α j ⟨7, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    have hTarget := gf9_vanish_of_orth hFrobSat (fun i => rMul (α i ⟨7, by decide⟩) (rPow (c i) 3)) (by
      intro u v' hu ⟨v, hv, hvEq⟩; subst hvEq
      let d2 := fun x y => rSub (rAdd (Phi 5 c (vAdd x y)) (Phi 5 c vZero)) (rAdd (Phi 5 c x) (Phi 5 c y))
      let sym := fun x y => rAdd (d2 x y) (d2 (vScale i9 x) (vScale i9 y))
      have h0 : rAdd (rMul i9 (sym u v)) (sym (vScale i9 u) v) = rZero := by
        dsimp only [sym, d2]
        have hu1 := D.scale_mem i9 hu; have hv1 := D.scale_mem i9 hv; have hu2 := D.scale_mem i9 hu1
        rw [hPhiZero 5 c _ hc (D.add_mem hu hv), hPhiZero 5 c _ hc D.zero_mem,
            hPhiZero 5 c _ hc hu, hPhiZero 5 c _ hc hv,
            hPhiZero 5 c _ hc (D.add_mem hu1 hv1), hPhiZero 5 c _ hc hu1, hPhiZero 5 c _ hc hv1,
            hPhiZero 5 c _ hc (D.add_mem hu1 hv), hPhiZero 5 c _ hc (D.add_mem hu2 hv1), hPhiZero 5 c _ hc hu2]; decide
      dsimp only [sym, d2, Phi] at h0
      repeat rw [gf9_Phi_expand] at h0
      repeat rw [← finSum_add] at h0
      repeat rw [gf9_sub_finSum] at h0
      rw [← finSum_add, ← finSum_add, ← finSum_mul_left, ← finSum_add] at h0
      have hEq : (fun i =>
          rAdd (rMul i9 (rAdd
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))))
          (rAdd
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 (vScale i9 u) i) (rMul lam (c i))) k.val) (rPow (vScale i9 (vScale i9 u) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val))))))) =
          (fun i => rMul ⟨3, by decide⟩ (rMul (rMul (α i ⟨7, by decide⟩) (rPow (c i) 3)) (schur u (fun t => frob3 (v t)) i))) := by
        funext i
        repeat rw [← finSum_add]
        repeat rw [gf9_sub_finSum]
        rw [← finSum_add, ← finSum_add, ← finSum_mul_left, ← finSum_add]
        have hIn : (fun k : Fin 9 =>
            rAdd (rMul i9 (rAdd
              (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
              (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))))
            (rAdd
              (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
              (rSub (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 (vScale i9 u) i) (rMul lam (c i))) k.val) (rPow (vScale i9 (vScale i9 u) i) k.val)))
                          (rMul (α i k) (gf9Extract 5 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val))))))) =
            fun k : Fin 9 => if k.val = 7 then rMul ⟨3, by decide⟩ (rMul (rMul (α i k) (rPow (c i) 3)) (rMul (u i) (frob3 (v i)))) else rZero := by
          funext k
          by_cases hk8 : k.val = 8
          · have hkeq : k = ⟨8, by decide⟩ := Fin.ext hk8
            subst hkeq; rw [h8 i]; simp only [rZero_mul]; decide
          · have hS := gf9_extract_k7_frob k hk8 (c i) (u i) (v i)
            dsimp only at hS
            dsimp only [vAdd, vZero, vScale, i9]
            rw [gf9_fac4, gf9_fac4, gf9_fac4, gf9_fac4, gf9_facSym, hS]
            split
            · rw [← rMul_assoc, rMul_comm (α i k) (⟨3, by decide⟩ : GF9), rMul_assoc (⟨3, by decide⟩ : GF9), ← rMul_assoc (α i k)]
            · exact rMul_zero _
        rw [hIn, finSum_single ⟨7, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 7 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq, finSum_mul_left] at h0
      have h3ne : (⟨3, by decide⟩ : GF9) ≠ rZero := by decide
      have h1 := congrArg (fun t => rMul (fInv ⟨3, by decide⟩) t) h0
      rw [← rMul_assoc, fInv_mul_cancel h3ne, rOne_mul, rMul_zero] at h1; exact h1) j
    exact gf9_cancel_pow (α j ⟨7, by decide⟩) (c j) 3 hcj hTarget
  have h5 : ∀ j : Fin n, α j ⟨5, by decide⟩ = rZero := by
    intro j; obtain ⟨c, hc, hcj⟩ := hSuppCX j
    have hTarget := gf9_vanish_of_orth hFrobSat (fun i => rMul (α i ⟨5, by decide⟩) (c i)) (by
      intro u v' hu ⟨v, hv, hvEq⟩; subst hvEq
      let d2 := fun x y => rSub (rAdd (Phi 7 c (vAdd x y)) (Phi 7 c vZero)) (rAdd (Phi 7 c x) (Phi 7 c y))
      let sym := fun x y => rAdd (d2 x y) (d2 (vScale i9 x) (vScale i9 y))
      have h0 : rAdd (rMul i9 (sym u v)) (sym (vScale i9 u) v) = rZero := by
        dsimp only [sym, d2]
        have hu1 := D.scale_mem i9 hu; have hv1 := D.scale_mem i9 hv; have hu2 := D.scale_mem i9 hu1
        rw [hPhiZero 7 c _ hc (D.add_mem hu hv), hPhiZero 7 c _ hc D.zero_mem,
            hPhiZero 7 c _ hc hu, hPhiZero 7 c _ hc hv,
            hPhiZero 7 c _ hc (D.add_mem hu1 hv1), hPhiZero 7 c _ hc hu1, hPhiZero 7 c _ hc hv1,
            hPhiZero 7 c _ hc (D.add_mem hu1 hv), hPhiZero 7 c _ hc (D.add_mem hu2 hv1), hPhiZero 7 c _ hc hu2]; decide
      dsimp only [sym, d2, Phi] at h0
      repeat rw [gf9_Phi_expand] at h0
      repeat rw [← finSum_add] at h0
      repeat rw [gf9_sub_finSum] at h0
      rw [← finSum_add, ← finSum_add, ← finSum_mul_left, ← finSum_add] at h0
      have hEq : (fun i =>
          rAdd (rMul i9 (rAdd
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))))
          (rAdd
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
            (rSub (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                  (rAdd (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 (vScale i9 u) i) (rMul lam (c i))) k.val) (rPow (vScale i9 (vScale i9 u) i) k.val)))
                        (finSum fun k : Fin 9 => rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val))))))) =
          (fun i => rMul ⟨3, by decide⟩ (rMul (rMul (α i ⟨5, by decide⟩) (c i)) (schur u (fun t => frob3 (v t)) i))) := by
        funext i
        repeat rw [← finSum_add]
        repeat rw [gf9_sub_finSum]
        rw [← finSum_add, ← finSum_add, ← finSum_mul_left, ← finSum_add]
        have hIn : (fun k : Fin 9 =>
            rAdd (rMul i9 (rAdd
              (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd u v i) (rMul lam (c i))) k.val) (rPow (vAdd u v i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (u i) (rMul lam (c i))) k.val) (rPow (u i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
              (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) (vScale i9 v) i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val)))))))
            (rAdd
              (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 u) v i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 u) v i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 u i) (rMul lam (c i))) k.val) (rPow (vScale i9 u i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (v i) (rMul lam (c i))) k.val) (rPow (v i) k.val)))))
              (rSub (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) (rMul lam (c i))) k.val) (rPow (vAdd (vScale i9 (vScale i9 u)) (vScale i9 v) i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vZero i) (rMul lam (c i))) k.val) (rPow (vZero i) k.val))))
                    (rAdd (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 (vScale i9 u) i) (rMul lam (c i))) k.val) (rPow (vScale i9 (vScale i9 u) i) k.val)))
                          (rMul (α i k) (gf9Extract 7 fun lam => rSub (rPow (rAdd (vScale i9 v i) (rMul lam (c i))) k.val) (rPow (vScale i9 v i) k.val))))))) =
            fun k : Fin 9 => if k.val = 5 then rMul ⟨3, by decide⟩ (rMul (rMul (α i k) (c i)) (rMul (u i) (frob3 (v i)))) else rZero := by
          funext k
          by_cases hk8 : k.val = 8
          · have hkeq : k = ⟨8, by decide⟩ := Fin.ext hk8
            subst hkeq; rw [h8 i]; simp only [rZero_mul]; decide
          · have hS := gf9_extract_k5_frob k hk8 (c i) (u i) (v i)
            dsimp only at hS
            dsimp only [vAdd, vZero, vScale, i9]
            rw [gf9_fac4, gf9_fac4, gf9_fac4, gf9_fac4, gf9_facSym, hS]
            split
            · rw [← rMul_assoc, rMul_comm (α i k) (⟨3, by decide⟩ : GF9), rMul_assoc (⟨3, by decide⟩ : GF9), ← rMul_assoc (α i k)]
            · exact rMul_zero _
        rw [hIn, finSum_single ⟨5, by decide⟩]
        · simp [schur]
        · intro k hk; have hne : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [hne]
      rw [hEq, finSum_mul_left] at h0
      have h3ne : (⟨3, by decide⟩ : GF9) ≠ rZero := by decide
      have h1 := congrArg (fun t => rMul (fInv ⟨3, by decide⟩) t) h0
      rw [← rMul_assoc, fInv_mul_cancel h3ne, rOne_mul, rMul_zero] at h1; exact h1) j
    exact gf9_cancel_pow (α j ⟨5, by decide⟩) (c j) 1 hcj (by change rMul _ (rMul (c j) rOne) = rZero; rw [rMul_one]; exact hTarget)
  intro j; exact ⟨h5 j, h7 j, h8 j⟩

private theorem f9_D6_inv_eq : ∀ (j i : Fin 6),
    finSum (fun m : Fin 6 => rMul (f9_D6_Minv j m) (schur (f9_D6_mat (f9_D6_pairs m).1) (f9_D6_mat (f9_D6_pairs m).2) i)) =
    basisVec j i := by decide

private theorem f9_D6_basis_orth : ∀ a b : Fin 3, dot (f9_D6_mat a) (fun j => frob3 (f9_D6_mat b j)) = rZero := by decide

private theorem t3d_f9_D6_sep :
    (∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem f9_D6.mem w) ∧
    (¬ ∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem (frob3Img f9_D6.mem) w) := by
  have hRowMem : ∀ a : Fin 3, f9_D6.mem (f9_D6_mat a) := by
    intro a; refine ⟨basisVec a, ?_⟩; funext j
    rw [finSum_single a]; · simp [basisVec, rOne_mul]
    · intro b hb; simp [basisVec, hb, rZero_mul]
  refine ⟨?_, ?_⟩
  · apply inSpan_all_of_basis
    intro j
    have hFunEq : basisVec j = fun i =>
        finSum (fun m : Fin 6 => rMul (f9_D6_Minv j m) (schur (f9_D6_mat (f9_D6_pairs m).1) (f9_D6_mat (f9_D6_pairs m).2) i)) := by
      funext i; exact (f9_D6_inv_eq j i).symm
    rw [hFunEq]
    exact inSpan_finSum (f9_D6_Minv j) (fun m => schur (f9_D6_mat (f9_D6_pairs m).1) (f9_D6_mat (f9_D6_pairs m).2))
      (fun m => InSpan.base ⟨_, _, hRowMem (f9_D6_pairs m).1, hRowMem (f9_D6_pairs m).2, rfl⟩)
  · intro hFull
    have hAll : ∀ w, InSchurProd f9_D6.mem (frob3Img f9_D6.mem) w → dot (fun _ => rOne) w = rZero := by
      intro w hw
      induction hw with
      | zero => exact finSum_eq_zero _ (fun _ => rMul_zero _)
      | base h =>
        obtain ⟨u, v', ⟨cu, huEq⟩, ⟨v, ⟨cv, hvEq⟩, hv'Eq⟩, hwEq⟩ := h
        subst huEq; subst hvEq; subst hv'Eq; subst hwEq
        have hf3Sum : ∀ (f : Fin 3 → GF9), frob3 (finSum f) = finSum (fun b => frob3 (f b)) := by
          intro f
          have hf3Add : ∀ x y : GF9, frob3 (rAdd x y) = rAdd (frob3 x) (frob3 y) := by decide
          have hf3Zero : frob3 rZero = rZero := by decide
          simp only [finSum, hf3Add, hf3Zero]
        have hf3Mul : ∀ x y : GF9, frob3 (rMul x y) = rMul (frob3 x) (frob3 y) := by decide
        have hExpand : dot (fun _ => rOne) (schur (fun j => finSum fun a : Fin 3 => rMul (cu a) (f9_D6_mat a j))
                                                  (fun j => frob3 (finSum fun b : Fin 3 => rMul (cv b) (f9_D6_mat b j)))) =
            finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
              rMul (frob3 (cv b)) (dot (f9_D6_mat a) (fun j => frob3 (f9_D6_mat b j)))))) := by
          unfold dot schur
          have hSite : ∀ j : Fin 6,
              rMul rOne (rMul (finSum fun a : Fin 3 => rMul (cu a) (f9_D6_mat a j))
                              (frob3 (finSum fun b : Fin 3 => rMul (cv b) (f9_D6_mat b j)))) =
              finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
                rMul (frob3 (cv b)) (rMul (f9_D6_mat a j) (frob3 (f9_D6_mat b j)))))) := by
            intro j; rw [rOne_mul, hf3Sum]
            have hMul3L : ∀ (g : Fin 3 → GF9) (y : GF9), rMul (finSum g) y = finSum (fun a => rMul (g a) y) := by
              intro g y; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro a; exact rMul_comm _ _
            rw [hMul3L]; apply finSum_congr; intro a
            rw [rMul_assoc, ← finSum_mul_left]; apply congrArg (rMul (cu a)); apply finSum_congr; intro b
            rw [hf3Mul, ← rMul_assoc, rMul_comm (f9_D6_mat a j) (frob3 (cv b)), rMul_assoc]
          rw [finSum_congr hSite, finSum_comm]
          apply finSum_congr; intro a
          rw [finSum_mul_left, finSum_comm]; apply congrArg (rMul (cu a)); apply finSum_congr; intro b; rw [finSum_mul_left]
        rw [hExpand]; apply finSum_eq_zero; intro a
        rw [finSum_eq_zero _ (fun b => by rw [f9_D6_basis_orth a b, rMul_zero]), rMul_zero]
      | add _ _ ih1 ih2 => rw [dot_add_right, ih1, ih2, rAdd_zero]
      | scale s _ ih => rw [dot_symm, dot_scale_left, dot_symm, ih, rMul_zero]
    have hContra := hAll (basisVec 0) (hFull (basisVec 0))
    have hVal : dot (fun _ : Fin 6 => (rOne : GF9)) (basisVec 0) = rOne := by decide
    rw [hVal] at hContra; exact CField.one_ne_zero hContra

private theorem f9_cyc8_inv_eq : ∀ (j i : Fin 8),
    finSum (fun m : Fin 8 => rMul (f9_cyc8_Minv j m)
      (schur (f9_cyc8_gen (f9_cyc8_pairs m).1) (fun t => frob3 (f9_cyc8_gen (f9_cyc8_pairs m).2 t)) i)) =
    basisVec j i := by decide

private theorem t3d_f9_cyc8_sep :
    (¬ ∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem f9_cyc8_D.mem w) ∧
    (∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem (frob3Img f9_cyc8_D.mem) w) := by
  have hRowMem : ∀ k : Fin 3, f9_cyc8_D.mem (f9_cyc8_gen k) := by
    intro k; refine ⟨basisVec k, ?_⟩; funext j
    rw [finSum_single k]; · simp [basisVec, rOne_mul]
    · intro b hb; simp [basisVec, hb, rZero_mul]
  refine ⟨?_, ?_⟩
  · let w : Fin 8 → GF9 := fun j => rPow ⟨4, by decide⟩ ((3 * j.val) % 8)
    apply Pillar1.not_schur_saturated_of_orth_witness w ⟨0, by decide⟩ (by decide)
    intro u v ⟨cu, huEq⟩ ⟨cv, hvEq⟩
    subst huEq; subst hvEq
    have hGenOrth : ∀ a b : Fin 3, dot w (schur (f9_cyc8_gen a) (f9_cyc8_gen b)) = rZero := by decide
    have hExpand : dot w (schur (fun j => finSum fun a : Fin 3 => rMul (cu a) (f9_cyc8_gen a j))
                                (fun j => finSum fun b : Fin 3 => rMul (cv b) (f9_cyc8_gen b j))) =
        finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
          rMul (cv b) (dot w (schur (f9_cyc8_gen a) (f9_cyc8_gen b)))))) := by
      unfold dot schur
      have hSite : ∀ j : Fin 8,
          rMul (w j) (rMul (finSum fun a : Fin 3 => rMul (cu a) (f9_cyc8_gen a j))
                           (finSum fun b : Fin 3 => rMul (cv b) (f9_cyc8_gen b j))) =
          finSum (fun a : Fin 3 => rMul (cu a) (finSum (fun b : Fin 3 =>
            rMul (cv b) (rMul (w j) (rMul (f9_cyc8_gen a j) (f9_cyc8_gen b j)))))) := by
        intro j
        have hMulL : ∀ (g : Fin 3 → GF9) (y : GF9), rMul (finSum g) y = finSum (fun a => rMul (g a) y) := by
          intro g y; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro a; exact rMul_comm _ _
        have h4 : ∀ p q r s : GF9, rMul (rMul p q) (rMul r s) = rMul r (rMul q (rMul p s)) := by
          intro p q r s
          rw [rMul_comm p q, rMul_assoc q p, ← rMul_assoc p r, rMul_comm p r, rMul_assoc r p,
              ← rMul_assoc q r, rMul_comm q r, rMul_assoc]
        rw [hMulL, ← finSum_mul_left]; apply finSum_congr; intro a
        rw [← rMul_assoc, rMul_comm (w j) (rMul (cu a) (f9_cyc8_gen a j)), rMul_assoc (cu a), rMul_assoc (cu a),
            ← finSum_mul_left]
        apply congrArg (rMul (cu a)); apply finSum_congr; intro b
        exact h4 (f9_cyc8_gen a j) (w j) (cv b) (f9_cyc8_gen b j)
      rw [finSum_congr hSite, finSum_comm]
      apply finSum_congr; intro a
      rw [finSum_mul_left, finSum_comm]; apply congrArg (rMul (cu a)); apply finSum_congr; intro b; rw [finSum_mul_left]
    rw [hExpand]; apply finSum_eq_zero; intro a
    rw [finSum_eq_zero _ (fun b => by rw [hGenOrth a b, rMul_zero]), rMul_zero]
  · apply inSpan_all_of_basis
    intro j
    have hFunEq : basisVec j = fun i =>
        finSum (fun m : Fin 8 => rMul (f9_cyc8_Minv j m)
          (schur (f9_cyc8_gen (f9_cyc8_pairs m).1) (fun t => frob3 (f9_cyc8_gen (f9_cyc8_pairs m).2 t)) i)) := by
      funext i; exact (f9_cyc8_inv_eq j i).symm
    rw [hFunEq]
    exact inSpan_finSum (f9_cyc8_Minv j)
      (fun m => schur (f9_cyc8_gen (f9_cyc8_pairs m).1) (fun t => frob3 (f9_cyc8_gen (f9_cyc8_pairs m).2 t)))
      (fun m => InSpan.base ⟨_, _, hRowMem (f9_cyc8_pairs m).1,
        ⟨_, hRowMem (f9_cyc8_pairs m).2, rfl⟩, rfl⟩)

/-- **Theorem T3d (`gf9_disjunction_ceiling_and_separation`)**:
Over `𝔽₉ = 𝔽₃[i]/(i² + 1)`:
1. **Universal Disjunction Ceiling**: For ANY `n` and ANY CSS code `C_X ⊆ D` with full `C_X`-support,
   if **EITHER** `D * D = 𝔽₉^n` **OR** `D * D^{(3)} = 𝔽₉^n` holds, then EVERY strictly CSS-preserving
   local-diagonal gate `F(x) = ∑_i ∑_{k=0}^8 α_{i,k} x_i^k` satisfies `α_{i,5} = α_{i,7} = α_{i,8} = 0`
   for all `i` and is strictly Clifford (`IsDegLe2`).
2. **Two-Way Separation Witnesses**:
   - `f9_D6` (`3×6` Hermitian-SO): `D * D = 𝔽₉^6` AND `D * D^{(3)} ≠ 𝔽₉^6`;
   - `f9_cyc8` (`3×8` cyclic): `D * D ≠ 𝔽₉^8` AND `D * D^{(3)} = 𝔽₉^8`. -/
public theorem t3d_gf9_disjunction_ceiling_and_separation :
    (∀ {n : Nat} {CX D : Subspace GF9 n},
      (∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero) →
      ((∀ w, InSchurProd D.mem D.mem w) ∨ (∀ w, InSchurProd D.mem (frob3Img D.mem) w)) →
      ∀ α : Fin n → Fin 9 → GF9,
        StrictCSSPreserving CX D (localPolyPhase9 α) →
        (∀ j, α j ⟨5, by decide⟩ = rZero ∧ α j ⟨7, by decide⟩ = rZero ∧ α j ⟨8, by decide⟩ = rZero) ∧
        IsDegLe2 (R := GF9) vZero vAdd (localPolyPhase9 α)) ∧
    ((∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem f9_D6.mem w) ∧
     (¬ ∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem (frob3Img f9_D6.mem) w)) ∧
    ((¬ ∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem f9_cyc8_D.mem w) ∧
     (∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem (frob3Img f9_cyc8_D.mem) w)) := by
  refine ⟨?_, t3d_f9_D6_sep, t3d_f9_cyc8_sep⟩
  intro n CX D hSuppCX hDisj α hPres
  have h578 : ∀ j : Fin n, α j ⟨5, by decide⟩ = rZero ∧ α j ⟨7, by decide⟩ = rZero ∧ α j ⟨8, by decide⟩ = rZero :=
    hDisj.elim (fun hC => t3d_branch_classical hSuppCX hC α hPres) (fun hF => t3d_branch_frob3 hSuppCX hF α hPres)
  exact ⟨h578, gf9_degLe2_of_no_578 α (fun i => (h578 i).1) (fun i => (h578 i).2.1) (fun i => (h578 i).2.2)⟩

end SchurClifford.Pillar3

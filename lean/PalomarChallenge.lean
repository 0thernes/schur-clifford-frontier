module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-! Standalone Palomar Challenge contract for `schur-clifford-frontier` v1.1.0 (zero local imports). -/
namespace SchurClifford
public class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
public class CField (F : Type) extends CRing F where
  inv : F → F
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
section RingLemmas
variable {R : Type} [CRing R]
@[expose] public def rZero : R := CRing.zero
@[expose] public def rOne : R := CRing.one
@[expose] public def rAdd (a b : R) : R := CRing.add a b
@[expose] public def rNeg (a : R) : R := CRing.neg a
@[expose] public def rSub (a b : R) : R := CRing.add a (CRing.neg b)
@[expose] public def rMul (a b : R) : R := CRing.mul a b
@[expose] public def rPow (a : R) : Nat → R
  | 0 => rOne
  | k + 1 => rMul a (rPow a k)
@[expose] public def rNatMul : Nat → R → R
  | 0, _ => rZero
  | k + 1, a => rAdd a (rNatMul k a)
public theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := CRing.add_assoc a b c
public theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a := CRing.add_comm a b
public theorem rZero_add (a : R) : rAdd rZero a = a := CRing.zero_add a
public theorem rAdd_zero (a : R) : rAdd a rZero = a := by rw [rAdd_comm]; exact rZero_add a
public theorem rAdd_neg (a : R) : rAdd a (rNeg a) = rZero := CRing.add_neg a
public theorem rNeg_add (a : R) : rAdd (rNeg a) a = rZero := by rw [rAdd_comm]; exact rAdd_neg a
public theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := CRing.mul_assoc a b c
public theorem rMul_comm (a b : R) : rMul a b = rMul b a := CRing.mul_comm a b
public theorem rLeft_distrib (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) := CRing.left_distrib a b c
public theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by rw [rMul_comm (rAdd a b) c, rLeft_distrib, rMul_comm c a, rMul_comm c b]
public theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := congrArg (rAdd (rNeg a)) h; rw [← rAdd_assoc, ← rAdd_assoc, rNeg_add, rZero_add, rZero_add] at h1; exact h1
public theorem rMul_zero (a : R) : rMul a rZero = rZero := by apply rAdd_left_cancel (a := rMul a rZero); rw [← rLeft_distrib, rZero_add, rAdd_zero]
public theorem rZero_mul (a : R) : rMul rZero a = rZero := by rw [rMul_comm]; exact rMul_zero a
public theorem rAdd_swap4 (a b c d : R) : rAdd (rAdd a b) (rAdd c d) = rAdd (rAdd a c) (rAdd b d) := by rw [rAdd_assoc a b, ← rAdd_assoc b c d, rAdd_comm b c, rAdd_assoc c b d, ← rAdd_assoc a c]
@[expose] public def finSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => rZero
  | _ + 1 => rAdd (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))
public theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (rZero : R)) = rZero := by induction n with | zero => rfl | succ k ih => change rAdd rZero (finSum (fun (_ : Fin k) => (rZero : R))) = rZero; rw [rZero_add, ih]
public theorem finSum_add {n : Nat} (f g : Fin n → R) : finSum (fun i => rAdd (f i) (g i)) = rAdd (finSum f) (finSum g) := by induction n with | zero => exact (rZero_add rZero).symm | succ k ih => change rAdd (rAdd (f 0) (g 0)) (finSum (fun i => rAdd (f i.succ) (g i.succ))) = rAdd (rAdd (f 0) (finSum (fun i => f i.succ))) (rAdd (g 0) (finSum (fun i => g i.succ))); rw [ih, rAdd_swap4]
public theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) : finSum (fun i => rMul c (f i)) = rMul c (finSum f) := by induction n with | zero => exact (rMul_zero c).symm | succ k ih => change rAdd (rMul c (f 0)) (finSum (fun i => rMul c (f i.succ))) = rMul c (rAdd (f 0) (finSum (fun i => f i.succ))); rw [ih, rLeft_distrib]
public theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : finSum f = finSum g := by have heq : f = g := funext h; rw [heq]
public theorem finSum_eq_zero {n : Nat} (f : Fin n → R) (h : ∀ i, f i = rZero) : finSum f = rZero := by rw [finSum_congr h]; exact finSum_zero
end RingLemmas
@[expose] public def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)
@[expose] public def countPow2 (f : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if f lo then 1 else 0
  | d + 1, lo => countPow2 f d lo + countPow2 f d (lo + 2 ^ d)
section RingLemmas2
variable {R : Type} [CRing R]
@[expose] public def vZero {n : Nat} : Fin n → R := fun _ => rZero
@[expose] public def vAdd {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rAdd (u i) (v i)
@[expose] public def vNeg {n : Nat} (u : Fin n → R) : Fin n → R := fun i => rNeg (u i)
@[expose] public def vSub {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rSub (u i) (v i)
@[expose] public def vScale {n : Nat} (c : R) (u : Fin n → R) : Fin n → R := fun i => rMul c (u i)
@[expose] public def schur {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rMul (u i) (v i)
@[expose] public def dot {n : Nat} (u v : Fin n → R) : R := finSum (fun i => rMul (u i) (v i))
@[expose] public def basisVec {n : Nat} (i0 : Fin n) : Fin n → R :=
  fun i => if i = i0 then rOne else rZero
public theorem dot_symm {n : Nat} (u v : Fin n → R) : dot u v = dot v u := by apply finSum_congr; intro i; exact rMul_comm (u i) (v i)
public theorem dot_add_left {n : Nat} (u v w : Fin n → R) : dot (vAdd u v) w = rAdd (dot u w) (dot v w) := by unfold dot vAdd; rw [← finSum_add]; apply finSum_congr; intro i; exact rRight_distrib (u i) (v i) (w i)
public theorem dot_add_right {n : Nat} (u v w : Fin n → R) : dot u (vAdd v w) = rAdd (dot u v) (dot u w) := by rw [dot_symm, dot_add_left, dot_symm v u, dot_symm w u]
public theorem dot_scale_left {n : Nat} (c : R) (u v : Fin n → R) : dot (vScale c u) v = rMul c (dot u v) := by unfold dot vScale; rw [← finSum_mul_left]; apply finSum_congr; intro i; exact rMul_assoc c (u i) (v i)
public inductive InSpan {n : Nat} (S : (Fin n → R) → Prop) : (Fin n → R) → Prop where
  | zero : InSpan S vZero
  | base : ∀ {u}, S u → InSpan S u
  | add : ∀ {u v}, InSpan S u → InSpan S v → InSpan S (vAdd u v)
  | scale : ∀ (c : R) {u}, InSpan S u → InSpan S (vScale c u)
@[expose] public def InSchurProd {n : Nat} (S1 S2 : (Fin n → R) → Prop) : (Fin n → R) → Prop :=
  InSpan (fun w => ∃ u v, S1 u ∧ S2 v ∧ w = schur u v)
public structure Subspace (R : Type) [CRing R] (n : Nat) where
  mem : (Fin n → R) → Prop
  zero_mem : mem vZero
  add_mem : ∀ {u v}, mem u → mem v → mem (vAdd u v)
  scale_mem : ∀ (c : R) {u}, mem u → mem (vScale c u)
@[expose] public def localPowerPhase {n : Nat} (α : Fin n → R) (d : Nat) (x : Fin n → R) : R :=
  finSum (fun i => rMul (α i) (rPow (x i) d))
@[expose] public def StrictCSSPreserving {n : Nat} (CX D : Subspace R n)
    (F : (Fin n → R) → R) : Prop :=
  ∀ r c, D.mem r → CX.mem c → F (vAdd r c) = F r
@[expose] public def IsDegLe2 {V : Type} (vzero : V) (vadd : V → V → V) (F : V → R) : Prop :=
  ∃ (c : R) (L Q : V → R) (B : V → V → R),
    (∀ x, F x = rAdd c (rAdd (L x) (Q x))) ∧
    L vzero = rZero ∧
    Q vzero = rZero ∧
    (∀ x y, L (vadd x y) = rAdd (L x) (L y)) ∧
    (∀ x y, Q (vadd x y) = rAdd (rAdd (Q x) (Q y)) (B x y)) ∧
    (∀ x y z, B (vadd x y) z = rAdd (B x z) (B y z))
end RingLemmas2
@[expose, implicit_reducible] public def mkPrimeField (p : Nat) (hp : 1 < p) (invFn : Fin p → Fin p)
    (hInv : ∀ a : Fin p, a.val ≠ 0 → (a.val * (invFn a).val) % p = 1) : CField (Fin p) where
  zero := ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩
  one := ⟨1, hp⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  inv := invFn
  add_assoc a b c := by apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by apply Fin.ext; dsimp; rw [Nat.add_comm]
  zero_add a := by apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by apply Fin.ext; dsimp; rw [Nat.add_mod_mod]; have hle : a.val ≤ p := Nat.le_of_lt a.isLt; rw [Nat.add_sub_of_le hle, Nat.mod_self]
  mul_assoc a b c := by apply Fin.ext; dsimp; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by apply Fin.ext; dsimp; rw [Nat.mul_comm]
  one_mul a := by apply Fin.ext; dsimp; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by apply Fin.ext; dsimp; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  one_ne_zero := by intro h; have hv := congrArg Fin.val h; exact Nat.one_ne_zero hv
  mul_inv_cancel a ha := by apply Fin.ext; dsimp; have hnz : a.val ≠ 0 := fun hz => ha (Fin.ext hz); exact hInv a hnz
public instance instCFieldFin5 : CField (Fin 5) :=
  mkPrimeField 5 (by decide)
    (fun a => ⟨(a.val * a.val * a.val) % 5, Nat.mod_lt _ (by decide)⟩)
    (by decide)
public instance instCFieldFin11 : CField (Fin 11) :=
  mkPrimeField 11 (by decide)
    (fun a => ⟨(a.val ^ 9) % 11, Nat.mod_lt _ (by decide)⟩)
    (by decide)
public instance (priority := high) instNeZero5 : NeZero 5 := ⟨by decide⟩
public instance (priority := high) instNeZero11 : NeZero 11 := ⟨by decide⟩
end SchurClifford
namespace SchurClifford.Pillar1
open SchurClifford
section UniversalHGP
variable {F : Type} [CField F]
@[expose] public def hgpPack {r1 n1 r2 n2 : Nat}
    (u : Fin n1 → Fin n2 → F) (v : Fin r1 → Fin r2 → F) : Fin (n1 * n2 + r1 * r2) → F :=
  fun idx =>
    if h : idx.val < n1 * n2 then
      if hn2 : 0 < n2 then
        u ⟨idx.val / n2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm n1 n2))⟩
          ⟨idx.val % n2, Nat.mod_lt _ hn2⟩
      else rZero
    else
      let off := idx.val - n1 * n2
      if hr2 : 0 < r2 then
        have hoff : off < r1 * r2 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt
        v ⟨off / r2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff (Nat.mul_comm r1 r2))⟩
          ⟨off % r2, Nat.mod_lt _ hr2⟩
      else rZero
@[expose] public def hgpInDual {r1 n1 r2 n2 : Nat}
    (H1 : Fin r1 → Fin n1 → F) (H2 : Fin r2 → Fin n2 → F)
    (w : Fin (n1 * n2 + r1 * r2) → F) : Prop :=
  ∃ (u : Fin n1 → Fin n2 → F) (v : Fin r1 → Fin r2 → F),
    w = hgpPack u v ∧
    ∀ (i1 : Fin n1) (j2 : Fin r2),
      finSum (fun c2 : Fin n2 => rMul (u i1 c2) (H2 j2 c2)) =
      finSum (fun d1 : Fin r1 => rMul (H1 d1 i1) (v d1 j2))
@[expose] public def inKer {r2 n2 : Nat} (H2 : Fin r2 → Fin n2 → F) (k : Fin n2 → F) : Prop :=
  ∀ j2 : Fin r2, finSum (fun c2 : Fin n2 => rMul (k c2) (H2 j2 c2)) = rZero
@[expose] public def idxBlock1 {r1 n1 r2 n2 : Nat} (i1 : Fin n1) (j2 : Fin n2) :
    Fin (n1 * n2 + r1 * r2) :=
  ⟨i1.val * n2 + j2.val, by
    have h1 : i1.val * n2 + j2.val < n1 * n2 := by
      have hi : i1.val + 1 ≤ n1 := i1.isLt
      have hm : (i1.val + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j2.isLt _) hm
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)⟩
end UniversalHGP
@[expose] public def H_rep3 : Fin 2 → Fin 3 → Fin 5
  | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 4
@[expose] public def H_zcol : Fin 2 → Fin 3 → Fin 5
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 4
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
@[expose] public def H_dup : Fin 2 → Fin 3 → Fin 5
  | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 0
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 0
@[expose] public def H_id2 : Fin 2 → Fin 2 → Fin 5
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => 1
end SchurClifford.Pillar1
namespace SchurClifford.Pillar2
open SchurClifford
section UniversalDefectPromotion
variable {R : Type} [CRing R]
@[expose] public def InSchurDefect {n : Nat} (CX D : Subspace R n) (d : Nat)
    (α : Fin n → R) : Prop :=
  ∀ (c : Fin n → R), CX.mem c →
    ∀ (us : Fin (d - 1) → Fin n → R), (∀ t, D.mem (us t)) →
      finSum (fun i => rMul (α i) (rMul (c i) (Fin.foldl (d - 1) (fun acc t => rMul acc (us t i)) rOne))) = rZero
end UniversalDefectPromotion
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
end SchurClifford.Pillar2
namespace SchurClifford.Pillar3
open SchurClifford
public abbrev GF8 : Type := Fin 8
public theorem lt_7_8 : 7 < 8 := by decide
public theorem lt_5_9 : 5 < 9 := by decide
public theorem lt_7_9 : 7 < 9 := by decide
public theorem lt_8_9 : 8 < 9 := by decide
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
@[expose] public def frob2 (x : GF8) : GF8 := rMul x x
@[expose] public def frob2Img {n : Nat} (D : (Fin n → GF8) → Prop) : (Fin n → GF8) → Prop :=
  fun w => ∃ v, D v ∧ w = fun i => frob2 (v i)
@[expose] public def localPolyPhase8 {n : Nat} (α : Fin n → Fin 8 → GF8) (x : Fin n → GF8) : GF8 :=
  finSum (fun i : Fin n => finSum (fun k : Fin 8 => rMul (α i k) (rPow (x i) k.val)))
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
@[expose] public def frob3 (x : GF9) : GF9 := rPow x 3
@[expose] public def frob3Img {n : Nat} (D : (Fin n → GF9) → Prop) : (Fin n → GF9) → Prop :=
  fun w => ∃ v, D v ∧ w = fun i => frob3 (v i)
@[expose] public def localPolyPhase9 {n : Nat} (α : Fin n → Fin 9 → GF9) (x : Fin n → GF9) : GF9 :=
  finSum (fun i : Fin n => finSum (fun k : Fin 9 => rMul (α i k) (rPow (x i) k.val)))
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
end SchurClifford.Pillar3
namespace SchurClifford.Pillar4
open SchurClifford
section UniversalTwoLocal
variable {R : Type} [CRing R]
@[expose] public def unifQuad {n : Nat} (x : Fin n → R) : R := dot x x
@[expose] public def twoLocalEscape {n : Nat} (χ x : Fin n → R) : R :=
  rMul (dot x x) (dot χ x)
@[expose] public def twoLocalQuartic {n : Nat} (x : Fin n → R) : R :=
  rMul (dot x x) (dot x x)
@[expose] public def IsDegLe3 {V : Type} (vzero : V) (vadd : V → V → V) (F : V → R) : Prop :=
  ∀ z : V, IsDegLe2 (R := R) vzero vadd (fun x => rSub (F (vadd x z)) (F x))
end UniversalTwoLocal
public theorem mod4_triple_lt (a b c : Nat) : a % 4 + 4 * (b % 4) + 16 * (c % 4) < 64 :=
  Nat.add_lt_add_of_lt_of_le
    (Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a (by decide))
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ (Nat.mod_lt b (by decide)))))
    (Nat.mul_le_mul_left 16 (Nat.le_of_lt_succ (Nat.mod_lt c (by decide))))
@[expose] public def gNeg (x : Fin 64) : Fin 64 :=
  let a := (4 - x.val % 4) % 4
  let b := (4 - (x.val / 4) % 4) % 4
  let c := (4 - x.val / 16) % 4
  ⟨a + 4 * b + 16 * c, mod4_triple_lt (4 - x.val % 4) (4 - (x.val / 4) % 4) (4 - x.val / 16)⟩
@[expose] public def charVec (γ : Fin 64) : Fin 64 → Fin 5 := fun g =>
  let e := ((γ.val % 4) * (g.val % 4) + ((γ.val / 4) % 4) * ((g.val / 4) % 4) + (γ.val / 16) * (g.val / 16)) % 4
  rPow ⟨2, by decide⟩ e
@[expose] public def q3_A (i : Fin 4) : Fin 64 :=
  if i.val = 0 then ⟨1, by decide⟩
  else if i.val = 1 then ⟨4, by decide⟩
  else if i.val = 2 then ⟨16, by decide⟩
  else ⟨21, by decide⟩
@[expose] public def isInA (γ : Fin 64) : Bool :=
  γ.val == 1 || γ.val == 4 || γ.val == 16 || γ.val == 21
@[expose] public def isInNegA (γ : Fin 64) : Bool :=
  γ.val == 3 || γ.val == 12 || γ.val == 48 || γ.val == 63
@[expose] public def isLogicalMode (γ : Fin 64) : Bool :=
  !(isInA γ) && !(isInNegA γ)
@[expose] public def q3_CX : Subspace (Fin 5) 64 where
  mem x := ∃ c : Fin 4 → Fin 5, x = fun g => finSum (fun t : Fin 4 => rMul (c t) (charVec (q3_A t) g))
  zero_mem := ⟨fun _ => rZero, by funext g; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun t => rAdd (c1 t) (c2 t), by
      funext g; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro t; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun t => rMul s (c t), by
      funext g; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro t; exact (rMul_assoc _ _ _).symm⟩
@[expose] public def q3_D : Subspace (Fin 5) 64 where
  mem r := ∀ t : Fin 4, dot (charVec (q3_A t)) r = rZero
  zero_mem := fun _ => finSum_eq_zero _ (fun _ => rMul_zero _)
  add_mem := fun h1 h2 t => by rw [dot_add_right, h1 t, h2 t, rAdd_zero]
  scale_mem := fun s _ h t => by rw [dot_symm, dot_scale_left, dot_symm, h t, rMul_zero]
@[expose] public def hgp13_basis : Fin 7 → Fin 13 → Fin 5
  | 0, j => #[1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0][j.val]!
  | 1, j => #[0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0][j.val]!
  | 2, j => #[0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0][j.val]!
  | 3, j => #[0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0][j.val]!
  | 4, j => #[0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1][j.val]!
  | 5, j => #[0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4][j.val]!
  | 6, j => #[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][j.val]!
@[expose] public def hgp13_CX : Subspace (Fin 5) 13 where
  mem x := ∃ c : Fin 6 → Fin 5, x = fun j => finSum (fun a : Fin 6 => rMul (c a) (hgp13_basis ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun a => rAdd (c1 a) (c2 a), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro a; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun a => rMul s (c a), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro a; exact (rMul_assoc _ _ _).symm⟩
@[expose] public def hgp13_D : Subspace (Fin 5) 13 where
  mem x := ∃ c : Fin 7 → Fin 5, x = fun j => finSum (fun a : Fin 7 => rMul (c a) (hgp13_basis a j))
  zero_mem := ⟨fun _ => rZero, by funext j; symm; exact finSum_eq_zero _ (fun _ => rZero_mul _)⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun a => rAdd (c1 a) (c2 a), by
      funext j; change rAdd _ _ = _; rw [h1, h2]
      rw [← finSum_add]; apply finSum_congr; intro a; exact (rRight_distrib _ _ _).symm⟩
  scale_mem := fun s _ ⟨c, hc⟩ =>
    ⟨fun a => rMul s (c a), by
      funext j; change rMul _ _ = _; rw [hc]
      rw [← finSum_mul_left]; apply finSum_congr; intro a; exact (rMul_assoc _ _ _).symm⟩
@[expose] public def twoLocalCubic {n : Nat} (a : Fin n → Fin 5) (b : Fin n → Fin n → Fin 5)
    (x : Fin n → Fin 5) : Fin 5 :=
  rAdd (finSum (fun i : Fin n => rMul (a i) (rPow (x i) 3)))
       (finSum (fun i : Fin n => finSum (fun j : Fin n =>
         if i = j then rZero else rMul (b i j) (rMul (rPow (x i) 2) (x j)))))
end SchurClifford.Pillar4
namespace SchurClifford.Pillar5
@[expose] public def dot4 (a b : Nat) : Nat :=
  let x := a &&& b
  ((x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)) % 2
@[expose] public def evalQ (q x : Nat) : Nat :=
  let b0 := if (q % 2 = 1) && ((x &&& 3) = 3) then 1 else 0
  let b1 := if ((q / 2) % 2 = 1) && ((x &&& 5) = 5) then 1 else 0
  let b2 := if ((q / 4) % 2 = 1) && ((x &&& 6) = 6) then 1 else 0
  let b3 := if ((q / 8) % 2 = 1) && ((x &&& 9) = 9) then 1 else 0
  let b4 := if ((q / 16) % 2 = 1) && ((x &&& 10) = 10) then 1 else 0
  let b5 := if ((q / 32) % 2 = 1) && ((x &&& 12) = 12) then 1 else 0
  let b6 := if ((q / 64) % 2 = 1) && ((x &&& 7) = 7) then 1 else 0
  let b7 := if ((q / 128) % 2 = 1) && ((x &&& 11) = 11) then 1 else 0
  let b8 := if ((q / 256) % 2 = 1) && ((x &&& 13) = 13) then 1 else 0
  let b9 := if ((q / 512) % 2 = 1) && ((x &&& 14) = 14) then 1 else 0
  let b10 := if ((q / 1024) % 2 = 1) && ((x &&& 15) = 15) then 1 else 0
  (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10) % 2
public structure Aff4 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  b : Nat
  deriving DecidableEq, Repr
@[expose] public def applyAff (g : Aff4) (x : Nat) : Nat :=
  let y0 := dot4 g.r0 x
  let y1 := dot4 g.r1 x
  let y2 := dot4 g.r2 x
  let y3 := dot4 g.r3 x
  (y0 + 2 * y1 + 4 * y2 + 8 * y3) ^^^ g.b
@[expose] public def actP (g : Aff4) (p : Nat) : Nat :=
  let c := fun j =>
    let b0 := if ((g.r0 / (2^j)) % 2 = 1) && (p % 2 = 1) then 1 else 0
    let b1 := if ((g.r1 / (2^j)) % 2 = 1) && ((p / 2) % 2 = 1) then 1 else 0
    let b2 := if ((g.r2 / (2^j)) % 2 = 1) && ((p / 4) % 2 = 1) then 1 else 0
    let b3 := if ((g.r3 / (2^j)) % 2 = 1) && ((p / 8) % 2 = 1) then 1 else 0
    (b0 + b1 + b2 + b3) % 2
  c 0 + 2 * c 1 + 4 * c 2 + 8 * c 3
@[expose] public def anfQ (f : Nat → Nat) : Nat :=
  let v0 := f 0 % 2; let v1 := f 1 % 2; let v2 := f 2 % 2; let v3 := f 3 % 2
  let v4 := f 4 % 2; let v5 := f 5 % 2; let v6 := f 6 % 2; let v7 := f 7 % 2
  let v8 := f 8 % 2; let v9 := f 9 % 2; let v10 := f 10 % 2; let v11 := f 11 % 2
  let v12 := f 12 % 2; let v13 := f 13 % 2; let v14 := f 14 % 2; let v15 := f 15 % 2
  let c3 := (v0 + v1 + v2 + v3) % 2
  let c5 := (v0 + v1 + v4 + v5) % 2
  let c6 := (v0 + v2 + v4 + v6) % 2
  let c9 := (v0 + v1 + v8 + v9) % 2
  let c10 := (v0 + v2 + v8 + v10) % 2
  let c12 := (v0 + v4 + v8 + v12) % 2
  let c7 := (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7) % 2
  let c11 := (v0 + v1 + v2 + v3 + v8 + v9 + v10 + v11) % 2
  let c13 := (v0 + v1 + v4 + v5 + v8 + v9 + v12 + v13) % 2
  let c14 := (v0 + v2 + v4 + v6 + v8 + v10 + v12 + v14) % 2
  let c15 := (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15) % 2
  c3 + 2 * c5 + 4 * c6 + 8 * c9 + 16 * c10 + 32 * c12 +
  64 * c7 + 128 * c11 + 256 * c13 + 512 * c14 + 1024 * c15
@[expose] public def actQ (g : Aff4) (q : Nat) : Nat :=
  anfQ (fun x => evalQ q (applyAff g x))
@[expose] public def aglGen : Fin 5 → Aff4
  | 0 => ⟨2, 1, 4, 8, 0⟩
  | 1 => ⟨2, 4, 8, 1, 0⟩
  | 2 => ⟨3, 2, 4, 8, 0⟩
  | 3 => ⟨1, 2, 4, 8, 1⟩
  | 4 => ⟨8, 1, 2, 4, 0⟩
@[expose] public def qReps : Array Nat := #[0, 1, 12, 64, 72, 1024, 1025, 1036]
@[expose] public def qSizes : Array Nat := #[1, 35, 28, 120, 840, 16, 560, 448]
public inductive BTree where
  | L (v : Nat)
  | N (l r : BTree)
open BTree in
@[expose] public def BTree.get (idx : Nat) : BTree → Nat
  | L v => v
  | N l r => match idx % 2 with | 0 => l.get (idx / 2) | _ => r.get (idx / 2)
open BTree in section
@[expose] public def qSub0 : BTree := N (N (N (N (N (N (L 0) (L 5)) (N (L 99) (L 85))) (N (N (L 131) (L 133)) (N (L 211) (L 286)))) (N (N (N (L 75) (L 229)) (N (L 323) (L 342))) (N (N (L 291) (L 358)) (N (L 404) (L 486))))) (N (N (N (N (L 3) (L 141)) (N (L 267) (L 342))) (N (N (L 323) (L 390)) (N (L 468) (L 414)))) (N (N (N (L 355) (L 398)) (N (L 524) (L 406))) (N (N (L 484) (L 454)) (N (L 660) (L 543)))))) (N (N (N (N (N (L 161) (L 166)) (N (L 163) (L 214))) (N (N (L 219) (L 230)) (N (L 283) (L 221)))) (N (N (N (L 76) (L 230)) (N (L 324) (L 406))) (N (N (L 292) (L 454)) (N (L 411) (L 478))))) (N (N (N (N (L 292) (L 206)) (N (L 396) (L 342))) (N (N (L 452) (L 398)) (N (L 459) (L 478)))) (N (N (N (L 356) (L 335)) (N (L 612) (L 471))) (N (N (L 612) (L 399)) (N (L 604) (L 598))))))
@[expose] public def qSub1 : BTree := N (N (N (N (N (N (L 1) (L 6)) (N (L 100) (L 86))) (N (N (L 132) (L 134)) (N (L 212) (L 223)))) (N (N (N (L 139) (L 358)) (N (L 452) (L 462))) (N (N (L 420) (L 486)) (N (L 476) (L 543))))) (N (N (N (N (L 291) (L 206)) (N (L 268) (L 454))) (N (N (L 324) (L 422)) (N (L 540) (L 351)))) (N (N (N (L 419) (L 269)) (N (L 459) (L 406))) (N (N (L 483) (L 454)) (N (L 604) (L 670)))))) (N (N (N (N (N (L 98) (L 103)) (N (L 164) (L 151))) (N (N (L 220) (L 167)) (N (L 284) (L 222)))) (N (N (N (L 140) (L 295)) (N (L 388) (L 343))) (N (N (L 356) (L 391)) (N (L 540) (L 606))))) (N (N (N (N (L 356) (L 143)) (N (L 332) (L 279))) (N (N (L 388) (L 359)) (N (L 460) (L 542)))) (N (N (N (L 420) (L 270)) (N (L 516) (L 534))) (N (N (L 484) (L 550)) (N (L 603) (L 606))))))
@[expose] public def qSub2 : BTree := N (N (N (N (N (N (L 129) (L 134)) (N (L 164) (L 222))) (N (N (L 203) (L 198)) (N (L 260) (L 462)))) (N (N (N (L 140) (L 262)) (N (L 324) (L 287))) (N (N (L 356) (L 422)) (N (L 540) (L 479))))) (N (N (N (N (L 131) (L 270)) (N (L 332) (L 342))) (N (N (L 387) (L 261)) (N (L 395) (L 414)))) (N (N (N (L 420) (L 486)) (N (L 596) (L 407))) (N (N (L 419) (L 518)) (N (L 596) (L 646)))))) (N (N (N (N (N (L 201) (L 270)) (N (L 228) (L 270))) (N (N (L 283) (L 462)) (N (L 348) (L 286)))) (N (N (N (L 204) (L 334)) (N (L 476) (L 351))) (N (N (L 420) (L 454)) (N (L 468) (L 415))))) (N (N (N (N (L 356) (L 206)) (N (L 331) (L 278))) (N (N (L 516) (L 358)) (N (L 476) (L 414)))) (N (N (N (L 460) (L 335)) (N (L 596) (L 598))) (N (N (L 420) (L 399)) (N (L 532) (L 543))))))
@[expose] public def qSub3 : BTree := N (N (N (N (N (N (L 225) (L 294)) (N (L 228) (L 358))) (N (N (L 332) (L 230)) (N (L 412) (L 223)))) (N (N (N (L 204) (L 294)) (N (L 548) (L 287))) (N (N (L 355) (L 422)) (N (L 532) (L 590))))) (N (N (N (N (L 355) (L 486)) (N (L 396) (L 518))) (N (N (L 388) (L 326)) (N (L 396) (L 351)))) (N (N (N (L 484) (L 334)) (N (L 460) (L 407))) (N (N (L 548) (L 422)) (N (L 580) (L 527)))))) (N (N (N (N (N (L 162) (L 231)) (N (L 164) (L 287))) (N (N (L 412) (L 167)) (N (L 324) (L 294)))) (N (N (N (L 140) (L 359)) (N (L 516) (L 614))) (N (N (L 356) (L 359)) (N (L 548) (L 479))))) (N (N (N (N (L 420) (L 143)) (N (L 332) (L 215))) (N (N (L 452) (L 263)) (N (L 524) (L 518)))) (N (N (N (L 396) (L 270)) (N (L 524) (L 479))) (N (N (L 548) (L 550)) (N (L 644) (L 543))))))
@[expose] public def qSub4 : BTree := N (N (N (N (N (N (L 97) (L 102)) (N (L 267) (L 150))) (N (N (L 164) (L 166)) (N (L 212) (L 414)))) (N (N (N (L 196) (L 230)) (N (L 388) (L 342))) (N (N (L 292) (L 295)) (N (L 532) (L 415))))) (N (N (N (N (L 83) (L 270)) (N (L 331) (L 213))) (N (N (L 388) (L 390)) (N (L 403) (L 478)))) (N (N (N (L 484) (L 398)) (N (L 451) (L 470))) (N (N (L 548) (L 455)) (N (L 604) (L 606)))))) (N (N (N (N (N (L 257) (L 326)) (N (L 331) (L 406))) (N (N (L 220) (L 326)) (N (L 284) (L 222)))) (N (N (N (L 260) (L 390)) (N (L 452) (L 406))) (N (N (L 420) (L 359)) (N (L 412) (L 351))))) (N (N (N (N (L 356) (L 262)) (N (L 460) (L 278))) (N (N (L 411) (L 326)) (N (L 460) (L 478)))) (N (N (N (L 516) (L 391)) (N (L 452) (L 463))) (N (N (L 548) (L 598)) (N (L 580) (L 479))))))
@[expose] public def qSub5 : BTree := N (N (N (N (N (N (L 257) (L 342)) (N (L 268) (L 262))) (N (N (L 284) (L 414)) (N (L 348) (L 263)))) (N (N (N (L 260) (L 326)) (N (L 387) (L 398))) (N (N (L 548) (L 327)) (N (L 468) (L 646))))) (N (N (N (N (L 355) (L 462)) (N (L 332) (L 278))) (N (N (L 476) (L 470)) (N (L 404) (L 415)))) (N (N (N (L 548) (L 334)) (N (L 548) (L 470))) (N (N (L 524) (L 487)) (N (L 532) (L 543)))))) (N (N (N (N (N (L 194) (L 279)) (N (L 332) (L 199))) (N (N (L 196) (L 351)) (N (L 276) (L 326)))) (N (N (N (L 196) (L 391)) (N (L 388) (L 423))) (N (N (L 484) (L 646)) (N (L 532) (L 479))))) (N (N (N (N (L 420) (L 199)) (N (L 396) (L 215))) (N (N (L 412) (L 263)) (N (L 460) (L 478)))) (N (N (N (L 452) (L 326)) (N (L 580) (L 534))) (N (N (L 540) (L 527)) (N (L 596) (L 479))))))
@[expose] public def qSub6 : BTree := N (N (N (N (N (N (L 209) (L 286)) (N (L 212) (L 214))) (N (N (L 204) (L 262)) (N (L 275) (L 478)))) (N (N (N (L 284) (L 414)) (N (L 476) (L 279))) (N (N (L 484) (L 327)) (N (L 468) (L 598))))) (N (N (N (N (L 219) (L 414)) (N (L 396) (L 350))) (N (N (L 452) (L 334)) (N (L 396) (L 414)))) (N (N (N (L 484) (L 614)) (N (L 548) (L 415))) (N (N (L 548) (L 455)) (N (L 540) (L 543)))))) (N (N (N (N (N (L 273) (L 342)) (N (L 276) (L 342))) (N (N (L 284) (L 390)) (N (L 347) (L 350)))) (N (N (N (L 276) (L 406)) (N (L 468) (L 343))) (N (N (L 484) (L 391)) (N (L 476) (L 542))))) (N (N (N (N (L 420) (L 350)) (N (L 395) (L 286))) (N (N (L 475) (L 326)) (N (L 475) (L 349)))) (N (N (N (L 484) (L 479)) (N (L 604) (L 606))) (N (N (L 604) (L 646)) (N (L 539) (L 670))))))
@[expose] public def qSub7 : BTree := N (N (N (N (N (N (L 273) (L 406)) (N (L 276) (L 326))) (N (N (L 348) (L 278)) (N (L 404) (L 287)))) (N (N (N (L 348) (L 406)) (N (L 460) (L 279))) (N (N (L 484) (L 327)) (N (L 468) (L 479))))) (N (N (N (N (L 419) (L 606)) (N (L 460) (L 542))) (N (N (L 540) (L 526)) (N (L 524) (L 351)))) (N (N (N (L 548) (L 478)) (N (L 604) (L 415))) (N (N (L 612) (L 487)) (N (L 668) (L 550)))))) (N (N (N (N (N (L 210) (L 351)) (N (L 212) (L 263))) (N (N (L 260) (L 215)) (N (L 476) (L 342)))) (N (N (N (L 284) (L 479)) (N (L 452) (L 590))) (N (N (L 420) (L 662)) (N (L 475) (L 534))))) (N (N (N (N (L 484) (L 287)) (N (L 396) (L 223))) (N (N (L 476) (L 263)) (N (L 476) (L 414)))) (N (N (N (L 540) (L 414)) (N (L 612) (L 463))) (N (N (L 612) (L 527)) (N (L 652) (L 542))))))
@[expose] public def qSub8 : BTree := N (N (N (N (N (N (L 73) (L 78)) (N (L 204) (L 158))) (N (N (L 227) (L 294)) (N (L 324) (L 390)))) (N (N (N (L 195) (L 294)) (N (L 388) (L 342))) (N (N (L 355) (L 293)) (N (L 387) (L 478))))) (N (N (N (N (L 4) (L 142)) (N (L 268) (L 287))) (N (N (L 388) (L 486)) (N (L 524) (L 455)))) (N (N (N (L 356) (L 454)) (N (L 604) (L 351))) (N (N (L 483) (L 462)) (N (L 660) (L 670)))))) (N (N (N (N (N (L 321) (L 414)) (N (L 324) (L 326))) (N (N (L 283) (L 478)) (N (L 412) (L 350)))) (N (N (N (L 196) (L 390)) (N (L 387) (L 422))) (N (N (L 356) (L 294)) (N (L 388) (L 414))))) (N (N (N (N (L 356) (L 486)) (N (L 524) (L 391))) (N (N (L 452) (L 486)) (N (L 516) (L 415)))) (N (N (N (L 484) (L 399)) (N (L 596) (L 582))) (N (N (L 484) (L 423)) (N (L 580) (L 543))))))
@[expose] public def qSub9 : BTree := N (N (N (N (N (N (L 321) (L 390)) (N (L 332) (L 478))) (N (N (L 324) (L 390)) (N (L 468) (L 415)))) (N (N (N (L 259) (L 550)) (N (L 452) (L 526))) (N (N (L 484) (L 422)) (N (L 516) (L 415))))) (N (N (N (N (L 292) (L 326)) (N (L 396) (L 351))) (N (N (L 387) (L 486)) (N (L 532) (L 582)))) (N (N (N (L 420) (L 334)) (N (L 460) (L 351))) (N (N (L 484) (L 486)) (N (L 588) (L 543)))))) (N (N (N (N (N (L 322) (L 391)) (N (L 332) (L 391))) (N (N (L 412) (L 327)) (N (L 468) (L 478)))) (N (N (N (L 260) (L 327)) (N (L 516) (L 407))) (N (N (L 420) (L 359)) (N (L 452) (L 526))))) (N (N (N (N (L 356) (L 391)) (N (L 460) (L 518))) (N (N (L 548) (L 399)) (N (L 580) (L 415)))) (N (N (N (L 420) (L 462)) (N (L 580) (L 519))) (N (N (L 484) (L 462)) (N (L 612) (L 479))))))
@[expose] public def qSub10 : BTree := N (N (N (N (N (N (L 353) (L 422)) (N (L 324) (L 478))) (N (N (L 267) (L 486)) (N (L 340) (L 518)))) (N (N (N (L 356) (L 358)) (N (L 540) (L 351))) (N (N (L 420) (L 326)) (N (L 388) (L 415))))) (N (N (N (N (L 196) (L 422)) (N (L 460) (L 415))) (N (N (L 452) (L 358)) (N (L 452) (L 415)))) (N (N (N (L 419) (L 390)) (N (L 612) (L 470))) (N (N (L 420) (L 486)) (N (L 468) (L 543)))))) (N (N (N (N (N (L 385) (L 462)) (N (L 388) (L 454))) (N (N (L 347) (L 582)) (N (L 412) (L 542)))) (N (N (N (L 396) (L 390)) (N (L 388) (L 415))) (N (N (L 484) (L 526)) (N (L 516) (L 351))))) (N (N (N (N (L 420) (L 422)) (N (L 460) (L 391))) (N (N (L 516) (L 550)) (N (L 540) (L 415)))) (N (N (N (L 420) (L 399)) (N (L 588) (L 471))) (N (N (L 548) (L 399)) (N (L 596) (L 478))))))
@[expose] public def qSub11 : BTree := N (N (N (N (N (N (L 417) (L 486)) (N (L 420) (L 542))) (N (N (L 396) (L 486)) (N (L 340) (L 463)))) (N (N (N (L 396) (L 486)) (N (L 452) (L 479))) (N (N (L 419) (L 358)) (N (L 596) (L 590))))) (N (N (N (N (L 356) (L 454)) (N (L 468) (L 471))) (N (N (L 451) (L 390)) (N (L 580) (L 582)))) (N (N (N (L 483) (L 398)) (N (L 612) (L 470))) (N (N (L 547) (L 421)) (N (L 579) (L 606)))))) (N (N (N (N (N (L 354) (L 423)) (N (L 420) (L 479))) (N (N (L 476) (L 423)) (N (L 412) (L 550)))) (N (N (N (L 356) (L 423)) (N (L 516) (L 614))) (N (N (L 420) (L 359)) (N (L 532) (L 351))))) (N (N (N (N (L 420) (L 359)) (N (L 396) (L 582))) (N (N (L 612) (L 391)) (N (L 588) (L 415)))) (N (N (N (L 484) (L 462)) (N (L 523) (L 534))) (N (N (L 548) (L 422)) (N (L 580) (L 478))))))
@[expose] public def qSub12 : BTree := N (N (N (N (N (N (L 2) (L 7)) (N (L 268) (L 95))) (N (N (L 228) (L 199)) (N (L 276) (L 327)))) (N (N (N (L 260) (L 231)) (N (L 452) (L 287))) (N (N (L 356) (L 294)) (N (L 404) (L 478))))) (N (N (N (N (L 92) (L 207)) (N (L 332) (L 222))) (N (N (L 452) (L 327)) (N (L 516) (L 518)))) (N (N (N (L 404) (L 335)) (N (L 540) (L 534))) (N (N (L 612) (L 534)) (N (L 515) (L 606)))))) (N (N (N (N (N (L 258) (L 351)) (N (L 388) (L 263))) (N (N (L 284) (L 263)) (N (L 348) (L 287)))) (N (N (N (L 260) (L 327)) (N (L 452) (L 351))) (N (N (L 356) (L 390)) (N (L 404) (L 414))))) (N (N (N (N (L 292) (L 391)) (N (L 468) (L 422))) (N (N (L 476) (L 463)) (N (L 524) (L 542)))) (N (N (N (L 532) (L 582)) (N (L 516) (L 471))) (N (N (L 612) (L 455)) (N (L 516) (L 479))))))
@[expose] public def qSub13 : BTree := N (N (N (N (N (N (L 258) (L 327)) (N (L 268) (L 415))) (N (N (L 260) (L 327)) (N (L 404) (L 582)))) (N (N (N (L 324) (L 263)) (N (L 460) (L 343))) (N (N (L 548) (L 390)) (N (L 580) (L 487))))) (N (N (N (N (L 356) (L 263)) (N (L 332) (L 414))) (N (N (L 452) (L 327)) (N (L 516) (L 479)))) (N (N (N (L 468) (L 271)) (N (L 532) (L 406))) (N (N (L 548) (L 454)) (N (L 532) (L 543)))))) (N (N (N (N (N (L 513) (L 670)) (N (L 388) (L 582))) (N (N (L 348) (L 670)) (N (L 404) (L 415)))) (N (N (N (L 260) (L 646)) (N (L 451) (L 646))) (N (N (L 484) (L 455)) (N (L 516) (L 462))))) (N (N (N (N (L 356) (L 606)) (N (L 460) (L 455))) (N (N (L 451) (L 598)) (N (L 596) (L 550)))) (N (N (N (L 468) (L 455)) (N (L 660) (L 486))) (N (N (L 612) (L 390)) (N (L 532) (L 479))))))
@[expose] public def qSub14 : BTree := N (N (N (N (N (N (L 194) (L 263)) (N (L 324) (L 279))) (N (N (L 268) (L 199)) (N (L 404) (L 391)))) (N (N (N (L 260) (L 415)) (N (L 516) (L 406))) (N (N (L 484) (L 390)) (N (L 452) (L 479))))) (N (N (N (N (L 284) (L 359)) (N (L 460) (L 478))) (N (N (L 516) (L 327)) (N (L 460) (L 486)))) (N (N (N (L 548) (L 479)) (N (L 516) (L 415))) (N (N (L 484) (L 462)) (N (L 532) (L 543)))))) (N (N (N (N (N (L 322) (L 327)) (N (L 388) (L 327))) (N (N (L 348) (L 391)) (N (L 476) (L 287)))) (N (N (N (L 324) (L 479)) (N (L 452) (L 470))) (N (N (L 548) (L 454)) (N (L 516) (L 415))))) (N (N (N (N (L 356) (L 391)) (N (L 524) (L 454))) (N (N (L 540) (L 327)) (N (L 540) (L 414)))) (N (N (N (L 548) (L 582)) (N (L 515) (L 678))) (N (N (L 604) (L 455)) (N (L 604) (L 542))))))
@[expose] public def qSub15 : BTree := N (N (N (N (N (N (L 322) (L 391)) (N (L 388) (L 471))) (N (N (L 324) (L 391)) (N (L 404) (L 598)))) (N (N (N (L 324) (L 391)) (N (L 516) (L 534))) (N (N (L 548) (L 390)) (N (L 451) (L 654))))) (N (N (N (N (L 420) (L 391)) (N (L 532) (L 518))) (N (N (L 516) (L 327)) (N (L 596) (L 479)))) (N (N (N (L 612) (L 423)) (N (L 652) (L 415))) (N (N (L 580) (L 398)) (N (L 588) (L 606)))))) (N (N (N (N (N (L 577) (L 662)) (N (L 420) (L 646))) (N (N (L 412) (L 670)) (N (L 476) (L 479)))) (N (N (N (L 260) (L 654)) (N (L 580) (L 471))) (N (N (L 484) (L 407)) (N (L 452) (L 415))))) (N (N (N (N (L 420) (L 670)) (N (L 460) (L 415))) (N (N (L 515) (L 670)) (N (L 580) (L 478)))) (N (N (N (L 516) (L 455)) (N (L 612) (L 463))) (N (N (L 604) (L 390)) (N (L 668) (L 542))))))
@[expose] public def qSub16 : BTree := N (N (N (N (N (N (L 129) (L 134)) (N (L 227) (L 214))) (N (N (L 228) (L 198)) (N (L 276) (L 350)))) (N (N (N (L 147) (L 294)) (N (L 403) (L 277))) (N (N (L 356) (L 390)) (N (L 339) (L 486))))) (N (N (N (N (L 68) (L 198)) (N (L 332) (L 406))) (N (N (L 324) (L 327)) (N (L 596) (L 415)))) (N (N (N (L 420) (L 398)) (N (L 483) (L 470))) (N (N (L 612) (L 391)) (N (L 596) (L 670)))))) (N (N (N (N (N (L 289) (L 358)) (N (L 291) (L 406))) (N (N (L 284) (L 294)) (N (L 348) (L 286)))) (N (N (N (L 148) (L 358)) (N (L 404) (L 278))) (N (N (L 347) (L 454)) (N (L 340) (L 414))))) (N (N (N (N (L 356) (L 486)) (N (L 396) (L 534))) (N (N (L 548) (L 359)) (N (L 460) (L 415)))) (N (N (N (L 548) (L 423)) (N (L 532) (L 471))) (N (N (L 548) (L 526)) (N (L 524) (L 543))))))
@[expose] public def qSub17 : BTree := N (N (N (N (N (N (L 265) (L 334)) (N (L 292) (L 334))) (N (N (L 332) (L 462)) (N (L 404) (L 415)))) (N (N (N (L 211) (L 462)) (N (L 532) (L 406))) (N (N (L 412) (L 534)) (N (L 468) (L 479))))) (N (N (N (N (L 268) (L 270)) (N (L 331) (L 470))) (N (N (L 452) (L 335)) (N (L 524) (L 550)))) (N (N (N (L 484) (L 390)) (N (L 484) (L 406))) (N (N (L 484) (L 391)) (N (L 548) (L 607)))))) (N (N (N (N (N (L 290) (L 343)) (N (L 356) (L 271))) (N (N (L 332) (L 359)) (N (L 404) (L 462)))) (N (N (N (L 212) (L 295)) (N (L 468) (L 343))) (N (N (L 476) (L 455)) (N (L 404) (L 542))))) (N (N (N (N (L 356) (L 335)) (N (L 460) (L 471))) (N (N (L 516) (L 486)) (N (L 524) (L 455)))) (N (N (N (L 452) (L 486)) (N (L 516) (L 406))) (N (N (L 548) (L 463)) (N (L 604) (L 543))))))
@[expose] public def qSub18 : BTree := N (N (N (N (N (N (L 66) (L 71)) (N (L 228) (L 159))) (N (N (L 268) (L 135)) (N (L 340) (L 287)))) (N (N (N (L 220) (L 231)) (N (L 412) (L 350))) (N (N (L 420) (L 359)) (N (L 452) (L 518))))) (N (N (N (N (L 132) (L 207)) (N (L 396) (L 279))) (N (N (L 388) (L 262)) (N (L 468) (L 478)))) (N (N (N (L 468) (L 335)) (N (L 524) (L 534))) (N (N (L 548) (L 590)) (N (L 467) (L 646)))))) (N (N (N (N (N (L 226) (L 295)) (N (L 292) (L 207))) (N (N (L 348) (L 231)) (N (L 412) (L 223)))) (N (N (N (L 204) (L 295)) (N (L 388) (L 334))) (N (N (L 412) (L 423)) (N (L 452) (L 478))))) (N (N (N (N (L 292) (L 351)) (N (L 396) (L 415))) (N (N (L 484) (L 422)) (N (L 532) (L 478)))) (N (N (N (L 532) (L 526)) (N (L 548) (L 407))) (N (N (L 484) (L 463)) (N (L 468) (L 543))))))
@[expose] public def qSub19 : BTree := N (N (N (N (N (N (L 202) (L 271)) (N (L 228) (L 271))) (N (N (L 268) (L 359)) (N (L 404) (L 550)))) (N (N (N (L 284) (L 231)) (N (L 484) (L 358))) (N (N (L 420) (L 391)) (N (L 532) (L 415))))) (N (N (N (N (L 332) (L 207)) (N (L 396) (L 279))) (N (N (L 388) (L 398)) (N (L 460) (L 487)))) (N (N (N (L 532) (L 335)) (N (L 532) (L 406))) (N (N (L 580) (L 454)) (N (L 612) (L 527)))))) (N (N (N (N (N (L 481) (L 614)) (N (L 292) (L 614))) (N (N (L 348) (L 526)) (N (L 476) (L 415)))) (N (N (N (L 220) (L 590)) (N (L 532) (L 415))) (N (N (L 411) (L 590)) (N (L 468) (L 486))))) (N (N (N (N (L 420) (L 550)) (N (L 395) (L 598))) (N (N (L 516) (L 423)) (N (L 588) (L 542)))) (N (N (N (L 468) (L 423)) (N (L 596) (L 342))) (N (N (L 612) (L 518)) (N (L 596) (L 543))))))
@[expose] public def qSub20 : BTree := N (N (N (N (N (N (L 289) (L 358)) (N (L 323) (L 406))) (N (N (L 292) (L 422)) (N (L 340) (L 478)))) (N (N (N (L 276) (L 294)) (N (L 468) (L 278))) (N (N (L 484) (L 295)) (N (L 340) (L 415))))) (N (N (N (N (L 148) (L 358)) (N (L 396) (L 278))) (N (N (L 516) (L 359)) (N (L 404) (L 415)))) (N (N (N (L 403) (L 334)) (N (L 452) (L 470))) (N (N (L 612) (L 518)) (N (L 532) (L 479)))))) (N (N (N (N (N (L 353) (L 486)) (N (L 387) (L 534))) (N (N (L 348) (L 422)) (N (L 412) (L 478)))) (N (N (N (L 340) (L 358)) (N (L 532) (L 470))) (N (N (L 348) (L 359)) (N (L 468) (L 351))))) (N (N (N (N (L 420) (L 486)) (N (L 460) (L 534))) (N (N (L 412) (L 359)) (N (L 596) (L 415)))) (N (N (N (L 404) (L 423)) (N (L 580) (L 407))) (N (N (L 540) (L 471)) (N (L 660) (L 518))))))
@[expose] public def qSub21 : BTree := N (N (N (N (N (N (L 329) (L 398)) (N (L 332) (L 470))) (N (N (L 332) (L 462)) (N (L 404) (L 463)))) (N (N (N (L 340) (L 398)) (N (L 467) (L 406))) (N (N (L 420) (L 407)) (N (L 596) (L 678))))) (N (N (N (N (L 340) (L 398)) (N (L 395) (L 342))) (N (N (L 516) (L 407)) (N (L 524) (L 542)))) (N (N (N (L 467) (L 334)) (N (L 523) (L 341))) (N (N (L 540) (L 518)) (N (L 531) (L 606)))))) (N (N (N (N (N (L 394) (L 399)) (N (L 396) (L 463))) (N (N (L 412) (L 519)) (N (L 476) (L 542)))) (N (N (N (L 276) (L 487)) (N (L 468) (L 423))) (N (N (L 484) (L 646)) (N (L 532) (L 415))))) (N (N (N (N (L 420) (L 399)) (N (L 524) (L 335))) (N (N (L 452) (L 534)) (N (L 604) (L 415)))) (N (N (N (L 468) (L 486)) (N (L 596) (L 342))) (N (N (L 539) (L 582)) (N (L 532) (L 518))))))
@[expose] public def qSub22 : BTree := N (N (N (N (N (N (L 146) (L 223)) (N (L 276) (L 151))) (N (N (L 292) (L 215)) (N (L 340) (L 351)))) (N (N (N (L 212) (L 351)) (N (L 404) (L 342))) (N (N (L 484) (L 454)) (N (L 404) (L 479))))) (N (N (N (N (L 220) (L 295)) (N (L 460) (L 287))) (N (N (L 460) (L 422)) (N (L 532) (L 478)))) (N (N (N (L 476) (L 479)) (N (L 516) (L 542))) (N (N (L 476) (L 455)) (N (L 524) (L 479)))))) (N (N (N (N (N (L 274) (L 279)) (N (L 340) (L 343))) (N (N (L 348) (L 279)) (N (L 412) (L 287)))) (N (N (N (L 276) (L 415)) (N (L 540) (L 406))) (N (N (L 420) (L 518)) (N (L 468) (L 415))))) (N (N (N (N (L 356) (L 343)) (N (L 460) (L 271))) (N (N (L 476) (L 422)) (N (L 524) (L 350)))) (N (N (N (L 540) (L 526)) (N (L 668) (L 415))) (N (N (L 475) (L 726)) (N (L 644) (L 582))))))
@[expose] public def qSub23 : BTree := N (N (N (N (N (N (L 274) (L 335)) (N (L 276) (L 335))) (N (N (L 332) (L 407)) (N (L 340) (L 598)))) (N (N (N (L 276) (L 351)) (N (L 524) (L 342))) (N (N (L 484) (L 470)) (N (L 403) (L 662))))) (N (N (N (N (L 412) (L 351)) (N (L 460) (L 287))) (N (N (L 580) (L 462)) (N (L 524) (L 479)))) (N (N (N (L 540) (L 359)) (N (L 540) (L 414))) (N (N (L 604) (L 455)) (N (L 676) (L 550)))))) (N (N (N (N (N (L 529) (L 590)) (N (L 340) (L 662))) (N (N (L 412) (L 614)) (N (L 412) (L 479)))) (N (N (N (L 212) (L 590)) (N (L 524) (L 407))) (N (N (L 540) (L 407)) (N (L 404) (L 415))))) (N (N (N (N (L 484) (L 590)) (N (L 459) (L 606))) (N (N (L 476) (L 463)) (N (L 540) (L 478)))) (N (N (N (L 476) (L 423)) (N (L 604) (L 350))) (N (N (L 604) (L 527)) (N (L 588) (L 478))))))
@[expose] public def qSub24 : BTree := N (N (N (N (N (N (L 145) (L 222)) (N (L 276) (L 150))) (N (N (L 292) (L 198)) (N (L 275) (L 358)))) (N (N (N (L 283) (L 414)) (N (L 476) (L 350))) (N (N (L 420) (L 358)) (N (L 468) (L 350))))) (N (N (N (N (L 156) (L 286)) (N (L 404) (L 279))) (N (N (L 452) (L 327)) (N (L 532) (L 598)))) (N (N (N (L 476) (L 550)) (N (L 484) (L 343))) (N (N (L 548) (L 391)) (N (L 612) (L 543)))))) (N (N (N (N (N (L 353) (L 406)) (N (L 404) (L 422))) (N (N (L 348) (L 422)) (N (L 347) (L 286)))) (N (N (N (L 284) (L 486)) (N (L 475) (L 422))) (N (N (L 411) (L 422)) (N (L 475) (L 349))))) (N (N (N (N (L 356) (L 486)) (N (L 396) (L 471))) (N (N (L 452) (L 423)) (N (L 540) (L 606)))) (N (N (N (L 524) (L 487)) (N (L 604) (L 582))) (N (N (L 548) (L 526)) (N (L 603) (L 598))))))
@[expose] public def qSub25 : BTree := N (N (N (N (N (N (L 329) (L 414)) (N (L 404) (L 334))) (N (N (L 396) (L 390)) (N (L 404) (L 399)))) (N (N (N (L 347) (L 606)) (N (L 540) (L 606))) (N (N (L 476) (L 526)) (N (L 540) (L 415))))) (N (N (N (N (L 348) (L 398)) (N (L 404) (L 343))) (N (N (L 484) (L 335)) (N (L 532) (L 551)))) (N (N (N (L 540) (L 478)) (N (L 596) (L 343))) (N (N (L 612) (L 391)) (N (L 604) (L 478)))))) (N (N (N (N (N (L 402) (L 423)) (N (L 404) (L 455))) (N (N (L 396) (L 407)) (N (L 476) (L 462)))) (N (N (N (L 348) (L 479)) (N (L 604) (L 415))) (N (N (L 540) (L 359)) (N (L 604) (L 478))))) (N (N (N (N (L 420) (L 535)) (N (L 460) (L 582))) (N (N (L 516) (L 550)) (N (L 523) (L 598)))) (N (N (N (L 540) (L 550)) (N (L 652) (L 527))) (N (N (L 604) (L 463)) (N (L 604) (L 542))))))
@[expose] public def qSub26 : BTree := N (N (N (N (N (N (L 130) (L 199)) (N (L 260) (L 287))) (N (N (L 332) (L 135)) (N (L 324) (L 327)))) (N (N (N (L 412) (L 295)) (N (L 452) (L 414))) (N (N (L 484) (L 295)) (N (L 516) (L 526))))) (N (N (N (N (L 132) (L 359)) (N (L 460) (L 470))) (N (N (L 388) (L 262)) (N (L 532) (L 487)))) (N (N (N (L 484) (L 335)) (N (L 548) (L 407))) (N (N (L 548) (L 462)) (N (L 548) (L 543)))))) (N (N (N (N (N (L 354) (L 359)) (N (L 324) (L 423))) (N (N (L 412) (L 423)) (N (L 412) (L 223)))) (N (N (N (L 420) (L 359)) (N (L 476) (L 454))) (N (N (L 476) (L 359)) (N (L 476) (L 414))))) (N (N (N (N (L 356) (L 471)) (N (L 460) (L 470))) (N (N (L 516) (L 486)) (N (L 604) (L 479)))) (N (N (N (L 484) (L 614)) (N (L 547) (L 646))) (N (N (L 540) (L 463)) (N (L 604) (L 542))))))
@[expose] public def qSub27 : BTree := N (N (N (N (N (N (L 330) (L 423)) (N (L 420) (L 479))) (N (N (L 332) (L 327)) (N (L 388) (L 550)))) (N (N (N (L 476) (L 399)) (N (L 540) (L 550))) (N (N (L 484) (L 295)) (N (L 596) (L 415))))) (N (N (N (N (L 332) (L 423)) (N (L 396) (L 534))) (N (N (L 548) (L 398)) (N (L 459) (L 662)))) (N (N (N (L 548) (L 335)) (N (L 580) (L 407))) (N (N (L 548) (L 454)) (N (L 596) (L 478)))))) (N (N (N (N (N (L 545) (L 614)) (N (L 356) (L 614))) (N (N (L 412) (L 606)) (N (L 476) (L 399)))) (N (N (N (L 412) (L 654)) (N (L 548) (L 463))) (N (N (L 475) (L 590)) (N (L 668) (L 422))))) (N (N (N (N (L 388) (L 590)) (N (L 468) (L 407))) (N (N (L 580) (L 471)) (N (L 540) (L 479)))) (N (N (N (L 548) (L 487)) (N (L 548) (L 551))) (N (N (L 612) (L 526)) (N (L 612) (L 478))))))
@[expose] public def qSub28 : BTree := N (N (N (N (N (N (L 82) (L 159)) (N (L 340) (L 87))) (N (N (L 228) (L 279)) (N (L 276) (L 295)))) (N (N (N (L 348) (L 231)) (N (L 540) (L 279))) (N (N (L 420) (L 358)) (N (L 468) (L 478))))) (N (N (N (N (L 84) (L 351)) (N (L 340) (L 214))) (N (N (L 516) (L 518)) (N (L 468) (L 479)))) (N (N (N (L 412) (L 271)) (N (L 532) (L 518))) (N (N (L 540) (L 455)) (N (L 596) (L 479)))))) (N (N (N (N (N (L 290) (L 343)) (N (L 452) (L 359))) (N (N (L 284) (L 343)) (N (L 348) (L 263)))) (N (N (N (L 348) (L 295)) (N (L 540) (L 343))) (N (N (L 412) (L 422)) (N (L 476) (L 350))))) (N (N (N (N (L 356) (L 471)) (N (L 460) (L 486))) (N (N (L 540) (L 518)) (N (L 532) (L 415)))) (N (N (N (L 484) (L 654)) (N (L 580) (L 479))) (N (N (L 539) (L 590)) (N (L 596) (L 526))))))
@[expose] public def qSub29 : BTree := N (N (N (N (N (N (L 266) (L 351)) (N (L 340) (L 271))) (N (N (L 332) (L 407)) (N (L 340) (L 582)))) (N (N (N (L 412) (L 335)) (N (L 524) (L 351))) (N (N (L 484) (L 462)) (N (L 532) (L 487))))) (N (N (N (N (L 268) (L 335)) (N (L 468) (L 406))) (N (N (L 452) (L 534)) (N (L 467) (L 614)))) (N (N (N (L 476) (L 271)) (N (L 524) (L 414))) (N (N (L 540) (L 423)) (N (L 644) (L 542)))))) (N (N (N (N (N (L 593) (L 662)) (N (L 452) (L 646))) (N (N (L 332) (L 646)) (N (L 412) (L 463)))) (N (N (N (L 348) (L 718)) (N (L 539) (L 646))) (N (N (L 548) (L 551)) (N (L 596) (L 478))))) (N (N (N (N (L 356) (L 598)) (N (L 524) (L 471))) (N (N (L 540) (L 471)) (N (L 524) (L 415)))) (N (N (N (L 476) (L 487)) (N (L 668) (L 486))) (N (N (L 540) (L 487)) (N (L 668) (L 542))))))
@[expose] public def qSub30 : BTree := N (N (N (N (N (N (L 401) (L 542)) (N (L 324) (L 470))) (N (N (L 268) (L 518)) (N (L 339) (L 598)))) (N (N (N (L 348) (L 478)) (N (L 532) (L 343))) (N (N (L 524) (L 343)) (N (L 532) (L 542))))) (N (N (N (N (L 220) (L 542)) (N (L 532) (L 407))) (N (N (L 532) (L 407)) (N (L 524) (L 422)))) (N (N (N (L 475) (L 534)) (N (L 580) (L 454))) (N (N (L 548) (L 398)) (N (L 596) (L 479)))))) (N (N (N (N (N (L 465) (L 534)) (N (L 388) (L 534))) (N (N (L 348) (L 582)) (N (L 411) (L 606)))) (N (N (N (L 412) (L 534)) (N (L 540) (L 407))) (N (N (L 484) (L 407)) (N (L 540) (L 478))))) (N (N (N (N (L 292) (L 534)) (N (L 516) (L 487))) (N (N (L 476) (L 407)) (N (L 604) (L 350)))) (N (N (N (L 476) (L 463)) (N (L 516) (L 479))) (N (N (L 476) (L 487)) (N (L 540) (L 542))))))
@[expose] public def qSub31 : BTree := N (N (N (N (N (N (L 465) (L 606)) (N (L 324) (L 534))) (N (N (L 268) (L 534)) (N (L 468) (L 487)))) (N (N (N (L 412) (L 598)) (N (L 524) (L 391))) (N (N (L 524) (L 343)) (N (L 532) (L 479))))) (N (N (N (N (L 412) (L 598)) (N (L 460) (L 479))) (N (N (L 516) (L 407)) (N (L 460) (L 463)))) (N (N (N (L 539) (L 542)) (N (L 588) (L 478))) (N (N (L 604) (L 398)) (N (L 668) (L 478)))))) (N (N (N (N (N (L 402) (L 543)) (N (L 388) (L 471))) (N (N (L 348) (L 471)) (N (L 540) (L 598)))) (N (N (N (L 348) (L 535)) (N (L 596) (L 734))) (N (N (L 604) (L 654)) (N (L 539) (L 470))))) (N (N (N (N (L 420) (L 479)) (N (L 532) (L 670))) (N (N (L 604) (L 710)) (N (L 539) (L 478)))) (N (N (N (L 540) (L 606)) (N (L 587) (L 542))) (N (N (L 603) (L 550)) (N (L 667) (L 477))))))
@[expose] public def qDataTree : BTree := N (N (N (N (N (qSub0) (qSub16)) (N (qSub8) (qSub24))) (N (N (qSub4) (qSub20)) (N (qSub12) (qSub28)))) (N (N (N (qSub2) (qSub18)) (N (qSub10) (qSub26))) (N (N (qSub6) (qSub22)) (N (qSub14) (qSub30))))) (N (N (N (N (qSub1) (qSub17)) (N (qSub9) (qSub25))) (N (N (qSub5) (qSub21)) (N (qSub13) (qSub29)))) (N (N (N (qSub3) (qSub19)) (N (qSub11) (qSub27))) (N (N (qSub7) (qSub23)) (N (qSub15) (qSub31)))))
end
@[expose] public def qOrb (q : Nat) : Nat := qDataTree.get q % 8
@[expose] public def fiberTbl : Array (Array (Nat × (Nat × Nat × Nat × Nat) × Nat)) := #[
  #[(0, (1, 2, 4, 8), 0), (8, (1, 2, 4, 8), 0), (8, (2, 1, 4, 8), 0), (8, (3, 2, 4, 8), 0), (8, (8, 2, 1, 4), 0), (8, (3, 8, 2, 4), 0), (8, (8, 3, 2, 4), 0), (8, (11, 8, 2, 4), 0), (8, (4, 8, 2, 1), 0), (8, (2, 4, 8, 3), 0), (8, (4, 3, 8, 2), 0), (8, (6, 4, 8, 3), 0), (8, (4, 8, 3, 2), 0), (8, (11, 4, 8, 2), 0), (8, (4, 11, 8, 2), 0), (8, (15, 4, 8, 2), 0)],
  #[(1, (1, 2, 4, 8), 0), (9, (1, 2, 4, 8), 0), (9, (2, 1, 4, 8), 0), (9, (3, 2, 4, 8), 0), (10, (1, 2, 4, 8), 0), (10, (1, 2, 5, 8), 0), (10, (2, 1, 5, 8), 0), (10, (3, 2, 5, 8), 0), (10, (1, 2, 8, 4), 0), (10, (1, 2, 8, 5), 0), (10, (2, 1, 8, 5), 0), (10, (3, 2, 8, 5), 0), (10, (1, 2, 12, 8), 0), (10, (2, 1, 14, 8), 0), (10, (1, 2, 14, 8), 0), (10, (3, 1, 14, 8), 0)],
  #[(2, (1, 2, 4, 8), 0), (11, (1, 2, 4, 8), 0), (11, (4, 1, 8, 2), 0), (11, (3, 2, 12, 8), 0), (11, (4, 8, 1, 2), 0), (11, (3, 12, 2, 8), 0), (11, (4, 9, 8, 2), 0), (11, (3, 14, 12, 8), 0), (11, (8, 4, 2, 1), 0), (11, (8, 2, 4, 9), 0), (11, (12, 3, 8, 2), 0), (11, (10, 2, 13, 9), 0), (11, (12, 8, 3, 2), 0), (11, (12, 8, 3, 14), 0), (11, (12, 8, 11, 2), 0), (11, (13, 14, 10, 8), 0)],
  #[(3, (1, 2, 4, 8), 0), (12, (1, 2, 4, 8), 0), (12, (2, 1, 4, 8), 0), (12, (3, 2, 4, 8), 1), (12, (2, 4, 1, 8), 0), (12, (2, 4, 3, 8), 4), (12, (2, 5, 4, 8), 2), (12, (7, 4, 2, 8), 0), (15, (1, 2, 4, 8), 0), (15, (1, 2, 4, 9), 0), (15, (2, 1, 4, 9), 0), (15, (3, 2, 4, 9), 1), (15, (2, 4, 1, 9), 0), (15, (1, 2, 4, 13), 0), (15, (2, 5, 4, 9), 2), (15, (7, 2, 4, 9), 0)],
  #[(4, (1, 2, 4, 8), 0), (13, (1, 2, 4, 8), 0), (14, (1, 2, 4, 8), 0), (14, (1, 3, 4, 8), 2), (14, (1, 4, 2, 8), 0), (14, (1, 4, 3, 8), 4), (14, (1, 6, 4, 8), 2), (14, (1, 7, 4, 8), 0), (16, (1, 2, 4, 8), 0), (16, (1, 2, 4, 9), 0), (16, (1, 2, 6, 10), 0), (16, (1, 2, 4, 11), 4), (16, (1, 6, 2, 10), 0), (16, (1, 6, 4, 13), 0), (16, (1, 4, 6, 10), 2), (16, (1, 5, 6, 10), 0)],
  #[(5, (1, 2, 4, 8), 0), (17, (1, 2, 4, 8), 0), (17, (2, 1, 4, 8), 0), (17, (3, 2, 4, 8), 1), (17, (8, 2, 1, 4), 0), (17, (3, 8, 2, 4), 1), (17, (8, 3, 2, 4), 2), (17, (11, 8, 2, 4), 0), (17, (4, 8, 2, 1), 0), (17, (2, 4, 8, 3), 8), (17, (4, 3, 8, 2), 2), (17, (7, 4, 8, 2), 0), (17, (4, 8, 3, 2), 4), (17, (11, 4, 8, 2), 0), (17, (4, 11, 8, 2), 0), (17, (15, 4, 8, 2), 1)],
  #[(6, (1, 2, 4, 8), 0), (18, (1, 2, 4, 8), 0), (18, (2, 1, 4, 8), 0), (18, (3, 2, 4, 8), 1), (19, (1, 2, 4, 8), 0), (19, (1, 2, 5, 8), 4), (19, (2, 1, 5, 8), 4), (19, (3, 2, 5, 8), 5), (19, (1, 2, 8, 4), 0), (19, (1, 2, 8, 5), 8), (19, (2, 1, 8, 5), 8), (19, (2, 1, 8, 7), 0), (19, (1, 2, 12, 8), 4), (19, (2, 1, 14, 8), 0), (19, (1, 2, 14, 8), 0), (19, (3, 1, 14, 8), 1)],
  #[(7, (1, 2, 4, 8), 0), (20, (1, 2, 4, 8), 0), (20, (4, 1, 8, 2), 0), (20, (3, 2, 12, 8), 5), (20, (4, 8, 1, 2), 0), (20, (3, 14, 2, 8), 1), (20, (4, 9, 8, 2), 2), (20, (2, 11, 8, 12), 8), (20, (8, 4, 2, 1), 0), (20, (8, 2, 4, 9), 8), (20, (12, 3, 8, 2), 3), (20, (11, 2, 12, 8), 4), (20, (12, 8, 3, 2), 5), (20, (13, 14, 4, 8), 0), (20, (12, 8, 11, 2), 1), (20, (13, 14, 10, 8), 4)]
]
@[expose] public def pqReps21 : Array (Nat × Nat × Nat) := #[(0, 0, 1), (0, 1, 35), (0, 12, 28), (0, 64, 120), (0, 72, 840), (0, 1024, 16), (0, 1025, 560), (0, 1036, 448), (1, 0, 15), (1, 1, 105), (4, 1, 420), (1, 12, 420), (1, 64, 840), (1, 72, 840), (2, 72, 5040), (8, 64, 960), (8, 72, 6720), (1, 1024, 240), (1, 1025, 1680), (4, 1025, 6720), (1, 1036, 6720)]
public inductive AglEquiv : Nat × Nat → Nat × Nat → Prop where
  | refl (x : Nat × Nat) : AglEquiv x x
  | step (gi : Fin 5) {x y : Nat × Nat} :
      AglEquiv (actP (aglGen gi) x.1, actQ (aglGen gi) x.2) y → AglEquiv x y
  | symm {x y : Nat × Nat} : AglEquiv x y → AglEquiv y x
  | trans {x y z : Nat × Nat} : AglEquiv x y → AglEquiv y z → AglEquiv x z
@[expose] public def qTruthMask (q : Nat) : Nat :=
  let r0 := if q % 2 = 1 then 34952 else 0
  let r1 := if (q / 2) % 2 = 1 then r0 ^^^ 41120 else r0
  let r2 := if (q / 4) % 2 = 1 then r1 ^^^ 49344 else r1
  let r3 := if (q / 8) % 2 = 1 then r2 ^^^ 43520 else r2
  let r4 := if (q / 16) % 2 = 1 then r3 ^^^ 52224 else r3
  let r5 := if (q / 32) % 2 = 1 then r4 ^^^ 61440 else r4
  let r6 := if (q / 64) % 2 = 1 then r5 ^^^ 32896 else r5
  let r7 := if (q / 128) % 2 = 1 then r6 ^^^ 34816 else r6
  let r8 := if (q / 256) % 2 = 1 then r7 ^^^ 40960 else r7
  let r9 := if (q / 512) % 2 = 1 then r8 ^^^ 49152 else r8
  if (q / 1024) % 2 = 1 then r9 ^^^ 32768 else r9
@[expose] public def hPairInv (p q : Nat) : Nat × Nat :=
  if p = 0 then (0, 0)
  else
    let qm := qTruthMask q
    let bit := fun (x : Nat) => (qm / (2 ^ x)) % 2
    let countH : Nat → Nat := fun (c : Nat) =>
      Nat.rec (motive := fun _ => Nat → Nat)
        (fun (acc : Nat) => acc)
        (fun a' ihA (acc : Nat) =>
          if dot4 p a' ≠ 0 then ihA acc
          else
            let accA : Nat := Nat.rec (motive := fun _ => Nat → Nat)
              (fun (accB : Nat) => accB)
              (fun b' ihB (accB : Nat) =>
                if dot4 p b' ≠ 0 then ihB accB
                else
                  let ok : Bool := Nat.rec (motive := fun _ => Bool)
                    true
                    (fun x' ihX =>
                      if dot4 p x' ≠ c then ihX
                      else
                        let d := (bit x' + bit (x' ^^^ a') + bit (x' ^^^ b') + bit ((x' ^^^ a') ^^^ b')) % 2
                        if d = 0 then ihX else false)
                    16
                  ihB (cond ok (accB + 1) accB))
              16 acc
            ihA accA)
        16 0
    let c0 : Nat := countH 0
    let c1 : Nat := countH 1
    cond (Nat.ble c0 c1) (c0, c1) (c1, c0)
@[expose] public def agl42Inv (p q : Nat) : Nat × Bool × (Nat × Nat) :=
  (qOrb q, p == 0, hPairInv p q)
@[expose] public def cocycleDerivMask (p q a : Nat) : Nat :=
  let pa := dot4 p a
  let qm := qTruthMask q
  let ev := fun x => (qm / (2 ^ x)) % 2
  let e := fun x => (ev (x ^^^ a) + ev x + pa * dot4 p x) % 2
  let e0 := e 0
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun k ih acc =>
      let bit := (e (k + 1) + e0) % 2
      ih (if bit = 1 then acc ^^^ (2 ^ k) else acc))
    15 0
@[expose] public def quarticInvCerts : Array (Nat × Nat × Array Nat) := #[
  (0, 1024, #[8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]),
  (0, 1025, #[2730, 2457, 2048, 14131, 10410, 6297, 128, 13171, 10890, 6537, 8, 13111, 10920, 6552]),
  (0, 1036, #[5300, 9036, 15155, 10578, 12077, 11221, 10794, 7713, 7742, 6646, 6545, 2044, 1925, 126]),
  (1, 1024, #[8192, 15018, 2048, 11946, 512, 11178, 128, 10986, 32, 10938, 8, 10926, 2, 10923]),
  (1, 1025, #[2730, 9011, 2048, 7577, 10410, 12851, 128, 6617, 10890, 13091, 8, 6557, 10920, 13106]),
  (4, 1025, #[3373, 3614, 3975, 14131, 10410, 6297, 128, 13556, 11533, 7694, 1935, 13111, 10920, 6552]),
  (1, 1036, #[5300, 2534, 15155, 1016, 12077, 383, 10794, 13451, 7742, 13148, 6545, 11606, 1925, 10964])
]
@[expose] public def combMaskAux (fn : Nat → Nat) (sel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun k ih acc =>
      let acc' := if (sel / (2 ^ k)) % 2 = 1 then acc ^^^ (fn (k + 1)) else acc
      ih acc')
@[expose] public def combDerivMask (p q sel : Nat) : Nat :=
  combMaskAux (cocycleDerivMask p q) sel 15 0
@[expose] public def innerBool {n : Nat} (u v : Fin n → Bool) : Bool :=
  Fin.foldl n (fun acc i => xor acc (u i && v i)) false
@[expose] public def xorVec {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)
@[expose] public def basisBool {n : Nat} (i0 : Fin n) : Fin n → Bool :=
  fun i => decide (i = i0)
@[expose] public def e6A : Array Nat := #[6, 3, 61, 36, 10, 63]
@[expose] public def e6B : Array Nat := #[34, 22, 8, 4, 2, 1]
@[expose] public def matVec6 (cols : Array Nat) (v : Nat) : Nat :=
  let r0 := if v % 2 = 1 then cols[0]! else 0
  let r1 := if (v / 2) % 2 = 1 then r0 ^^^ cols[1]! else r0
  let r2 := if (v / 4) % 2 = 1 then r1 ^^^ cols[2]! else r1
  let r3 := if (v / 8) % 2 = 1 then r2 ^^^ cols[3]! else r2
  let r4 := if (v / 16) % 2 = 1 then r3 ^^^ cols[4]! else r3
  if (v / 32) % 2 = 1 then r4 ^^^ cols[5]! else r4
@[expose] public def matMul6 (c1 c2 : Array Nat) : Array Nat :=
  #[matVec6 c1 c2[0]!, matVec6 c1 c2[1]!, matVec6 c1 c2[2]!,
    matVec6 c1 c2[3]!, matVec6 c1 c2[4]!, matVec6 c1 c2[5]!]
@[expose] public def symp6 (x y : Nat) : Nat :=
  let p := fun i j => ((x / (2 ^ i)) % 2) * ((y / (2 ^ j)) % 2)
  (p 0 3 + p 3 0 + p 1 4 + p 4 1 + p 2 5 + p 5 2) % 2
@[expose] public def e6M : Array Nat := matMul6 e6A (matMul6 e6B e6B)
@[expose] public def polyMulGo (p q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun j ih acc => ih (if (q / (2 ^ j)) % 2 = 1 then acc ^^^ (p * (2 ^ j)) else acc))
@[expose] public def polyMulF2 (p q : Nat) : Nat :=
  polyMulGo p q 7 0
end SchurClifford.Pillar5
namespace SchurClifford.Challenge
open SchurClifford
open SchurClifford.Pillar1
open SchurClifford.Pillar2
open SchurClifford.Pillar3
open SchurClifford.Pillar4
open SchurClifford.Pillar5
@[expose] public section
def T1a_HGPBlock1Saturation : Prop :=
  ∀ {F : Type} [CField F] {r1 n1 r2 n2 : Nat}
    (H1 : Fin r1 → Fin n1 → F) (H2 : Fin r2 → Fin n2 → F),
    (∀ i1 : Fin n1, ∃ d1 : Fin r1, H1 d1 i1 ≠ rZero) →
    (∀ j2 : Fin n2, ∃ k : Fin n2 → F, inKer H2 k ∧ k j2 ≠ rZero) →
    ∀ (i1 : Fin n1) (j2 : Fin n2),
      InSchurProd (hgpInDual H1 H2) (hgpInDual H1 H2) (basisVec (idxBlock1 i1 j2))
def T1b_HGPFullSaturation : Prop :=
  ∀ {F : Type} [CField F] {r1 n1 r2 n2 : Nat}
    (H1 : Fin r1 → Fin n1 → F) (H2 : Fin r2 → Fin n2 → F),
    (∀ i1 : Fin n1, ∃ d1 : Fin r1, H1 d1 i1 ≠ rZero) →
    (∀ j2 : Fin n2, ∃ k : Fin n2 → F, inKer H2 k ∧ k j2 ≠ rZero) →
    (∀ t : Fin r2, ∃ y : Fin n2 → F,
      ∀ t' : Fin r2, finSum (fun c2 : Fin n2 => rMul (y c2) (H2 t' c2)) = if t' = t then rOne else rZero) →
    ∀ w : Fin (n1 * n2 + r1 * r2) → F,
      InSchurProd (hgpInDual H1 H2) (hgpInDual H1 H2) w
def T1c_HGPRep3Saturated : Prop :=
  ∀ w : Fin (3 * 3 + 2 * 2) → Fin 5,
    InSchurProd (hgpInDual H_rep3 H_rep3) (hgpInDual H_rep3 H_rep3) w
def T1d_HGPSharpness : Prop :=
  (¬ ∀ z : Fin (3 * 3 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_zcol H_rep3) (hgpInDual H_zcol H_rep3) z) ∧
  (¬ ∀ z : Fin (3 * 3 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_rep3 H_dup) (hgpInDual H_rep3 H_dup) z) ∧
  (¬ ∀ z : Fin (2 * 2 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_id2 H_id2) (hgpInDual H_id2 H_id2) z)
def T2a_SchurDefectAutoCSS : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    (∀ {x}, CX.mem x → D.mem x) →
    ∀ {d : Nat}, 1 ≤ d → ∀ {α : Fin n → R}, InSchurDefect CX D d α →
    StrictCSSPreserving CX D (localPowerPhase α d)
def T2b_CubicDefectNonClifford : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    (∀ {x}, CX.mem x → D.mem x) →
    ∀ {α : Fin n → R}, InSchurDefect CX D 3 α →
    ∀ {r : Fin n → R}, D.mem r → rNatMul 6 (localPowerPhase α 3 r) ≠ rZero →
    StrictCSSPreserving CX D (localPowerPhase α 3) ∧
    ¬ IsDegLe2 (R := R)
        (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
        (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
        (fun a => localPowerPhase α 3 a.val)
def T2c_DefectSeparation : Prop :=
  (InSchurDefect block4_CX block4_D 3 (fun i => match i with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 0) ∧
   InSchurDefect block4_CX block4_D 3 (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 4) ∧
   ∀ α : Fin 4 → Fin 5, InSchurDefect block4_CX block4_D 3 α →
     ∀ r : Fin 4 → Fin 5, block4_D.mem r → localPowerPhase α 3 r = 0) ∧
  (StrictCSSPreserving rs10_CX rs10_D (localPowerPhase rs10_alpha 3) ∧
   localPowerPhase rs10_alpha 3 (fun i => rMul (rs10_pt i) (rs10_pt i)) = (10 : Fin 11) ∧
   ¬ IsDegLe2 (R := Fin 11)
       (⟨vZero, rs10_D.zero_mem⟩ : { x : Fin 10 → Fin 11 // rs10_D.mem x })
       (fun a b => ⟨vAdd a.val b.val, rs10_D.add_mem a.property b.property⟩)
       (fun a => localPowerPhase rs10_alpha 3 a.val))
def T3a_GF8FrobeniusCeiling : Prop :=
  ∀ {n : Nat} {CX D : Subspace GF8 n},
    (∀ j : Fin n, ∃ c : Fin n → GF8, CX.mem c ∧ c j ≠ rZero) →
    (∀ w : Fin n → GF8, InSchurProd D.mem (frob2Img D.mem) w) →
    ∀ α : Fin n → Fin 8 → GF8,
      StrictCSSPreserving CX D (localPolyPhase8 α) →
      (∀ j : Fin n, α j ⟨7, lt_7_8⟩ = rZero) ∧
      IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α)
def T3b_GF8Refutation1 : Prop :=
  (∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem f8_12_D.mem w) ∧
  (¬ ∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem (frob2Img f8_12_D.mem) w) ∧
  StrictCSSPreserving f8_12_CX f8_12_D (localPowerPhase (fun _ => rOne) 7) ∧
  ¬ IsDegLe2 (R := GF8)
      (⟨vZero, f8_12_D.zero_mem⟩ : { x : Fin 12 → GF8 // f8_12_D.mem x })
      (fun a b => ⟨vAdd a.val b.val, f8_12_D.add_mem a.property b.property⟩)
      (fun a => localPowerPhase (fun _ => rOne) 7 a.val)
def T3c_GF8ReverseSep : Prop :=
  (¬ ∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem f8_cyc7_D.mem w) ∧
  (∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w) ∧
  (∀ α : Fin 7 → Fin 8 → GF8,
    StrictCSSPreserving f8_cyc7_CX f8_cyc7_D (localPolyPhase8 α) →
    IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α))
def T3d_GF9DisjunctionCeiling : Prop :=
  (∀ {n : Nat} {CX D : Subspace GF9 n},
    (∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero) →
    ((∀ w, InSchurProd D.mem D.mem w) ∨ (∀ w, InSchurProd D.mem (frob3Img D.mem) w)) →
    ∀ α : Fin n → Fin 9 → GF9,
      StrictCSSPreserving CX D (localPolyPhase9 α) →
      (∀ j, α j ⟨5, lt_5_9⟩ = rZero ∧ α j ⟨7, lt_7_9⟩ = rZero ∧ α j ⟨8, lt_8_9⟩ = rZero) ∧
      IsDegLe2 (R := GF9) vZero vAdd (localPolyPhase9 α)) ∧
  ((∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem f9_D6.mem w) ∧
   (¬ ∀ w : Fin 6 → GF9, InSchurProd f9_D6.mem (frob3Img f9_D6.mem) w)) ∧
  ((¬ ∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem f9_cyc8_D.mem w) ∧
   (∀ w : Fin 8 → GF9, InSchurProd f9_cyc8_D.mem (frob3Img f9_cyc8_D.mem) w))
def T4a_Universal2LocalEscape : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    StrictCSSPreserving CX D (unifQuad (R := R)) →
    ∀ {χ : Fin n → R}, (∀ c, CX.mem c → dot χ c = rZero) →
    StrictCSSPreserving CX D (twoLocalEscape χ) ∧
    (∀ u v w, D.mem u → D.mem v → D.mem w →
      rNatMul 2 (rAdd (rAdd (rMul (dot u v) (dot χ w)) (rMul (dot u w) (dot χ v)))
                      (rMul (dot v w) (dot χ u))) ≠ rZero →
      ¬ IsDegLe2 (R := R)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => twoLocalEscape χ a.val))
def T4b_UniversalLevel4Escape : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    StrictCSSPreserving CX D (unifQuad (R := R)) →
    StrictCSSPreserving CX D (twoLocalQuartic (R := R)) ∧
    (∀ u, D.mem u → rNatMul 24 (twoLocalQuartic u) ≠ rZero →
      ¬ IsDegLe3 (R := R)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => twoLocalQuartic a.val))
def T4a_Q3Star56ModesEscape : Prop :=
  ((List.finRange 64).countP isLogicalMode = 56) ∧
  (∀ γ : Fin 64, isLogicalMode γ = true →
    StrictCSSPreserving q3_CX q3_D (twoLocalEscape (charVec (gNeg γ))) ∧
    ¬ IsDegLe2 (R := Fin 5)
        (⟨vZero, q3_D.zero_mem⟩ : { x : Fin 64 → Fin 5 // q3_D.mem x })
        (fun a b => ⟨vAdd a.val b.val, q3_D.add_mem a.property b.property⟩)
        (fun a => twoLocalEscape (charVec (gNeg γ)) a.val) ∧
    (dot (charVec (gNeg γ)) (charVec γ) = ⟨4, by decide⟩ ∧
     ∀ δ : Fin 64, δ ≠ γ → dot (charVec (gNeg γ)) (charVec δ) = rZero)) ∧
  (StrictCSSPreserving q3_CX q3_D (twoLocalQuartic (R := Fin 5)) ∧
   ¬ IsDegLe3 (R := Fin 5)
       (⟨vZero, q3_D.zero_mem⟩ : { x : Fin 64 → Fin 5 // q3_D.mem x })
       (fun a b => ⟨vAdd a.val b.val, q3_D.add_mem a.property b.property⟩)
       (fun a => twoLocalQuartic a.val))
def T4c_1LocalAnd3CopyNoGo : Prop :=
  (∀ {F : Type} [CField F] {n : Nat} {CX D : Subspace F n},
    (∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero) →
    (∀ w : Fin n → F, InSchurProd D.mem D.mem w) →
    ∀ α : Fin n → F,
      (∀ c y z, CX.mem c → D.mem y → D.mem z → finSum (fun i => rMul (α i) (rMul (c i) (rMul (y i) (z i)))) = rZero) →
      ∀ j : Fin n, α j = rZero) ∧
  (∀ α : Fin 64 → Fin 5,
    StrictCSSPreserving q3_CX q3_D (localPowerPhase α 2) →
    ∀ g : Fin 64, α g = α (0 : Fin 64))
def T4d_HGP13Rigidity : Prop :=
  ∀ (a : Fin 13 → Fin 5) (b : Fin 13 → Fin 13 → Fin 5),
    StrictCSSPreserving hgp13_CX hgp13_D (twoLocalCubic a b) →
    ∀ r : Fin 13 → Fin 5, hgp13_D.mem r → twoLocalCubic a b r = rZero
def T5a_AGL42Collapse21 : Prop :=
  (∀ qi : Fin 8, countPow2 (fun q => qOrb q == qi.val) 11 0 = qSizes[qi.val]!) ∧
  (∀ (p : Fin 16) (q : Fin 2048),
    ∃ (p' : Fin 16) (oid : Fin 21) (g : Aff4),
      AglEquiv (p.val, q.val) (p'.val, qReps[qOrb q.val]!) ∧
      actQ g (qReps[qOrb q.val]!) = (pqReps21[oid.val]!).2.1 ∧
      actP g p'.val = (pqReps21[oid.val]!).1) ∧
  (∀ i j : Fin 21, i ≠ j →
    agl42Inv (pqReps21[i.val]!).1 (pqReps21[i.val]!).2.1 ≠
    agl42Inv (pqReps21[j.val]!).1 (pqReps21[j.val]!).2.1) ∧
  (∀ oid : Fin 21,
    let (_, qr, sz) := pqReps21[oid.val]!
    let qi := qOrb qr
    qSizes[qi]! * (List.finRange 16).countP (fun p => (fiberTbl[qi]![p.val]!).1 == oid.val) = sz) ∧
  (((List.finRange 21).map (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 32768)
def T5b_QuarticFullRank14 : Prop :=
  (((List.finRange 21).filter (fun oid => (pqReps21[oid.val]!).2.1 ≥ 1024)).map
    (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 16384 ∧
  (∀ idx : Fin 7,
    let (p, q, masks) := quarticInvCerts[idx.val]!
    (∀ a : Fin 15,
      let m := cocycleDerivMask p q (a.val + 1)
      ((List.finRange 15).countP (fun (b : Fin 15) => (m / (2 ^ b.val)) % 2 == 1)) % 2 = 0) ∧
    (∀ c : Fin 14,
      combDerivMask p q (masks[c.val]!) = (2 ^ c.val) ^^^ (2 ^ 14)))
def T5c_Rank2Hyperplane : Prop :=
  ∀ {n : Nat} (u1 u2 : Fin n → Bool) (i0 : Fin n), u1 i0 ≠ u2 i0 →
    let d := xorVec u1 u2
    let phi : (Fin n → Bool) → (Fin n → Bool) := fun v => xorVec v (basisBool i0)
    (innerBool d (fun _ => false) = false) ∧
    (∀ v w, innerBool d v = false → innerBool d w = false → innerBool d (xorVec v w) = false) ∧
    (∀ v, phi (phi v) = v) ∧
    (∀ v, innerBool d (phi v) = !(innerBool d v))
def T5d_E6Irreducibility : Prop :=
  (∀ i j : Fin 6, symp6 (matVec6 e6A (2 ^ i.val)) (matVec6 e6A (2 ^ j.val)) = symp6 (2 ^ i.val) (2 ^ j.val)) ∧
  (∀ i j : Fin 6, symp6 (matVec6 e6B (2 ^ i.val)) (matVec6 e6B (2 ^ j.val)) = symp6 (2 ^ i.val) (2 ^ j.val)) ∧
  (let b2 := matMul6 e6B e6B; let b4 := matMul6 b2 b2; let b6 := matMul6 b4 b2; let b12 := matMul6 b6 b6;
   b4 ≠ #[1, 2, 4, 8, 16, 32] ∧ b6 ≠ #[1, 2, 4, 8, 16, 32] ∧ b12 = #[1, 2, 4, 8, 16, 32]) ∧
  (let m2 := matMul6 e6M e6M; let m3 := matMul6 m2 e6M; let m6 := matMul6 m3 m3;
   (∀ j : Fin 6, (m6[j.val]! ^^^ m3[j.val]!) ^^^ (2 ^ j.val) = 0) ∧
   (∀ p q : Fin 64, 2 ≤ p.val → 2 ≤ q.val → polyMulF2 p.val q.val ≠ 73)) ∧
  (∀ (L : Nat → Prop),
    L 0 →
    (∀ x y, L x → L y → L (x ^^^ y)) →
    (∀ x, L x → L (matVec6 e6A x)) →
    (∀ x, L x → L (matVec6 e6B x)) →
    (∃ v : Fin 64, v.val ≠ 0 ∧ L v.val) →
    ∀ w : Fin 64, L w.val)
end
end SchurClifford.Challenge
namespace SchurClifford.Palomar
open SchurClifford.Challenge
public theorem t1a_hgp_block1_saturation : T1a_HGPBlock1Saturation := by sorry
public theorem t1b_hgp_full_saturation : T1b_HGPFullSaturation := by sorry
public theorem t1c_hgp_rep3_saturated : T1c_HGPRep3Saturated := by sorry
public theorem t1d_hgp_sharpness : T1d_HGPSharpness := by sorry
public theorem t2a_schur_defect_auto_css : T2a_SchurDefectAutoCSS := by sorry
public theorem t2b_cubic_defect_nonclifford : T2b_CubicDefectNonClifford := by sorry
public theorem t2c_defect_separation : T2c_DefectSeparation := by sorry
public theorem t3a_gf8_frobenius_ceiling : T3a_GF8FrobeniusCeiling := by sorry
public theorem t3b_gf8_refutation1 : T3b_GF8Refutation1 := by sorry
public theorem t3c_gf8_reverse_sep : T3c_GF8ReverseSep := by sorry
public theorem t3d_gf9_disjunction_ceiling : T3d_GF9DisjunctionCeiling := by sorry
public theorem t4a_universal_2local_escape : T4a_Universal2LocalEscape := by sorry
public theorem t4b_universal_level4_escape : T4b_UniversalLevel4Escape := by sorry
public theorem t4a_q3_star_56_modes_escape : T4a_Q3Star56ModesEscape := by sorry
public theorem t4c_1local_and_3copy_nogo : T4c_1LocalAnd3CopyNoGo := by sorry
public theorem t4d_hgp13_rigidity : T4d_HGP13Rigidity := by sorry
public theorem t5a_agl42_collapse_21 : T5a_AGL42Collapse21 := by sorry
public theorem t5b_quartic_full_rank_14 : T5b_QuarticFullRank14 := by sorry
public theorem t5c_rank2_hyperplane : T5c_Rank2Hyperplane := by sorry
public theorem t5d_e6_irreducibility : T5d_E6Irreducibility := by sorry
end SchurClifford.Palomar

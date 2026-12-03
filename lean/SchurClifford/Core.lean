module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Foundational Algebraic Core (`SchurClifford.Core`)

Zero-Mathlib exact commutative rings, fields, finite sums over `Fin n`,
Schur (entrywise) vector products, finite inner products, CSS code pairs,
strict CSS preservation, and finite-difference non-Cliffordness certificates
(`diff3`, `diff4`).
-/

namespace SchurClifford

/-- Commutative ring with identity (dependency-free). -/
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

/-- Commutative field (dependency-free). -/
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

public theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) :=
  CRing.add_assoc a b c

public theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a :=
  CRing.add_comm a b

public theorem rZero_add (a : R) : rAdd rZero a = a :=
  CRing.zero_add a

public theorem rAdd_zero (a : R) : rAdd a rZero = a := by
  rw [rAdd_comm]; exact rZero_add a

public theorem rAdd_neg (a : R) : rAdd a (rNeg a) = rZero :=
  CRing.add_neg a

public theorem rNeg_add (a : R) : rAdd (rNeg a) a = rZero := by
  rw [rAdd_comm]; exact rAdd_neg a

public theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) :=
  CRing.mul_assoc a b c

public theorem rMul_comm (a b : R) : rMul a b = rMul b a :=
  CRing.mul_comm a b

public theorem rOne_mul (a : R) : rMul rOne a = a :=
  CRing.one_mul a

public theorem rMul_one (a : R) : rMul a rOne = a := by
  rw [rMul_comm]; exact rOne_mul a

public theorem rLeft_distrib (a b c : R) :
    rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) :=
  CRing.left_distrib a b c

public theorem rRight_distrib (a b c : R) :
    rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm (rAdd a b) c, rLeft_distrib, rMul_comm c a, rMul_comm c b]

public theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by
  have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := congrArg (rAdd (rNeg a)) h
  rw [← rAdd_assoc, ← rAdd_assoc, rNeg_add, rZero_add, rZero_add] at h1
  exact h1

public theorem rMul_zero (a : R) : rMul a rZero = rZero := by
  apply rAdd_left_cancel (a := rMul a rZero)
  rw [← rLeft_distrib, rZero_add, rAdd_zero]

public theorem rZero_mul (a : R) : rMul rZero a = rZero := by
  rw [rMul_comm]; exact rMul_zero a

public theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  apply rAdd_left_cancel (a := rMul a b)
  rw [← rRight_distrib, rAdd_neg, rZero_mul, rAdd_neg]

public theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  rw [rMul_comm, rNeg_mul, rMul_comm]

public theorem rNeg_zero : rNeg (rZero : R) = rZero := by
  apply rAdd_left_cancel (a := rZero)
  rw [rAdd_neg, rZero_add]

public theorem rSub_self (a : R) : rSub a a = rZero := rAdd_neg a

public theorem rSub_zero (a : R) : rSub a rZero = a := by
  change rAdd a (rNeg rZero) = a
  rw [rNeg_zero, rAdd_zero]

public theorem rSub_eq_zero_iff (a b : R) : rSub a b = rZero ↔ a = b := by
  constructor
  · intro h
    have h1 : rAdd (rSub a b) b = rAdd rZero b := congrArg (fun x => rAdd x b) h
    change rAdd (rAdd a (rNeg b)) b = rAdd rZero b at h1
    rw [rAdd_assoc, rNeg_add, rAdd_zero, rZero_add] at h1
    exact h1
  · intro h; rw [h]; exact rSub_self b

public theorem rSub_add_cancel (a b : R) : rSub (rAdd a b) b = a := by
  change rAdd (rAdd a b) (rNeg b) = a
  rw [rAdd_assoc, rAdd_neg, rAdd_zero]

public theorem rSub_of_eq_add {a b c : R} (h : a = rAdd c b) : rSub a b = c := by
  rw [h]; exact rSub_add_cancel c b

public theorem rAdd_swap4 (a b c d : R) :
    rAdd (rAdd a b) (rAdd c d) = rAdd (rAdd a c) (rAdd b d) := by
  rw [rAdd_assoc a b, ← rAdd_assoc b c d, rAdd_comm b c, rAdd_assoc c b d, ← rAdd_assoc a c]

public theorem rNeg_add_distrib (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  apply rAdd_left_cancel (a := rAdd a b)
  rw [rAdd_neg, rAdd_swap4, rAdd_neg, rAdd_neg, rAdd_zero]

public theorem rSub_add_distrib (a b c d : R) :
    rSub (rAdd a b) (rAdd c d) = rAdd (rSub a c) (rSub b d) := by
  change rAdd (rAdd a b) (rNeg (rAdd c d)) = rAdd (rAdd a (rNeg c)) (rAdd b (rNeg d))
  rw [rNeg_add_distrib, rAdd_swap4]

public theorem rMul_rSub (a b c : R) :
    rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  change rMul a (rAdd b (rNeg c)) = rAdd (rMul a b) (rNeg (rMul a c))
  rw [rLeft_distrib, rMul_neg]

public theorem rNatMul_zero (k : Nat) : rNatMul k (rZero : R) = rZero := by
  induction k with
  | zero => rfl
  | succ k ih => change rAdd rZero (rNatMul k rZero) = rZero; rw [rZero_add, ih]

public theorem rNatMul_add (k : Nat) (a b : R) :
    rNatMul k (rAdd a b) = rAdd (rNatMul k a) (rNatMul k b) := by
  induction k with
  | zero => exact (rZero_add rZero).symm
  | succ k ih =>
    change rAdd (rAdd a b) (rNatMul k (rAdd a b)) =
      rAdd (rAdd a (rNatMul k a)) (rAdd b (rNatMul k b))
    rw [ih, rAdd_swap4]

public theorem rMul_rNatMul (k : Nat) (a b : R) :
    rMul a (rNatMul k b) = rNatMul k (rMul a b) := by
  induction k with
  | zero => exact rMul_zero a
  | succ k ih =>
    change rMul a (rAdd b (rNatMul k b)) = rAdd (rMul a b) (rNatMul k (rMul a b))
    rw [rLeft_distrib, ih]

public theorem rPow_add (a : R) (m n : Nat) :
    rPow a (m + n) = rMul (rPow a m) (rPow a n) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (rOne_mul (rPow a n)).symm
  | succ k ih =>
    rw [Nat.succ_add]
    change rMul a (rPow a (k + n)) = rMul (rMul a (rPow a k)) (rPow a n)
    rw [ih, rMul_assoc]

/-- Finite sum `∑_{i : Fin n} f i` in any `CRing R`. -/
@[expose] public def finSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => rZero
  | _ + 1 => rAdd (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))

public theorem finSum_zero {n : Nat} : finSum (fun (_ : Fin n) => (rZero : R)) = rZero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change rAdd rZero (finSum (fun (_ : Fin k) => (rZero : R))) = rZero
    rw [rZero_add, ih]

public theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => rAdd (f i) (g i)) = rAdd (finSum f) (finSum g) := by
  induction n with
  | zero => exact (rZero_add rZero).symm
  | succ k ih =>
    change rAdd (rAdd (f 0) (g 0)) (finSum (fun i => rAdd (f i.succ) (g i.succ))) =
      rAdd (rAdd (f 0) (finSum (fun i => f i.succ))) (rAdd (g 0) (finSum (fun i => g i.succ)))
    rw [ih, rAdd_swap4]

public theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => rMul c (f i)) = rMul c (finSum f) := by
  induction n with
  | zero => exact (rMul_zero c).symm
  | succ k ih =>
    change rAdd (rMul c (f 0)) (finSum (fun i => rMul c (f i.succ))) =
      rMul c (rAdd (f 0) (finSum (fun i => f i.succ)))
    rw [ih, rLeft_distrib]

public theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => rMul (f i) c) = rMul (finSum f) c := by
  have h : (fun i => rMul (f i) c) = (fun i => rMul c (f i)) := by
    funext i; exact rMul_comm (f i) c
  rw [h, finSum_mul_left, rMul_comm]

public theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

public theorem finSum_eq_zero {n : Nat} (f : Fin n → R) (h : ∀ i, f i = rZero) :
    finSum f = rZero := by
  rw [finSum_congr h]; exact finSum_zero

public theorem finSum_single {n : Nat} (i0 : Fin n) (f : Fin n → R)
    (h : ∀ i, i ≠ i0 → f i = rZero) : finSum f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    cases i0 using Fin.cases with
    | zero =>
      change rAdd (f 0) (finSum (fun i : Fin k => f i.succ)) = f 0
      rw [finSum_eq_zero (fun i : Fin k => f i.succ) (fun i => h i.succ (Fin.succ_ne_zero i))]
      exact rAdd_zero (f 0)
    | succ j =>
      change rAdd (f 0) (finSum (fun i : Fin k => f i.succ)) = f j.succ
      have h0 : f 0 = rZero := h 0 (Fin.succ_ne_zero j).symm
      rw [h0, rZero_add]
      exact ih j (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

public theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => exact finSum_zero.symm
  | succ k ih =>
    change rAdd (finSum (fun j => f 0 j)) (finSum (fun i : Fin k => finSum (fun j => f i.succ j))) =
      finSum (fun j => rAdd (f 0 j) (finSum (fun i : Fin k => f i.succ j)))
    rw [ih, finSum_add]

public theorem finSum_rNatMul {n : Nat} (k : Nat) (f : Fin n → R) :
    finSum (fun i => rNatMul k (f i)) = rNatMul k (finSum f) := by
  induction k with
  | zero => exact finSum_zero
  | succ k ih =>
    change finSum (fun i => rAdd (f i) (rNatMul k (f i))) = rAdd (finSum f) (rNatMul k (finSum f))
    rw [finSum_add, ih]

public theorem rSub_finSum {m : Nat} (f g : Fin m → R) :
    rSub (finSum f) (finSum g) = finSum (fun i => rSub (f i) (g i)) := by
  induction m with
  | zero => exact rSub_self rZero
  | succ t ih =>
    change rSub (rAdd (f 0) (finSum fun i : Fin t => f i.succ))
                (rAdd (g 0) (finSum fun i : Fin t => g i.succ)) =
           rAdd (rSub (f 0) (g 0)) (finSum fun i : Fin t => rSub (f i.succ) (g i.succ))
    rw [rSub_add_distrib, ih]

end RingLemmas

/-- Structural binary-tree range checker over `[lo, lo + 2^d)` (recursion depth `d`, zero `WellFounded.fix`). -/
@[expose] public def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

/-- Soundness of `checkPow2`: if `checkPow2 f d lo = true`, then `f x = true` for all `lo ≤ x < lo + 2^d`. -/
public theorem checkPow2_sound {f : Nat → Bool} :
    ∀ (d lo : Nat), checkPow2 f d lo = true → ∀ x : Nat, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x hlo hhi
    have hx : x = lo := by omega
    subst hx; exact h
  | succ k ih =>
    intro lo h x hlo hhi
    have hBoth := Bool.and_eq_true_iff.mp h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hx : x < lo + 2 ^ k
    · exact ih lo hBoth.1 x hlo hx
    · exact ih (lo + 2 ^ k) hBoth.2 x (by omega) (by omega)

/-- Structural binary-tree counter over `[lo, lo + 2^d)` (recursion depth `d`, zero `WellFounded.fix`). -/
@[expose] public def countPow2 (f : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if f lo then 1 else 0
  | d + 1, lo => countPow2 f d lo + countPow2 f d (lo + 2 ^ d)

section RingLemmas2
variable {R : Type} [CRing R]

/-- Vector operations over `Fin n → R`. -/
@[expose] public def vZero {n : Nat} : Fin n → R := fun _ => rZero
@[expose] public def vAdd {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rAdd (u i) (v i)
@[expose] public def vNeg {n : Nat} (u : Fin n → R) : Fin n → R := fun i => rNeg (u i)
@[expose] public def vSub {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rSub (u i) (v i)
@[expose] public def vScale {n : Nat} (c : R) (u : Fin n → R) : Fin n → R := fun i => rMul c (u i)
@[expose] public def schur {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => rMul (u i) (v i)
@[expose] public def dot {n : Nat} (u v : Fin n → R) : R := finSum (fun i => rMul (u i) (v i))
@[expose] public def basisVec {n : Nat} (i0 : Fin n) : Fin n → R :=
  fun i => if i = i0 then rOne else rZero

public theorem dot_symm {n : Nat} (u v : Fin n → R) : dot u v = dot v u := by
  apply finSum_congr; intro i; exact rMul_comm (u i) (v i)

public theorem dot_add_left {n : Nat} (u v w : Fin n → R) :
    dot (vAdd u v) w = rAdd (dot u w) (dot v w) := by
  unfold dot vAdd
  rw [← finSum_add]
  apply finSum_congr; intro i; exact rRight_distrib (u i) (v i) (w i)

public theorem dot_add_right {n : Nat} (u v w : Fin n → R) :
    dot u (vAdd v w) = rAdd (dot u v) (dot u w) := by
  rw [dot_symm, dot_add_left, dot_symm v u, dot_symm w u]

public theorem dot_scale_left {n : Nat} (c : R) (u v : Fin n → R) :
    dot (vScale c u) v = rMul c (dot u v) := by
  unfold dot vScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; exact rMul_assoc c (u i) (v i)

/-- Inductive linear span membership of a predicate `S : (Fin n → R) → Prop`. -/
public inductive InSpan {n : Nat} (S : (Fin n → R) → Prop) : (Fin n → R) → Prop where
  | zero : InSpan S vZero
  | base : ∀ {u}, S u → InSpan S u
  | add : ∀ {u v}, InSpan S u → InSpan S v → InSpan S (vAdd u v)
  | scale : ∀ (c : R) {u}, InSpan S u → InSpan S (vScale c u)

/-- Schur product subspace `S₁ * S₂ = span { u * v | u ∈ S₁, v ∈ S₂ }`. -/
@[expose] public def InSchurProd {n : Nat} (S1 S2 : (Fin n → R) → Prop) : (Fin n → R) → Prop :=
  InSpan (fun w => ∃ u v, S1 u ∧ S2 v ∧ w = schur u v)

/-- Linear subspace predicate on `Fin n → R`. -/
public structure Subspace (R : Type) [CRing R] (n : Nat) where
  mem : (Fin n → R) → Prop
  zero_mem : mem vZero
  add_mem : ∀ {u v}, mem u → mem v → mem (vAdd u v)
  scale_mem : ∀ (c : R) {u}, mem u → mem (vScale c u)

/-- Homogeneous degree-`d` local-diagonal phase polynomial `F_α(x) = ∑_i α_i x_i^d`. -/
@[expose] public def localPowerPhase {n : Nat} (α : Fin n → R) (d : Nat) (x : Fin n → R) : R :=
  finSum (fun i => rMul (α i) (rPow (x i) d))

/-- Strict CSS preservation for an arbitrary phase `F : (Fin n → R) → R` on `C_X ⊆ D`. -/
@[expose] public def StrictCSSPreserving {n : Nat} (CX D : Subspace R n)
    (F : (Fin n → R) → R) : Prop :=
  ∀ r c, D.mem r → CX.mem c → F (vAdd r c) = F r

/-- Exact third finite difference `Δ_{u,v,w} F(0)`. -/
@[expose] public def diff3 {V : Type} (vzero : V) (vadd : V → V → V)
    (F : V → R) (u v w : V) : R :=
  rSub
    (rAdd (rAdd (F (vadd (vadd u v) w)) (F u)) (rAdd (F v) (F w)))
    (rAdd (rAdd (F (vadd u v)) (F (vadd u w))) (rAdd (F (vadd v w)) (F vzero)))

/-- Exact degree-≤2 predicate on an additive monoid `(V, vzero, vadd)`. -/
@[expose] public def IsDegLe2 {V : Type} (vzero : V) (vadd : V → V → V) (F : V → R) : Prop :=
  ∃ (c : R) (L Q : V → R) (B : V → V → R),
    (∀ x, F x = rAdd c (rAdd (L x) (Q x))) ∧
    L vzero = rZero ∧
    Q vzero = rZero ∧
    (∀ x y, L (vadd x y) = rAdd (L x) (L y)) ∧
    (∀ x y, Q (vadd x y) = rAdd (rAdd (Q x) (Q y)) (B x y)) ∧
    (∀ x y z, B (vadd x y) z = rAdd (B x z) (B y z))

private theorem sum4_triple (a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : R) :
    rAdd (rAdd (rAdd a1 (rAdd b1 c1)) (rAdd a2 (rAdd b2 c2)))
         (rAdd (rAdd a3 (rAdd b3 c3)) (rAdd a4 (rAdd b4 c4))) =
    rAdd (rAdd (rAdd a1 a2) (rAdd a3 a4))
         (rAdd (rAdd (rAdd b1 b2) (rAdd b3 b4))
               (rAdd (rAdd c1 c2) (rAdd c3 c4))) := by
  rw [rAdd_swap4 a1 (rAdd b1 c1) a2 (rAdd b2 c2),
      rAdd_swap4 a3 (rAdd b3 c3) a4 (rAdd b4 c4),
      rAdd_swap4 (rAdd a1 a2) _ (rAdd a3 a4) _,
      rAdd_swap4 b1 c1 b2 c2,
      rAdd_swap4 b3 c3 b4 c4,
      rAdd_swap4 (rAdd b1 b2) (rAdd c1 c2) (rAdd b3 b4) (rAdd c3 c4)]

private theorem add_double_triple (x y z : R) :
    rAdd (rAdd (rAdd (rAdd x y) z) x) (rAdd y z) =
    rAdd (rAdd (rAdd x y) (rAdd x z)) (rAdd y z) := by
  congr 1
  rw [rAdd_assoc (rAdd x y) z x, rAdd_comm z x]

private theorem add_quad_identity (qx qy qz buv buw bvw : R) :
    rAdd (rAdd (rAdd (rAdd (rAdd (rAdd qx qy) buv) qz) (rAdd buw bvw)) qx) (rAdd qy qz) =
    rAdd (rAdd (rAdd (rAdd qx qy) buv) (rAdd (rAdd qx qz) buw)) (rAdd (rAdd qy qz) bvw) := by
  have step1 :
      rAdd (rAdd (rAdd (rAdd (rAdd qx qy) buv) qz) (rAdd buw bvw)) qx =
      rAdd (rAdd (rAdd (rAdd qx qy) buv) (rAdd (rAdd qx qz) buw)) bvw := by
    rw [rAdd_assoc (rAdd (rAdd qx qy) buv) qz (rAdd buw bvw),
        rAdd_assoc (rAdd (rAdd qx qy) buv) (rAdd qz (rAdd buw bvw)) qx,
        rAdd_comm (rAdd qz (rAdd buw bvw)) qx,
        ← rAdd_assoc qx qz (rAdd buw bvw),
        ← rAdd_assoc (rAdd qx qz) buw bvw,
        ← rAdd_assoc (rAdd (rAdd qx qy) buv) (rAdd (rAdd qx qz) buw) bvw]
  rw [step1]
  rw [rAdd_assoc (rAdd (rAdd (rAdd qx qy) buv) (rAdd (rAdd qx qz) buw)) bvw (rAdd qy qz),
      rAdd_comm bvw (rAdd qy qz)]

/-- Fundamental degree-3 non-Cliffordness certificate:
every degree-≤2 function satisfies `diff3 F u v w = 0`. -/
public theorem diff3_eq_zero_of_degLe2 {V : Type} {vzero : V} {vadd : V → V → V} {F : V → R}
    (h : IsDegLe2 (R := R) vzero vadd F) (u v w : V) : diff3 vzero vadd F u v w = rZero := by
  obtain ⟨c, L, Q, B, hF, hL0, hQ0, hL, hQ, hB_left⟩ := h
  rw [diff3, rSub_eq_zero_iff]
  rw [hF (vadd (vadd u v) w), hF u, hF v, hF w,
      hF (vadd u v), hF (vadd u w), hF (vadd v w), hF vzero]
  rw [sum4_triple, sum4_triple]
  congr 1
  congr 1
  · rw [hL (vadd u v) w, hL u v, hL u w, hL v w, hL0, rAdd_zero]
    exact add_double_triple (L u) (L v) (L w)
  · rw [hQ (vadd u v) w, hQ u v, hQ u w, hQ v w, hB_left u v w, hQ0, rAdd_zero]
    exact add_quad_identity (Q u) (Q v) (Q w) (B u v) (B u w) (B v w)

/-- Contrapositive form: a single nonzero `diff3` witness proves `F` is strictly non-Clifford (degree ≥ 3). -/
public theorem not_degLe2_of_diff3_ne_zero {V : Type} {vzero : V} {vadd : V → V → V} {F : V → R}
    {u v w : V} (h : diff3 (R := R) vzero vadd F u v w ≠ rZero) :
    ¬ IsDegLe2 (R := R) vzero vadd F := by
  intro hdeg
  exact h (diff3_eq_zero_of_degLe2 hdeg u v w)

end RingLemmas2

section FieldLemmas

variable {F : Type} [CField F]

@[expose] public def fInv (a : F) : F := CField.inv a

public theorem fMul_inv_cancel {a : F} (ha : a ≠ rZero) : rMul a (fInv a) = rOne :=
  CField.mul_inv_cancel a ha

public theorem fInv_mul_cancel {a : F} (ha : a ≠ rZero) : rMul (fInv a) a = rOne := by
  rw [rMul_comm]; exact fMul_inv_cancel ha

public theorem fMul_ne_zero {a b : F} (ha : a ≠ rZero) (hb : b ≠ rZero) :
    rMul a b ≠ rZero := by
  intro hab
  have h1 : rMul (fInv b) (rMul (fInv a) (rMul a b)) = rMul (fInv b) (rMul (fInv a) rZero) :=
    congrArg (fun x => rMul (fInv b) (rMul (fInv a) x)) hab
  rw [← rMul_assoc (fInv a) a b, fInv_mul_cancel ha, rOne_mul, fInv_mul_cancel hb,
      rMul_zero, rMul_zero] at h1
  exact CField.one_ne_zero h1

end FieldLemmas

/-- Finite sum expansion of `F(x) = ∑_i c_i • basisVec i` implies any vector lies in `InSpan S`
once every `basisVec i` lies in `InSpan S`. -/
public theorem inSpan_all_of_basis {R : Type} [CRing R] {n : Nat}
    {S : (Fin n → R) → Prop} (hBasis : ∀ i : Fin n, InSpan S (basisVec i)) :
    ∀ w : Fin n → R, InSpan S w := by
  -- Prove by building `prefixVec k` matching `w` on `< k` and `0` on `≥ k`.
  intro w
  let pref : (k : Nat) → k ≤ n → (Fin n → R) :=
    fun k _ i => if i.val < k then w i else rZero
  have hPref : ∀ (k : Nat) (hk : k ≤ n), InSpan S (pref k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : pref 0 hk = vZero := by
        funext i; simp [pref, vZero]
      rw [heq]; exact InSpan.zero
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      let idx : Fin n := ⟨k, hk⟩
      have heq : pref (k + 1) hk = vAdd (pref k hk') (vScale (w idx) (basisVec idx)) := by
        funext i
        by_cases hlt : i.val < k
        · have hlt1 : i.val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : i ≠ idx := by intro h; subst h; exact Nat.lt_irrefl k hlt
          simp [pref, vAdd, vScale, basisVec, hlt, hlt1, hne, rMul_zero, rAdd_zero]
        · by_cases heqi : i.val = k
          · have hlt1 : i.val < k + 1 := by omega
            have hi : i = idx := Fin.ext heqi
            subst hi
            simp [pref, vAdd, vScale, basisVec, hlt, hlt1, rMul_one, rZero_add]
          · have hlt1 : ¬ (i.val < k + 1) := by omega
            have hne : i ≠ idx := by intro h; apply heqi; exact congrArg Fin.val h
            simp [pref, vAdd, vScale, basisVec, hlt, hlt1, hne, rMul_zero, rAdd_zero]
      rw [heq]
      exact InSpan.add (ih hk') (InSpan.scale (w idx) (hBasis idx))
  have hFull : pref n (Nat.le_refl n) = w := by
    funext i; simp [pref, i.isLt]
  rw [← hFull]
  exact hPref n (Nat.le_refl n)

/-- Modular ring/field `ZMod p` for prime `p` (represented as `Fin p`). -/
@[expose] public def ZMod (p : Nat) : Type := Fin p

/-- Construct a `CField (ZMod p)` for any prime `p ≥ 2` given explicit inverse check. -/
@[expose, implicit_reducible] public def mkPrimeField (p : Nat) (hp : 1 < p) (invFn : Fin p → Fin p)
    (hInv : ∀ a : Fin p, a.val ≠ 0 → (a.val * (invFn a).val) % p = 1) : CField (Fin p) where
  zero := ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩
  one := ⟨1, hp⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hp)⟩
  inv := invFn
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp; rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext; dsimp
    rw [Nat.add_mod_mod]
    have hle : a.val ≤ p := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp; rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  one_ne_zero := by
    intro h; have hv := congrArg Fin.val h; exact Nat.one_ne_zero hv
  mul_inv_cancel a ha := by
    apply Fin.ext; dsimp
    have hnz : a.val ≠ 0 := fun hz => ha (Fin.ext hz)
    exact hInv a hnz

public instance instCFieldFin2 : CField (Fin 2) :=
  mkPrimeField 2 (by decide) (fun a => a) (by decide)

public instance instCFieldFin3 : CField (Fin 3) :=
  mkPrimeField 3 (by decide) (fun a => a) (by decide)

public instance instCFieldFin5 : CField (Fin 5) :=
  mkPrimeField 5 (by decide)
    (fun a => ⟨(a.val * a.val * a.val) % 5, Nat.mod_lt _ (by decide)⟩)
    (by decide)

public instance instCFieldFin7 : CField (Fin 7) :=
  mkPrimeField 7 (by decide)
    (fun a => ⟨(a.val ^ 5) % 7, Nat.mod_lt _ (by decide)⟩)
    (by decide)

public instance instCFieldFin11 : CField (Fin 11) :=
  mkPrimeField 11 (by decide)
    (fun a => ⟨(a.val ^ 9) % 11, Nat.mod_lt _ (by decide)⟩)
    (by decide)

public instance (priority := high) instNeZero5 : NeZero 5 := ⟨by decide⟩
public instance (priority := high) instNeZero11 : NeZero 11 := ⟨by decide⟩

end SchurClifford

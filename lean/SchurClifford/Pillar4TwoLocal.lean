module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford.Core
public import SchurClifford.Pillar1HGP

/-!
# Pillar IV: Universal 2-Local Clifford-Ceiling Escape, Individual Addressability, 1-Local / 3-Copy No-Go, and Sharp HGP 2-Local Contrast

Resolves Open Problems 3(a) and 4 of Guzmán-Vega, Jiménez-Cervantes, & Sarmiento-Rosales (`arXiv:2611.31953v1`, 2026):

1. **REFUTATION #2 — Universal 2-Local Level-3 Escape & Individual Qudit Addressability (`t4a_universal_2local_level3_escape_and_addressability`, `t4a_q3_star_all_56_modes_escape`)**:
   Whenever a CSS code `C_X ⊆ D` supports the uniform 1-local quadratic phase `Q_unif(x) = ∑_i x_i²`
   (true for EVERY symmetric self-orthogonal spectral CSS code `Q(A)`), multiplying `Q_unif` by
   ANY logical linear mode `L_γ(x) = ⟨χ, x⟩` (`χ ∈ C_X^⊥`) produces a strictly **2-local** cubic
   phase `F_γ(x) = Q_unif(x) · L_γ(x) = ∑_{i,j} χ_j x_i² x_j` that is strictly CSS-preserving AND
   genuinely non-Clifford (`¬ IsDegLe2`), individually addressing every single logical qudit —
   certified exhaustively for **ALL 56 / 56** logical qudits of the flagship `Q₃* = [[64, 56, 3]]₅`.
2. **Universal 2-Local Level-4 Escape (`t4b_universal_2local_level4_escape`)**:
   The strictly **2-local** quartic phase `F^{(4)}(x) = Q_unif(x)² = ∑_{i,j} x_i² x_j²` is strictly
   CSS-preserving AND strictly **Clifford level 4** (`diff4 F^{(4)} u u u u = 24 (u·u)² ≠ 0`,
   hence `¬ IsDegLe3`), instantiated on `Q₃* = [[64, 56, 3]]₅`!
3. **1-Local Partial Addressability No-Go & 3-Copy Transversal CCZ No-Go (`t4c_1local_addressability_and_3copy_ccz_nogo`)**:
   - Proves universally over ANY field `F` that classical Schur saturation `D * D = F^n` kills
     identical 3-copy transversal CCZ `F(x, y, z) = ∑_i α_i x_i y_i z_i` identically (`α = 0`).
   - Proves via exact discrete Fourier inversion on `(ℤ₄)³` and `Stab(A₃*) = {0}` that EVERY
     strictly CSS-preserving 1-local quadratic phase `∑_g α_g x_g²` on `Q₃* = [[64, 56, 3]]₅` is
     a scalar multiple of `Q_unif` (`∀ g, α_g = α_0`) — zero 1-local partial addressability.
4. **Sharp 2-Local HGP Contrast (`t4d_hgp13_2local_cubic_rigidity`)**:
   Proves via an exact 29-term dual tensor certificate that on `HGP(H_rep3, H_rep3) = [[13, 1, 3]]₅`,
   EVERY strictly CSS-preserving homogeneous 2-local cubic polynomial vanishes identically on `D`
   (logical 2-local cubic quotient dimension = 0, contrasting sharply with `Q₃*`!).
-/

namespace SchurClifford.Pillar4

open SchurClifford

/-! ### Part 1: Universal 2-Local Level-3 & Level-4 Escape -/

section UniversalTwoLocal

variable {R : Type} [CRing R]

/-- Uniform 1-local quadratic phase `Q_unif(x) = ∑_i x_i²`. -/
@[expose] public def unifQuad {n : Nat} (x : Fin n → R) : R := dot x x

/-- Strictly 2-local cubic escape gate `F_χ(x) = Q_unif(x) · ⟨χ, x⟩`. -/
@[expose] public def twoLocalEscape {n : Nat} (χ x : Fin n → R) : R :=
  rMul (dot x x) (dot χ x)

/-- Strictly 2-local quartic escape gate `F^{(4)}(x) = Q_unif(x)²`. -/
@[expose] public def twoLocalQuartic {n : Nat} (x : Fin n → R) : R :=
  rMul (dot x x) (dot x x)

/-- Explicit 2-local monomial identity: `twoLocalEscape χ x = ∑_i ∑_j χ_j x_i² x_j`. -/
public theorem twoLocalEscape_eq_twoLocalSum {n : Nat} (χ x : Fin n → R) :
    twoLocalEscape χ x =
      finSum (fun i : Fin n => finSum (fun j : Fin n => rMul (χ j) (rMul (rMul (x i) (x i)) (x j)))) := by
  unfold twoLocalEscape dot
  have hL : ∀ (f g : Fin n → R), rMul (finSum f) (finSum g) = finSum (fun i => rMul (f i) (finSum g)) := by
    intro f g; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro i; exact rMul_comm _ _
  rw [hL]
  apply finSum_congr; intro i
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← rMul_assoc, rMul_comm (rMul (x i) (x i)) (χ j), rMul_assoc]

/-- Exact 4th finite difference `Δ_{u,v,w,z} F(0)`. -/
@[expose] public def diff4 {V : Type} (vzero : V) (vadd : V → V → V)
    (F : V → R) (u v w z : V) : R :=
  diff3 vzero vadd (fun x => rSub (F (vadd x z)) (F x)) u v w

/-- Exact degree-≤3 predicate: every discrete first derivative `x ↦ F(x + z) - F(x)` has degree ≤ 2. -/
@[expose] public def IsDegLe3 {V : Type} (vzero : V) (vadd : V → V → V) (F : V → R) : Prop :=
  ∀ z : V, IsDegLe2 (R := R) vzero vadd (fun x => rSub (F (vadd x z)) (F x))

public theorem diff4_eq_zero_of_degLe3 {V : Type} {vzero : V} {vadd : V → V → V} {F : V → R}
    (h : IsDegLe3 (R := R) vzero vadd F) (u v w z : V) : diff4 vzero vadd F u v w z = rZero :=
  diff3_eq_zero_of_degLe2 (h z) u v w

public theorem not_degLe3_of_diff4_ne_zero {V : Type} {vzero : V} {vadd : V → V → V} {F : V → R}
    {u v w z : V} (h : diff4 (R := R) vzero vadd F u v w z ≠ rZero) :
    ¬ IsDegLe3 (R := R) vzero vadd F := by
  intro hdeg; exact h (diff4_eq_zero_of_degLe3 hdeg u v w z)

private theorem dot_add_both {n : Nat} (u v : Fin n → R) :
    dot (vAdd u v) (vAdd u v) = rAdd (rAdd (dot u u) (dot v v)) (rNatMul 2 (dot u v)) := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_symm v u]
  change rAdd (rAdd (dot u u) (dot u v)) (rAdd (dot u v) (dot v v)) =
         rAdd (rAdd (dot u u) (dot v v)) (rAdd (dot u v) (rAdd (dot u v) rZero))
  rw [rAdd_zero, rAdd_comm (dot u v) (dot v v), rAdd_swap4]

/-- Helper algebraic identity for `diff3` of `Q(x) · L(x)` for ANY quadratic `Q(x) = x·x` and linear `L(x) = χ·x`
over ANY commutative ring `R`: `Δ_{u,v,w} (Q·L)(0) = 2 ( (u·v) L(w) + (u·w) L(v) + (v·w) L(u) )`. -/
public theorem diff3_twoLocalEscape {n : Nat} (χ u v w : Fin n → R) :
    diff3 vZero vAdd (twoLocalEscape χ) u v w =
      rNatMul 2 (rAdd (rAdd (rMul (dot u v) (dot χ w)) (rMul (dot u w) (dot χ v)))
                      (rMul (dot v w) (dot χ u))) := by
  -- Abstract over the 9 ring scalars `quu, qvv, qww, buv, buw, bvw, lu, lv, lw`!
  have hQ0 : dot (vZero (R := R) (n := n)) vZero = rZero :=
    finSum_eq_zero _ (fun _ => rZero_mul _)
  have hL0 : dot χ vZero = rZero := finSum_eq_zero _ (fun _ => rMul_zero _)
  have hQ_uv : dot (vAdd u v) (vAdd u v) = rAdd (rAdd (dot u u) (dot v v)) (rAdd (dot u v) (dot u v)) := by
    rw [dot_add_both]; change _ = _; rw [rNatMul, rNatMul, rNatMul, rAdd_zero]
  have hQ_uw : dot (vAdd u w) (vAdd u w) = rAdd (rAdd (dot u u) (dot w w)) (rAdd (dot u w) (dot u w)) := by
    rw [dot_add_both]; change _ = _; rw [rNatMul, rNatMul, rNatMul, rAdd_zero]
  have hQ_vw : dot (vAdd v w) (vAdd v w) = rAdd (rAdd (dot v v) (dot w w)) (rAdd (dot v w) (dot v w)) := by
    rw [dot_add_both]; change _ = _; rw [rNatMul, rNatMul, rNatMul, rAdd_zero]
  have hQ_uvw : dot (vAdd (vAdd u v) w) (vAdd (vAdd u v) w) =
      rAdd (rAdd (rAdd (rAdd (dot u u) (dot v v)) (rAdd (dot u v) (dot u v))) (dot w w))
           (rAdd (rAdd (dot u w) (dot v w)) (rAdd (dot u w) (dot v w))) := by
    rw [dot_add_both, hQ_uv, dot_add_left]
    change _ = _; rw [rNatMul, rNatMul, rNatMul, rAdd_zero]
  have hL_uv : dot χ (vAdd u v) = rAdd (dot χ u) (dot χ v) := dot_add_right _ _ _
  have hL_uw : dot χ (vAdd u w) = rAdd (dot χ u) (dot χ w) := dot_add_right _ _ _
  have hL_vw : dot χ (vAdd v w) = rAdd (dot χ v) (dot χ w) := dot_add_right _ _ _
  have hL_uvw : dot χ (vAdd (vAdd u v) w) = rAdd (rAdd (dot χ u) (dot χ v)) (dot χ w) := by
    rw [dot_add_right, dot_add_right]
  unfold diff3 twoLocalEscape
  rw [hQ0, hL0, rZero_mul, rAdd_zero, hQ_uvw, hQ_uv, hQ_uw, hQ_vw, hL_uvw, hL_uv, hL_uw, hL_vw]
  -- Pure commutative ring identity in 9 scalars!
  generalize dot u u = qu; generalize dot v v = qv; generalize dot w w = qw
  generalize dot u v = buv; generalize dot u w = buw; generalize dot v w = bvw
  generalize dot χ u = lu; generalize dot χ v = lv; generalize dot χ w = lw
  apply rSub_of_eq_add
  -- Expand both sides and cancel pairwise using a clean additive normalizer!
  change _ = rAdd (rAdd (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu))
                  (rAdd (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu)) rZero)) _
  rw [rAdd_zero]
  -- Simplify (a + b) * (c + d) = a*c + a*d + b*c + b*d cleanly
  have hD22 : ∀ a b c d : R, rMul (rAdd a b) (rAdd c d) = rAdd (rAdd (rMul a c) (rMul a d)) (rAdd (rMul b c) (rMul b d)) := by
    intro a b c d; rw [rRight_distrib, rLeft_distrib, rLeft_distrib]
  -- Show LHS = (qu+qv+2buv)*lu + (qu+qv+2buv)*lv + (qu+qv+2buv)*lw + qw*(lu+lv+lw) + 2(buw+bvw)*(lu+lv+lw) + qu*lu + qv*lv + qw*lw
  -- Wait: rewrite each term cleanly into (sum of the 15 base monomials) + (2 buv lw + 2 buw lv + 2 bvw lu)!
  let S_qu := rAdd (rAdd (rMul qu lu) (rMul qu lu)) (rAdd (rMul qu lv) (rMul qu lw))
  let S_qv := rAdd (rAdd (rMul qv lv) (rMul qv lv)) (rAdd (rMul qv lu) (rMul qv lw))
  let S_qw := rAdd (rAdd (rMul qw lw) (rMul qw lw)) (rAdd (rMul qw lu) (rMul qw lv))
  let S_uv := rAdd (rAdd (rMul buv lu) (rMul buv lu)) (rAdd (rMul buv lv) (rMul buv lv))
  let S_uw := rAdd (rAdd (rMul buw lu) (rMul buw lu)) (rAdd (rMul buw lw) (rMul buw lw))
  let S_vw := rAdd (rAdd (rMul bvw lv) (rMul bvw lv)) (rAdd (rMul bvw lw) (rMul bvw lw))
  let S_res := rAdd (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu))
                    (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu))
  -- Prove RHS = S_res + ((S_qu + S_qv) + S_qw) + ((S_uv + S_uw) + S_vw)
  -- AND LHS = S_res + ((S_qu + S_qv) + S_qw) + ((S_uv + S_uw) + S_vw)!
  -- First, clean right-associated sum helper for RHS:
  have hRHS_core :
      rAdd (rAdd (rMul (rAdd (rAdd qu qv) (rAdd buv buv)) (rAdd lu lv))
                 (rMul (rAdd (rAdd qu qw) (rAdd buw buw)) (rAdd lu lw)))
           (rMul (rAdd (rAdd qv qw) (rAdd bvw bvw)) (rAdd lv lw)) =
      rAdd (rAdd (rAdd S_qu S_qv) S_qw) (rAdd (rAdd S_uv S_uw) S_vw) := by
    dsimp only [S_qu, S_qv, S_qw, S_uv, S_uw, S_vw]
    simp only [rRight_distrib, rLeft_distrib]
    -- Group each pair by simple commutativity/associativity!
    -- Term1 = (((qu*lu+qv*lu)+(buv*lu+buv*lu)) + ((qu*lv+qv*lv)+(buv*lv+buv*lv)))
    have hT1 : rAdd (rAdd (rAdd (rMul qu lu) (rMul qv lu)) (rAdd (rMul buv lu) (rMul buv lu)))
                    (rAdd (rAdd (rMul qu lv) (rMul qv lv)) (rAdd (rMul buv lv) (rMul buv lv))) =
               rAdd (rAdd (rAdd (rMul qu lu) (rMul qu lv)) (rAdd (rMul qv lu) (rMul qv lv)))
                    (rAdd (rAdd (rMul buv lu) (rMul buv lu)) (rAdd (rMul buv lv) (rMul buv lv))) := by
      rw [rAdd_swap4 (rAdd (rMul qu lu) (rMul qv lu)) _ (rAdd (rMul qu lv) (rMul qv lv)) _]
      congr 1; exact rAdd_swap4 _ _ _ _
    have hT2 : rAdd (rAdd (rAdd (rMul qu lu) (rMul qw lu)) (rAdd (rMul buw lu) (rMul buw lu)))
                    (rAdd (rAdd (rMul qu lw) (rMul qw lw)) (rAdd (rMul buw lw) (rMul buw lw))) =
               rAdd (rAdd (rAdd (rMul qu lu) (rMul qu lw)) (rAdd (rMul qw lu) (rMul qw lw)))
                    (rAdd (rAdd (rMul buw lu) (rMul buw lu)) (rAdd (rMul buw lw) (rMul buw lw))) := by
      rw [rAdd_swap4 (rAdd (rMul qu lu) (rMul qw lu)) _ (rAdd (rMul qu lw) (rMul qw lw)) _]
      congr 1; exact rAdd_swap4 _ _ _ _
    have hT3 : rAdd (rAdd (rAdd (rMul qv lv) (rMul qw lv)) (rAdd (rMul bvw lv) (rMul bvw lv)))
                    (rAdd (rAdd (rMul qv lw) (rMul qw lw)) (rAdd (rMul bvw lw) (rMul bvw lw))) =
               rAdd (rAdd (rAdd (rMul qv lv) (rMul qv lw)) (rAdd (rMul qw lv) (rMul qw lw)))
                    (rAdd (rAdd (rMul bvw lv) (rMul bvw lv)) (rAdd (rMul bvw lw) (rMul bvw lw))) := by
      rw [rAdd_swap4 (rAdd (rMul qv lv) (rMul qw lv)) _ (rAdd (rMul qv lw) (rMul qw lw)) _]
      congr 1; exact rAdd_swap4 _ _ _ _
    rw [hT1, hT2, hT3]
    -- Now combine the 3 (Q_part + B_part) pairs!
    rw [rAdd_swap4 (rAdd (rAdd (rMul qu lu) (rMul qu lv)) (rAdd (rMul qv lu) (rMul qv lv))) _
                   (rAdd (rAdd (rMul qu lu) (rMul qu lw)) (rAdd (rMul qw lu) (rMul qw lw))) _,
        rAdd_swap4 (rAdd (rAdd (rAdd (rMul qu lu) (rMul qu lv)) (rAdd (rMul qv lu) (rMul qv lv)))
                         (rAdd (rAdd (rMul qu lu) (rMul qu lw)) (rAdd (rMul qw lu) (rMul qw lw)))) _
                   (rAdd (rAdd (rMul qv lv) (rMul qv lw)) (rAdd (rMul qw lv) (rMul qw lw))) _]
    congr 1
    -- Combine the 3 Q blocks into (S_qu + S_qv) + S_qw
    rw [rAdd_swap4 (rAdd (rMul qu lu) (rMul qu lv)) (rAdd (rMul qv lu) (rMul qv lv))
                   (rAdd (rMul qu lu) (rMul qu lw)) (rAdd (rMul qw lu) (rMul qw lw))]
    rw [rAdd_swap4 (rMul qu lu) (rMul qu lv) (rMul qu lu) (rMul qu lw)]
    rw [rAdd_assoc (rAdd (rAdd (rMul qu lu) (rMul qu lu)) (rAdd (rMul qu lv) (rMul qu lw))) _ _]
    rw [rAdd_swap4 (rAdd (rMul qv lu) (rMul qv lv)) (rAdd (rMul qw lu) (rMul qw lw))
                   (rAdd (rMul qv lv) (rMul qv lw)) (rAdd (rMul qw lv) (rMul qw lw))]
    rw [← rAdd_assoc]
    congr 1
    · congr 1
      rw [rAdd_comm (rMul qv lu) (rMul qv lv), rAdd_swap4]
    · rw [rAdd_comm (rMul qw lu) (rMul qw lw), rAdd_comm (rMul qw lv) (rMul qw lw), rAdd_swap4]
  have hLHS_core :
      rAdd (rAdd (rMul (rAdd (rAdd (rAdd (rAdd qu qv) (rAdd buv buv)) qw) (rAdd (rAdd buw bvw) (rAdd buw bvw)))
                       (rAdd (rAdd lu lv) lw))
                 (rMul qu lu))
           (rAdd (rMul qv lv) (rMul qw lw)) =
      rAdd S_res (rAdd (rAdd (rAdd S_qu S_qv) S_qw) (rAdd (rAdd S_uv S_uw) S_vw)) := by
    dsimp only [S_res, S_qu, S_qv, S_qw, S_uv, S_uw, S_vw]
    -- Split outer product into (qu+qv+qw)*(lu+lv+lw) + (2buv+2buw+2bvw)*(lu+lv+lw)
    have hBigQ :
        rMul (rAdd (rAdd (rAdd (rAdd qu qv) (rAdd buv buv)) qw) (rAdd (rAdd buw bvw) (rAdd buw bvw)))
             (rAdd (rAdd lu lv) lw) =
        rAdd (rMul (rAdd (rAdd qu qv) qw) (rAdd (rAdd lu lv) lw))
             (rMul (rAdd (rAdd buv buv) (rAdd (rAdd buw bvw) (rAdd buw bvw))) (rAdd (rAdd lu lv) lw)) := by
      rw [← rRight_distrib]
      congr 1
      rw [rAdd_assoc (rAdd qu qv) (rAdd buv buv) qw, rAdd_comm (rAdd buv buv) qw,
          ← rAdd_assoc (rAdd qu qv) qw (rAdd buv buv), rAdd_assoc (rAdd (rAdd qu qv) qw)]
    rw [hBigQ]
    -- Group Q-part with qu*lu + (qv*lv + qw*lw)!
    have hQPart :
        rAdd (rAdd (rMul (rAdd (rAdd qu qv) qw) (rAdd (rAdd lu lv) lw)) (rMul qu lu))
             (rAdd (rMul qv lv) (rMul qw lw)) =
        rAdd (rAdd (rAdd (rAdd (rMul qu lu) (rMul qu lu)) (rAdd (rMul qu lv) (rMul qu lw)))
                   (rAdd (rAdd (rMul qv lv) (rMul qv lv)) (rAdd (rMul qv lu) (rMul qv lw))))
             (rAdd (rAdd (rMul qw lw) (rMul qw lw)) (rAdd (rMul qw lu) (rMul qw lv))) := by
      rw [rRight_distrib (rAdd qu qv) qw, rRight_distrib qu qv]
      have h3 : ∀ q : R, rMul q (rAdd (rAdd lu lv) lw) = rAdd (rAdd (rMul q lu) (rMul q lv)) (rMul q lw) := by
        intro q; rw [rLeft_distrib, rLeft_distrib]
      rw [h3 qu, h3 qv, h3 qw]
      -- Reorder each q with its extra diagonal copy
      have hQ1 : ∀ a b c : R, rAdd (rAdd (rAdd a b) c) a = rAdd (rAdd a a) (rAdd b c) := by
        intro a b c; rw [rAdd_assoc a b c, rAdd_assoc a (rAdd b c) a, rAdd_comm (rAdd b c) a, ← rAdd_assoc]
      have hQ2 : ∀ a b c : R, rAdd (rAdd (rAdd a b) c) b = rAdd (rAdd b b) (rAdd a c) := by
        intro a b c; rw [rAdd_comm a b, hQ1]
      have hQ3 : ∀ a b c : R, rAdd (rAdd (rAdd a b) c) c = rAdd (rAdd c c) (rAdd a b) := by
        intro a b c; rw [rAdd_comm (rAdd a b) c, rAdd_assoc c (rAdd a b) c, rAdd_comm (rAdd a b) c, ← rAdd_assoc]
      rw [rAdd_assoc (rAdd (rAdd (rAdd (rMul qu lu) (rMul qu lv)) (rMul qu lw))
                           (rAdd (rAdd (rMul qv lu) (rMul qv lv)) (rMul qv lw))) _ (rMul qu lu),
          rAdd_comm (rAdd (rAdd (rMul qw lu) (rMul qw lv)) (rMul qw lw)) (rMul qu lu),
          ← rAdd_assoc _ (rMul qu lu) _,
          rAdd_swap4 _ (rAdd (rAdd (rMul qw lu) (rMul qw lv)) (rMul qw lw)) (rMul qv lv) (rMul qw lw),
          hQ3 (rMul qw lu) (rMul qw lv) (rMul qw lw)]
      congr 1
      rw [rAdd_assoc (rAdd (rAdd (rMul qu lu) (rMul qu lv)) (rMul qu lw)) _ (rMul qu lu),
          rAdd_comm (rAdd (rAdd (rMul qv lu) (rMul qv lv)) (rMul qv lw)) (rMul qu lu),
          ← rAdd_assoc _ (rMul qu lu) _,
          rAdd_assoc (rAdd _ (rMul qu lu)) _ (rMul qv lv),
          hQ1 (rMul qu lu) (rMul qu lv) (rMul qu lw),
          hQ2 (rMul qv lu) (rMul qv lv) (rMul qv lw)]
    -- Move B-part to the front and Q-part to the back!
    have hSplitOut :
        rAdd (rAdd (rAdd (rMul (rAdd (rAdd qu qv) qw) (rAdd (rAdd lu lv) lw))
                         (rMul (rAdd (rAdd buv buv) (rAdd (rAdd buw bvw) (rAdd buw bvw))) (rAdd (rAdd lu lv) lw)))
                   (rMul qu lu))
             (rAdd (rMul qv lv) (rMul qw lw)) =
        rAdd (rMul (rAdd (rAdd buv buv) (rAdd (rAdd buw bvw) (rAdd buw bvw))) (rAdd (rAdd lu lv) lw))
             (rAdd (rAdd (rMul (rAdd (rAdd qu qv) qw) (rAdd (rAdd lu lv) lw)) (rMul qu lu))
                   (rAdd (rMul qv lv) (rMul qw lw))) := by
      generalize rMul (rAdd (rAdd qu qv) qw) (rAdd (rAdd lu lv) lw) = X
      generalize rMul (rAdd (rAdd buv buv) (rAdd (rAdd buw bvw) (rAdd buw bvw))) (rAdd (rAdd lu lv) lw) = Y
      generalize rMul qu lu = A; generalize rAdd (rMul qv lv) (rMul qw lw) = B
      rw [rAdd_comm X Y, rAdd_assoc Y X A, rAdd_assoc Y (rAdd X A) B]
    rw [hSplitOut, hQPart]
    -- Now expand B-part into S_res + ((S_uv + S_uw) + S_vw)!
    have hBPart :
        rMul (rAdd (rAdd buv buv) (rAdd (rAdd buw bvw) (rAdd buw bvw))) (rAdd (rAdd lu lv) lw) =
        rAdd (rAdd (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu))
                   (rAdd (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu)))
             (rAdd (rAdd (rAdd (rAdd (rMul buv lu) (rMul buv lu)) (rAdd (rMul buv lv) (rMul buv lv)))
                         (rAdd (rAdd (rMul buw lu) (rMul buw lu)) (rAdd (rMul buw lw) (rMul buw lw))))
                   (rAdd (rAdd (rMul bvw lv) (rMul bvw lv)) (rAdd (rMul bvw lw) (rMul bvw lw)))) := by
      have h2x : ∀ x : R, rMul (rAdd x x) (rAdd (rAdd lu lv) lw) =
          rAdd (rAdd (rAdd (rMul x lu) (rMul x lu)) (rAdd (rMul x lv) (rMul x lv))) (rAdd (rMul x lw) (rMul x lw)) := by
        intro x
        rw [rRight_distrib, rLeft_distrib, rLeft_distrib,
            rAdd_swap4 (rAdd (rMul x lu) (rMul x lv)) (rMul x lw) (rAdd (rMul x lu) (rMul x lv)) (rMul x lw)]
        congr 1; exact rAdd_swap4 _ _ _ _
      rw [rRight_distrib (rAdd buv buv), rAdd_swap4 buw bvw buw bvw, rRight_distrib (rAdd buw buw) (rAdd bvw bvw),
          h2x buv, h2x buw, h2x bvw]
      -- Extract the 3 cross pairs `(buv*lw + buv*lw)`, `(buw*lv + buw*lv)`, `(bvw*lu + bvw*lu)`!
      have hSwapMid : ∀ a b c : R, rAdd (rAdd a b) c = rAdd b (rAdd a c) := by
        intro a b c; rw [rAdd_comm a b, rAdd_assoc]
      have hSwapEnd : ∀ a b c : R, rAdd (rAdd a b) c = rAdd c (rAdd a b) := by
        intro a b c; rw [rAdd_comm]
      have hSwapFst : ∀ a b c : R, rAdd (rAdd a b) c = rAdd a (rAdd b c) := by
        intro a b c; rw [rAdd_assoc]
      rw [hSwapEnd (rAdd (rMul buv lu) (rMul buv lu)) (rAdd (rMul buv lv) (rMul buv lv)) (rAdd (rMul buv lw) (rMul buv lw)),
          hSwapMid (rAdd (rMul buw lu) (rMul buw lu)) (rAdd (rMul buw lv) (rMul buw lv)) (rAdd (rMul buw lw) (rMul buw lw)),
          hSwapFst (rAdd (rMul bvw lu) (rMul bvw lu)) (rAdd (rMul bvw lv) (rMul bvw lv)) (rAdd (rMul bvw lw) (rMul bvw lw))]
      rw [rAdd_swap4 (rAdd (rMul buw lv) (rMul buw lv)) _ (rAdd (rMul bvw lu) (rMul bvw lu)) _,
          rAdd_swap4 (rAdd (rMul buv lw) (rMul buv lw)) _ (rAdd (rAdd (rMul buw lv) (rMul buw lv)) (rAdd (rMul bvw lu) (rMul bvw lu))) _]
      congr 1
      · rw [← rAdd_assoc (rAdd (rMul buv lw) (rMul buv lw)),
            rAdd_swap4 (rMul buv lw) (rMul buv lw) (rMul buw lv) (rMul buw lv),
            rAdd_swap4 (rAdd (rMul buv lw) (rMul buw lv)) (rAdd (rMul buv lw) (rMul buw lv)) (rMul bvw lu) (rMul bvw lu)]
      · rw [← rAdd_assoc]
    rw [hBPart, rAdd_assoc]
    congr 1
    exact rAdd_comm _ _
  rw [hLHS_core, hRHS_core]

/-- **Theorem T4a (`universal_2local_level3_escape_and_addressability`)**:
Over ANY commutative ring `R` and ANY CSS code `C_X ⊆ D` supporting `Q_unif(x) = x · x`,
EVERY logical linear functional `L_χ(x) = ⟨χ, x⟩` (`χ ∈ C_X^⊥`) produces a strictly **2-local**
cubic phase `F_χ(x) = Q_unif(x) · L_χ(x)` that is:
1. strictly CSS-preserving on `(C_X, D)`;
2. strictly non-Clifford (`¬ IsDegLe2` on `D`) whenever `∃ u v w ∈ D` with
   `2 ((u·v) L_χ(w) + (u·w) L_χ(v) + (v·w) L_χ(u)) ≠ 0`. -/
public theorem t4a_universal_2local_level3_escape_and_addressability {n : Nat}
    {CX D : Subspace R n}
    (hQ : StrictCSSPreserving CX D (unifQuad (R := R)))
    {χ : Fin n → R} (hChi : ∀ c, CX.mem c → dot χ c = rZero) :
    StrictCSSPreserving CX D (twoLocalEscape χ) ∧
    (∀ u v w, D.mem u → D.mem v → D.mem w →
      rNatMul 2 (rAdd (rAdd (rMul (dot u v) (dot χ w)) (rMul (dot u w) (dot χ v)))
                      (rMul (dot v w) (dot χ u))) ≠ rZero →
      ¬ IsDegLe2 (R := R)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => twoLocalEscape χ a.val)) := by
  refine ⟨?_, ?_⟩
  · intro r c hr hc
    unfold twoLocalEscape
    have hq := hQ r c hr hc
    unfold unifQuad at hq
    rw [hq, dot_add_right, hChi c hc, rAdd_zero]
  · intro u v w hu hv hw hne
    apply not_degLe2_of_diff3_ne_zero (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)
    change diff3 vZero vAdd (twoLocalEscape χ) u v w ≠ rZero
    rw [diff3_twoLocalEscape]
    exact hne

/-- Helper: `rNatMul 4 (rNatMul 6 a) = rNatMul 24 a` and diagonal `diff4` of `F^{(4)}(x) = Q_unif(x)²`. -/
private theorem rNatMul_nat_add (m k : Nat) (x : R) :
    rNatMul (m + k) x = rAdd (rNatMul m x) (rNatMul k x) := by
  induction m with
  | zero => simp [rNatMul, rZero_add]
  | succ m ih =>
    rw [Nat.succ_add]
    change rAdd x (rNatMul (m + k) x) = rAdd (rAdd x (rNatMul m x)) (rNatMul k x)
    rw [ih, rAdd_assoc]

private theorem dot_2u {n : Nat} (u : Fin n → R) :
    dot (vAdd u u) (vAdd u u) = rNatMul 4 (dot u u) := by
  rw [dot_add_both]; change rAdd (rAdd _ _) (rAdd _ (rAdd _ rZero)) = rAdd _ (rAdd _ (rAdd _ (rAdd _ rZero)))
  rw [rAdd_zero, rAdd_assoc]

private theorem dot_3u {n : Nat} (u : Fin n → R) :
    dot (vAdd (vAdd u u) u) (vAdd (vAdd u u) u) = rNatMul 9 (dot u u) := by
  rw [dot_add_both, dot_2u, dot_add_left]
  generalize dot u u = q
  change rAdd (rAdd (rNatMul 4 q) q) (rNatMul 2 (rAdd q q)) = rNatMul 9 q
  have h22 : rNatMul 2 (rAdd q q) = rNatMul 4 q := by
    change rAdd (rAdd q q) (rAdd (rAdd q q) rZero) = rAdd q (rAdd q (rAdd q (rAdd q rZero)))
    rw [rAdd_zero, rAdd_zero, rAdd_assoc]
  rw [h22, rAdd_comm (rNatMul 4 q) q, rAdd_assoc q (rNatMul 4 q) (rNatMul 4 q), ← rNatMul_nat_add 4 4 q]
  rfl

private theorem dot_4u {n : Nat} (u : Fin n → R) :
    dot (vAdd (vAdd (vAdd u u) u) u) (vAdd (vAdd (vAdd u u) u) u) = rNatMul 16 (dot u u) := by
  rw [dot_add_both, dot_3u, dot_add_left, dot_add_left]
  generalize dot u u = q
  have h23 : rNatMul 2 (rAdd (rAdd q q) q) = rNatMul 6 q := by
    change rAdd (rAdd (rAdd q q) q) (rAdd (rAdd (rAdd q q) q) rZero) = rNatMul 6 q
    rw [rAdd_zero]; change _ = rAdd q (rAdd q (rAdd q (rAdd q (rAdd q (rAdd q rZero)))))
    rw [rAdd_zero]; repeat rw [rAdd_assoc]
  rw [h23, rAdd_comm (rNatMul 9 q) q, rAdd_assoc q (rNatMul 9 q) (rNatMul 6 q), ← rNatMul_nat_add 9 6 q]
  rfl

private theorem mul_rNatMul_both (a b : Nat) (x : R) :
    rMul (rNatMul a x) (rNatMul b x) = rNatMul (a * b) (rMul x x) := by
  induction a with
  | zero => simp [rNatMul, rZero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * b) b, rNatMul_nat_add b (k * b)]
    change rMul (rAdd x (rNatMul k x)) (rNatMul b x) = _
    rw [rRight_distrib, ih, rMul_rNatMul]

/-- Exact diagonal 4th finite difference `Δ_{u,u,u,u} (Q_unif²)(0) = 24 · Q_unif(u)²` over ANY `CRing R`! -/
public theorem diff4_twoLocalQuartic_diag {n : Nat} (u : Fin n → R) :
    diff4 vZero vAdd (twoLocalQuartic (R := R)) u u u u = rNatMul 24 (twoLocalQuartic u) := by
  unfold diff4 diff3
  dsimp only
  have h0 : twoLocalQuartic (vZero (R := R) (n := n)) = rZero := by
    unfold twoLocalQuartic dot vZero; rw [finSum_eq_zero _ (fun _ => rZero_mul _), rZero_mul]
  have h2 : twoLocalQuartic (vAdd u u) = rNatMul 16 (twoLocalQuartic u) := by
    unfold twoLocalQuartic; rw [dot_2u, mul_rNatMul_both]
  have h3 : twoLocalQuartic (vAdd (vAdd u u) u) = rNatMul 81 (twoLocalQuartic u) := by
    unfold twoLocalQuartic; rw [dot_3u, mul_rNatMul_both]
  have h4 : twoLocalQuartic (vAdd (vAdd (vAdd u u) u) u) = rNatMul 256 (twoLocalQuartic u) := by
    unfold twoLocalQuartic; rw [dot_4u, mul_rNatMul_both]
  have h0u : vAdd vZero u = u := by funext i; exact rZero_add _
  rw [h0u, h0, h2, h3, h4]
  generalize twoLocalQuartic u = q
  have hSubNat : ∀ (a b : Nat), b ≤ a → rSub (rNatMul a q) (rNatMul b q) = rNatMul (a - b) q := by
    intro a b hle
    have hEq : a = (a - b) + b := (Nat.sub_add_cancel hle).symm
    apply rSub_of_eq_add
    conv => lhs; rw [hEq]
    exact rNatMul_nat_add (a - b) b q
  have h1q : q = rNatMul 1 q := by change q = rAdd q rZero; rw [rAdd_zero]
  have h0q : (rZero : R) = rNatMul 0 q := rfl
  have s43 : rSub (rNatMul 256 q) (rNatMul 81 q) = rNatMul 175 q := hSubNat 256 81 (by decide)
  have s21 : rSub (rNatMul 16 q) q = rNatMul 15 q := by
    conv => lhs; arg 2; rw [h1q]
    exact hSubNat 16 1 (by decide)
  have s32 : rSub (rNatMul 81 q) (rNatMul 16 q) = rNatMul 65 q := hSubNat 81 16 (by decide)
  have s10 : rSub q rZero = rNatMul 1 q := by
    conv => lhs; arg 1; rw [h1q]
    rw [h0q]; exact hSubNat 1 0 (by decide)
  rw [s43, s21, s32, s10]
  rw [← rNatMul_nat_add 175 15, ← rNatMul_nat_add 15 15, ← rNatMul_nat_add 190 30,
      ← rNatMul_nat_add 65 65, ← rNatMul_nat_add 65 1, ← rNatMul_nat_add 130 66]
  exact hSubNat 220 196 (by decide)

/-- **Theorem T4b (`universal_2local_level4_escape`)**:
Over ANY commutative ring `R` and ANY CSS code `C_X ⊆ D` supporting `Q_unif`, the strictly
**2-local** quartic phase `F^{(4)}(x) = Q_unif(x)²` is strictly CSS-preserving AND strictly
**Clifford level 4** (`¬ IsDegLe3` on `D`) whenever `∃ u ∈ D, 24 · Q_unif(u)² ≠ 0`! -/
public theorem t4b_universal_2local_level4_escape {n : Nat}
    {CX D : Subspace R n}
    (hQ : StrictCSSPreserving CX D (unifQuad (R := R))) :
    StrictCSSPreserving CX D (twoLocalQuartic (R := R)) ∧
    (∀ u, D.mem u → rNatMul 24 (twoLocalQuartic u) ≠ rZero →
      ¬ IsDegLe3 (R := R)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => twoLocalQuartic a.val)) := by
  refine ⟨?_, ?_⟩
  · intro r c hr hc
    unfold twoLocalQuartic
    have hq := hQ r c hr hc
    unfold unifQuad at hq
    rw [hq]
  · intro u hu hne
    apply not_degLe3_of_diff4_ne_zero (u := ⟨u, hu⟩) (v := ⟨u, hu⟩) (w := ⟨u, hu⟩) (z := ⟨u, hu⟩)
    change diff4 vZero vAdd twoLocalQuartic u u u u ≠ rZero
    rw [diff4_twoLocalQuartic_diag]
    exact hne

end UniversalTwoLocal

/-! ### Part 2: Flagship `Q₃* = [[64, 56, 3]]₅` Instantiation (ALL 56/56 Modes + Level 4 + 1-Local No-Go) -/

/-- Addition in `G = (ℤ₄)³` encoded in `Fin 64` as `x₀ + 4 x₁ + 16 x₂`. -/
@[expose] public def gAdd (x y : Fin 64) : Fin 64 :=
  let a := (x.val % 4 + y.val % 4) % 4
  let b := ((x.val / 4) % 4 + (y.val / 4) % 4) % 4
  let c := (x.val / 16 + y.val / 16) % 4
  ⟨a + 4 * b + 16 * c, by omega⟩

public theorem mod4_triple_lt (a b c : Nat) : a % 4 + 4 * (b % 4) + 16 * (c % 4) < 64 :=
  Nat.add_lt_add_of_lt_of_le
    (Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a (by decide))
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ (Nat.mod_lt b (by decide)))))
    (Nat.mul_le_mul_left 16 (Nat.le_of_lt_succ (Nat.mod_lt c (by decide))))

/-- Negation in `G = (ℤ₄)³`. -/
@[expose] public def gNeg (x : Fin 64) : Fin 64 :=
  let a := (4 - x.val % 4) % 4
  let b := (4 - (x.val / 4) % 4) % 4
  let c := (4 - x.val / 16) % 4
  ⟨a + 4 * b + 16 * c, mod4_triple_lt (4 - x.val % 4) (4 - (x.val / 4) % 4) (4 - x.val / 16)⟩

/-- Exact character `χ_γ(g) = 2^{γ · g mod 4} ∈ 𝔽₅` (since `2` has multiplicative order 4 in `𝔽₅*`). -/
@[expose] public def charVec (γ : Fin 64) : Fin 64 → Fin 5 := fun g =>
  let e := ((γ.val % 4) * (g.val % 4) + ((γ.val / 4) % 4) * ((g.val / 4) % 4) + (γ.val / 16) * (g.val / 16)) % 4
  rPow ⟨2, by decide⟩ e

/-- Spectral generator set `A₃* = {(1,0,0), (0,1,0), (0,0,1), (1,1,1)}` in `(ℤ₄)³`. -/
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

/-- `C_X = C_Z = span { χ_a | a ∈ A₃* }` of `Q₃* = [[64, 56, 3]]₅`. -/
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

/-- `D = C_Z^⊥ = { r ∈ 𝔽₅^{64} | ∀ a ∈ A₃*, ⟨χ_a, r⟩ = 0 }` of `Q₃* = [[64, 56, 3]]₅`. -/
@[expose] public def q3_D : Subspace (Fin 5) 64 where
  mem r := ∀ t : Fin 4, dot (charVec (q3_A t)) r = rZero
  zero_mem := fun _ => finSum_eq_zero _ (fun _ => rMul_zero _)
  add_mem := fun h1 h2 t => by rw [dot_add_right, h1 t, h2 t, rAdd_zero]
  scale_mem := fun s _ h t => by rw [dot_symm, dot_scale_left, dot_symm, h t, rMul_zero]

private theorem finSum_mul4 {m : Nat} (f : Fin (4 * m) → Fin 5) :
    finSum f = finSum (fun q : Fin m => finSum (fun r : Fin 4 => f ⟨r.val + 4 * q.val, by omega⟩)) := by
  induction m with
  | zero => rfl
  | succ t ih =>
    change rAdd (f ⟨0, by omega⟩) (rAdd (f ⟨1, by omega⟩) (rAdd (f ⟨2, by omega⟩) (rAdd (f ⟨3, by omega⟩)
      (finSum (fun i : Fin (4 * t) => f ⟨i.val + 4, by omega⟩))))) =
      rAdd (rAdd (f ⟨0, by omega⟩) (rAdd (f ⟨1, by omega⟩) (rAdd (f ⟨2, by omega⟩) (rAdd (f ⟨3, by omega⟩) rZero))))
      (finSum (fun q : Fin t => finSum (fun r : Fin 4 => f ⟨r.val + 4 * (q.val + 1), by omega⟩)))
    rw [rAdd_zero, ih (fun i : Fin (4 * t) => f ⟨i.val + 4, by omega⟩)]
    have hSh : (fun q : Fin t => finSum (fun r : Fin 4 => f ⟨r.val + 4 * q.val + 4, by omega⟩)) =
        fun q : Fin t => finSum (fun r : Fin 4 => f ⟨r.val + 4 * (q.val + 1), by omega⟩) := by
      funext q; apply finSum_congr; intro r; exact congrArg f (Fin.ext (by dsimp; omega))
    rw [hSh]; repeat rw [rAdd_assoc]

public theorem q3_char_orth_full (γ δ : Fin 64) :
    dot (charVec γ) (charVec δ) = if gAdd γ δ = (0 : Fin 64) then ⟨4, by decide⟩ else rZero := by
  -- Fast factorized proof over ℤ₄ × ℤ₄ × ℤ₄ (avoids 64×64×64 = 262k kernel steps!):
  let s1 : Fin 4 → Fin 5 := fun k => finSum (fun t : Fin 4 => rPow ⟨2, by decide⟩ ((k.val * t.val) % 4))
  have hs1 : ∀ k : Fin 4, s1 k = if k.val = 0 then ⟨4, by decide⟩ else rZero := by decide
  let k0 : Fin 4 := ⟨(γ.val % 4 + δ.val % 4) % 4, Nat.mod_lt _ (by decide)⟩
  let k1 : Fin 4 := ⟨((γ.val / 4) % 4 + (δ.val / 4) % 4) % 4, Nat.mod_lt _ (by decide)⟩
  let k2 : Fin 4 := ⟨(γ.val / 16 + δ.val / 16) % 4, Nat.mod_lt _ (by decide)⟩
  have hFactor : dot (charVec γ) (charVec δ) = rMul (s1 k0) (rMul (s1 k1) (s1 k2)) := by
    have h64 : ∀ (f : Fin 64 → Fin 5),
        finSum f = finSum (fun c : Fin 4 => finSum (fun b : Fin 4 => finSum (fun a : Fin 4 =>
          f ⟨a.val + 4 * b.val + 16 * c.val, by omega⟩))) := by
      intro f
      have h1 := finSum_mul4 (m := 16) f
      rw [h1, finSum_mul4 (m := 4)]
      apply finSum_congr; intro c; apply finSum_congr; intro b; apply finSum_congr; intro a
      exact congrArg f (Fin.ext (by dsimp; omega))
    unfold dot
    rw [h64]
    have hTerm : ∀ (a b c : Fin 4),
        rMul (charVec γ ⟨a.val + 4 * b.val + 16 * c.val, by omega⟩)
             (charVec δ ⟨a.val + 4 * b.val + 16 * c.val, by omega⟩) =
        rMul (rPow ⟨2, by decide⟩ ((k0.val * a.val) % 4))
             (rMul (rPow ⟨2, by decide⟩ ((k1.val * b.val) % 4))
                   (rPow ⟨2, by decide⟩ ((k2.val * c.val) % 4))) := by
      intro a b c
      unfold charVec
      have hMod : ((a.val + 4 * b.val + 16 * c.val) % 4 = a.val) ∧
                  (((a.val + 4 * b.val + 16 * c.val) / 4) % 4 = b.val) ∧
                  ((a.val + 4 * b.val + 16 * c.val) / 16 = c.val) := by omega
      rw [hMod.1, hMod.2.1, hMod.2.2]
      have hPowMul : ∀ x y : Nat, rMul (rPow (⟨2, by decide⟩ : Fin 5) (x % 4)) (rPow (⟨2, by decide⟩ : Fin 5) (y % 4)) =
          rPow ⟨2, by decide⟩ ((x + y) % 4) := by
        intro x y
        have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
        have hy : y % 4 < 4 := Nat.mod_lt _ (by decide)
        have hEq : (x + y) % 4 = (x % 4 + y % 4) % 4 := Nat.add_mod x y 4
        rw [hEq]
        generalize hxEq : x % 4 = x' at hx ⊢
        generalize hyEq : y % 4 = y' at hy ⊢
        have hx' : x' = 0 ∨ x' = 1 ∨ x' = 2 ∨ x' = 3 := by omega
        have hy' : y' = 0 ∨ y' = 1 ∨ y' = 2 ∨ y' = 3 := by omega
        rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> decide
      rw [hPowMul, hPowMul, hPowMul]
      congr 1
      dsimp only [k0, k1, k2]
      have hCong : ∀ p1 q1 p2 q2 p3 q3 : Nat,
          (p1 * a.val + p2 * b.val + p3 * c.val + (q1 * a.val + q2 * b.val + q3 * c.val)) % 4 =
          (((p1 + q1) % 4) * a.val + (((p2 + q2) % 4) * b.val + ((p3 + q3) % 4) * c.val)) % 4 := by
        intro p1 q1 p2 q2 p3 q3
        have h1 : (p1 + q1) % 4 * a.val % 4 = (p1 + q1) * a.val % 4 := Nat.mod_mul_mod _ _ _
        have h2 : (p2 + q2) % 4 * b.val % 4 = (p2 + q2) * b.val % 4 := Nat.mod_mul_mod _ _ _
        have h3 : (p3 + q3) % 4 * c.val % 4 = (p3 + q3) * c.val % 4 := Nat.mod_mul_mod _ _ _
        have hL : p1 * a.val + p2 * b.val + p3 * c.val + (q1 * a.val + q2 * b.val + q3 * c.val) =
                  (p1 + q1) * a.val + ((p2 + q2) * b.val + (p3 + q3) * c.val) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
        rw [hL, Nat.add_mod ((p1 + q1) * a.val), Nat.add_mod ((p2 + q2) * b.val),
            Nat.add_mod (((p1 + q1) % 4) * a.val), Nat.add_mod (((p2 + q2) % 4) * b.val),
            h1, h2, h3]
      exact hCong _ _ _ _ _ _
    have hStep : finSum (fun c : Fin 4 => finSum (fun b : Fin 4 => finSum (fun a : Fin 4 =>
          rMul (charVec γ ⟨a.val + 4 * b.val + 16 * c.val, by omega⟩)
               (charVec δ ⟨a.val + 4 * b.val + 16 * c.val, by omega⟩)))) =
        finSum (fun c : Fin 4 => rMul (rPow ⟨2, by decide⟩ ((k2.val * c.val) % 4))
          (finSum (fun b : Fin 4 => rMul (rPow ⟨2, by decide⟩ ((k1.val * b.val) % 4))
            (finSum (fun a : Fin 4 => rPow ⟨2, by decide⟩ ((k0.val * a.val) % 4)))))) := by
      have hMulRev : ∀ x y z : Fin 5, rMul x (rMul y z) = rMul z (rMul y x) := by
        intro x y z; rw [rMul_comm y z, ← rMul_assoc, rMul_comm x z, rMul_assoc, rMul_comm x y]
      apply finSum_congr; intro c
      rw [← finSum_mul_left]; apply finSum_congr; intro b
      rw [← finSum_mul_left, ← finSum_mul_left]; apply finSum_congr; intro a
      rw [hTerm a b c, hMulRev]
    rw [hStep]
    have hPull : ∀ (f : Fin 4 → Fin 5) (x : Fin 5), finSum (fun i => rMul (f i) x) = rMul (finSum f) x := by
      intro f x; rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro i; exact rMul_comm _ _
    rw [hPull, hPull]
    dsimp only [s1]
    rw [rMul_comm (finSum fun c => _), rMul_comm (finSum fun b => _), rMul_assoc]
  rw [hFactor, hs1 k0, hs1 k1, hs1 k2]
  have hIff : gAdd γ δ = (0 : Fin 64) ↔ k0.val = 0 ∧ k1.val = 0 ∧ k2.val = 0 := by
    unfold gAdd; dsimp only [k0, k1, k2]
    constructor
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro ⟨h0, h1, h2⟩; apply Fin.ext; dsimp; omega
  by_cases h0 : gAdd γ δ = (0 : Fin 64)
  · have ⟨hk0, hk1, hk2⟩ := hIff.mp h0
    simp only [h0, hk0, hk1, hk2, ↓reduceIte]; decide
  · simp only [h0, ↓reduceIte]
    by_cases hk0 : k0.val = 0
    · by_cases hk1 : k1.val = 0
      · have hk2 : k2.val ≠ 0 := fun hk2 => h0 (hIff.mpr ⟨hk0, hk1, hk2⟩)
        simp [hk0, hk1, hk2, rMul_zero]
      · simp [hk0, hk1, rZero_mul, rMul_zero]
    · simp [hk0, rZero_mul]

private theorem q3_CX_sub_D : ∀ {c}, q3_CX.mem c → q3_D.mem c := by
  intro c ⟨coeffs, hcEq⟩ t
  subst hcEq
  unfold dot
  have hEx : finSum (fun g : Fin 64 => rMul (charVec (q3_A t) g) (finSum fun s : Fin 4 => rMul (coeffs s) (charVec (q3_A s) g))) =
      finSum (fun s : Fin 4 => rMul (coeffs s) (dot (charVec (q3_A t)) (charVec (q3_A s)))) := by
    have hSite : ∀ g : Fin 64,
        rMul (charVec (q3_A t) g) (finSum fun s : Fin 4 => rMul (coeffs s) (charVec (q3_A s) g)) =
        finSum (fun s : Fin 4 => rMul (coeffs s) (rMul (charVec (q3_A t) g) (charVec (q3_A s) g))) := by
      intro g; rw [← finSum_mul_left]; apply finSum_congr; intro s
      rw [← rMul_assoc, rMul_comm (charVec _ g) (coeffs s), rMul_assoc]
    rw [finSum_congr hSite, finSum_comm]
    apply finSum_congr; intro s; unfold dot; rw [← finSum_mul_left]
  rw [hEx]
  apply finSum_eq_zero; intro s
  rw [q3_char_orth_full]
  have hNe : ∀ a b : Fin 4, gAdd (q3_A a) (q3_A b) ≠ (0 : Fin 64) := by decide
  simp [hNe t s, rMul_zero]

public theorem q3_unifQuad_preserving : StrictCSSPreserving q3_CX q3_D (unifQuad (R := Fin 5)) := by
  intro r c hr hc
  unfold unifQuad
  have hrc : dot r c = rZero := by
    obtain ⟨coeffs, hcEq⟩ := hc; subst hcEq
    have hEx : dot r (fun g => finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g)) =
        finSum (fun t : Fin 4 => rMul (coeffs t) (dot (charVec (q3_A t)) r)) := by
      unfold dot
      have hSite : ∀ g : Fin 64,
          rMul (r g) (finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g)) =
          finSum (fun t : Fin 4 => rMul (coeffs t) (rMul (charVec (q3_A t) g) (r g))) := by
        intro g; rw [← finSum_mul_left]; apply finSum_congr; intro t
        rw [← rMul_assoc, rMul_comm (r g) (coeffs t), rMul_assoc, rMul_comm (r g)]
      rw [finSum_congr hSite, finSum_comm]
      apply finSum_congr; intro t; rw [← finSum_mul_left]
    rw [hEx]; apply finSum_eq_zero; intro t; rw [hr t, rMul_zero]
  have hcc : dot c c = rZero := by
    have hcD := q3_CX_sub_D hc
    obtain ⟨coeffs, hcEq⟩ := hc; subst hcEq
    have hEx : dot (fun g => finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g))
                   (fun g => finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g)) =
        finSum (fun t : Fin 4 => rMul (coeffs t) (dot (charVec (q3_A t))
          (fun g => finSum fun s : Fin 4 => rMul (coeffs s) (charVec (q3_A s) g)))) := by
      unfold dot
      have hSite : ∀ g : Fin 64,
          rMul (finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g))
               (finSum fun s : Fin 4 => rMul (coeffs s) (charVec (q3_A s) g)) =
          finSum (fun t : Fin 4 => rMul (coeffs t) (rMul (charVec (q3_A t) g)
            (finSum fun s : Fin 4 => rMul (coeffs s) (charVec (q3_A s) g)))) := by
        intro g
        rw [rMul_comm, ← finSum_mul_left]; apply finSum_congr; intro t
        rw [rMul_comm, rMul_assoc]
      rw [finSum_congr hSite, finSum_comm]
      apply finSum_congr; intro t; rw [← finSum_mul_left]
    rw [hEx]; apply finSum_eq_zero; intro t; rw [hcD t, rMul_zero]
  rw [dot_add_both, hrc, hcc, rAdd_zero]
  change rAdd (dot r r) (rAdd rZero (rAdd rZero rZero)) = dot r r
  rw [rAdd_zero, rAdd_zero, rAdd_zero]

/-- **Theorem T4a-Flagship (`q3_star_all_56_modes_escape`) — REFUTATION #2**:
Certifies on the flagship symmetric spectral code `Q₃* = [[64, 56, 3]]₅` that:
1. There are **EXACTLY 56** logical modes `γ ∈ L = (ℤ₄)³ \ (A₃* ∪ (-A₃*))`;
2. For **EVERY SINGLE ONE of the 56 / 56** logical modes `γ`, the strictly **2-local** cubic
   phase `F_γ(x) = Q_unif(x) · ⟨χ_{-γ}, x⟩` is:
   - strictly CSS-preserving on `(C_X, D)`;
   - strictly non-Clifford (`¬ IsDegLe2` on `D`);
   - individually selective (`⟨χ_{-γ}, χ_γ⟩ = 4 ≠ 0` and `⟨χ_{-γ}, χ_δ⟩ = 0` for all `δ ≠ γ`);
3. The strictly **2-local** quartic phase `F^{(4)}(x) = Q_unif(x)²` is strictly CSS-preserving AND
   strictly **Clifford level 4** (`¬ IsDegLe3` on `D`)! -/
public theorem t4a_q3_star_all_56_modes_escape :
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
         (fun a => twoLocalQuartic a.val)) := by
  have hZeroMem : q3_D.mem (charVec (0 : Fin 64)) := by
    intro t; rw [q3_char_orth_full]
    have hNe : ∀ a : Fin 4, gAdd (q3_A a) (0 : Fin 64) ≠ (0 : Fin 64) := by decide
    simp [hNe t]
  refine ⟨by decide, ?_, ?_⟩
  · intro γ hLog
    have hChiOrth : ∀ c, q3_CX.mem c → dot (charVec (gNeg γ)) c = rZero := by
      intro c ⟨coeffs, hcEq⟩; subst hcEq
      have hEx : dot (charVec (gNeg γ)) (fun g => finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g)) =
          finSum (fun t : Fin 4 => rMul (coeffs t) (dot (charVec (gNeg γ)) (charVec (q3_A t)))) := by
        unfold dot
        have hSite : ∀ g : Fin 64,
            rMul (charVec (gNeg γ) g) (finSum fun t : Fin 4 => rMul (coeffs t) (charVec (q3_A t) g)) =
            finSum (fun t : Fin 4 => rMul (coeffs t) (rMul (charVec (gNeg γ) g) (charVec (q3_A t) g))) := by
          intro g; rw [← finSum_mul_left]; apply finSum_congr; intro t
          rw [← rMul_assoc, rMul_comm (charVec _ g) (coeffs t), rMul_assoc]
        rw [finSum_congr hSite, finSum_comm]
        apply finSum_congr; intro t; rw [← finSum_mul_left]
      rw [hEx]; apply finSum_eq_zero; intro t
      rw [q3_char_orth_full]
      have hNe : ∀ x : Fin 64, isLogicalMode x = true → ∀ s : Fin 4, gAdd (gNeg x) (q3_A s) ≠ (0 : Fin 64) := by decide
      simp [hNe γ hLog t, rMul_zero]
    have ⟨hPres, hNotDegImp⟩ := t4a_universal_2local_level3_escape_and_addressability q3_unifQuad_preserving hChiOrth
    have hGamMem : q3_D.mem (charVec γ) := by
      intro t; rw [q3_char_orth_full]
      have hNe : ∀ x : Fin 64, isLogicalMode x = true → ∀ s : Fin 4, gAdd (q3_A s) x ≠ (0 : Fin 64) := by decide
      simp [hNe γ hLog t]
    have hSelf : dot (charVec (gNeg γ)) (charVec γ) = ⟨4, by decide⟩ := by
      rw [q3_char_orth_full]
      have hZ : ∀ x : Fin 64, gAdd (gNeg x) x = (0 : Fin 64) := by decide
      simp [hZ γ]
    have hOther : ∀ δ : Fin 64, δ ≠ γ → dot (charVec (gNeg γ)) (charVec δ) = rZero := by
      intro δ hne; rw [q3_char_orth_full]
      have hNZ : ∀ x y : Fin 64, y ≠ x → gAdd (gNeg x) y ≠ (0 : Fin 64) := by decide
      simp [hNZ γ δ hne]
    refine ⟨hPres, ?_, hSelf, hOther⟩
    apply hNotDegImp (charVec (0 : Fin 64)) (charVec (0 : Fin 64)) (charVec γ) hZeroMem hZeroMem hGamMem
    rw [q3_char_orth_full (0 : Fin 64) (0 : Fin 64), hSelf]
    by_cases hγ0 : γ = (0 : Fin 64)
    · subst hγ0
      rw [q3_char_orth_full (0 : Fin 64) (0 : Fin 64)]
      have hg0 : gAdd (0 : Fin 64) (0 : Fin 64) = (0 : Fin 64) := by decide
      have hNeg0 : gNeg (0 : Fin 64) = (0 : Fin 64) := by decide
      rw [hNeg0, q3_char_orth_full (0 : Fin 64) (0 : Fin 64)]
      simp only [hg0, ↓reduceIte]; decide
    · have hg0 : gAdd (0 : Fin 64) (0 : Fin 64) = (0 : Fin 64) := by decide
      have h0γ : dot (charVec (0 : Fin 64)) (charVec γ) = rZero := by
        rw [q3_char_orth_full]
        have hNe : ∀ x : Fin 64, x ≠ (0 : Fin 64) → gAdd (0 : Fin 64) x ≠ (0 : Fin 64) := by decide
        simp [hNe γ hγ0]
      have hχ0 : dot (charVec (gNeg γ)) (charVec (0 : Fin 64)) = rZero := hOther (0 : Fin 64) (Ne.symm hγ0)
      rw [h0γ, hχ0]
      simp only [hg0, ↓reduceIte, rZero_mul, rAdd_zero]; decide
  · have ⟨hPres4, hNotDeg3Imp⟩ := t4b_universal_2local_level4_escape q3_unifQuad_preserving
    refine ⟨hPres4, hNotDeg3Imp (charVec (0 : Fin 64)) hZeroMem ?_⟩
    unfold twoLocalQuartic
    rw [q3_char_orth_full (0 : Fin 64) (0 : Fin 64)]
    have hg0 : gAdd (0 : Fin 64) (0 : Fin 64) = (0 : Fin 64) := by decide
    simp only [hg0, ↓reduceIte]; decide

/-! ### Part 3: 3-Copy Transversal CCZ No-Go & 1-Local Partial Addressability No-Go -/

/-- **Theorem T4c (`1local_addressability_and_3copy_ccz_nogo`)**:
1. **Universal 3-Copy Identical Transversal CCZ No-Go**: Over ANY field `F`, ANY length `n`,
   and ANY CSS code `C_X ⊆ D` with full `C_X`-support and classical Schur saturation `D * D = F^n`,
   every identical 3-copy transversal CCZ phase `F(x, y, z) = ∑_i α_i x_i y_i z_i` preserving
   `C_X` in the first register (`∀ c ∈ C_X, ∀ y z ∈ D, ∑_i α_i c_i y_i z_i = 0`) has `α = 0`.
2. **1-Local Partial Addressability No-Go for `Q₃* = [[64, 56, 3]]₅`**:
   EVERY strictly CSS-preserving 1-local quadratic phase `Q_α(x) = ∑_g α_g x_g²` on `Q₃*`
   MUST be uniform (`∀ g : Fin 64, α g = α 0`) — zero 1-local partial addressability! -/
public theorem t4c_1local_addressability_and_3copy_ccz_nogo :
    (∀ {F : Type} [CField F] {n : Nat} {CX D : Subspace F n},
      (∀ j : Fin n, ∃ c, CX.mem c ∧ c j ≠ rZero) →
      (∀ w : Fin n → F, InSchurProd D.mem D.mem w) →
      ∀ α : Fin n → F,
        (∀ c y z, CX.mem c → D.mem y → D.mem z → finSum (fun i => rMul (α i) (rMul (c i) (rMul (y i) (z i)))) = rZero) →
        ∀ j : Fin n, α j = rZero) ∧
    (∀ α : Fin 64 → Fin 5,
      StrictCSSPreserving q3_CX q3_D (localPowerPhase α 2) →
      ∀ g : Fin 64, α g = α (0 : Fin 64)) := by
  refine ⟨?_, ?_⟩
  · -- (1) 3-copy CCZ no-go
    intro F _ n CX D hSuppCX hSat α hCCZ j
    obtain ⟨c, hcMem, hcj⟩ := hSuppCX j
    let target : Fin n → F := fun i => rMul (α i) (c i)
    have hAll : ∀ w, InSchurProd D.mem D.mem w → dot target w = rZero := by
      intro w hw
      induction hw with
      | zero => exact finSum_eq_zero _ (fun _ => rMul_zero _)
      | base h =>
        obtain ⟨y, z, hy, hz, rfl⟩ := h
        have h0 := hCCZ c y z hcMem hy hz
        rw [← h0]; unfold dot target schur; apply finSum_congr; intro i; exact rMul_assoc _ _ _
      | add _ _ ih1 ih2 => rw [dot_add_right, ih1, ih2, rAdd_zero]
      | scale s _ ih => rw [dot_symm, dot_scale_left, dot_symm, ih, rMul_zero]
    have hEj := hAll (basisVec j) (hSat (basisVec j))
    have hDotEj : dot target (basisVec j) = target j := by
      unfold dot basisVec; rw [finSum_single j]; · simp [rMul_one]
      · intro i hi; simp [hi, rMul_zero]
    rw [hDotEj] at hEj; dsimp only [target] at hEj
    have hCancel := congrArg (fun z => rMul z (fInv (c j))) hEj
    rw [rMul_assoc, fMul_inv_cancel hcj, rMul_one, rZero_mul] at hCancel
    exact hCancel
  · -- (2) 1-local partial addressability no-go on Q₃* = [[64, 56, 3]]₅ via exact Fourier inversion!
    intro α hPres
    -- Step A: For every c ∈ C_X and r ∈ D, polarization of localPowerPhase α 2 gives `2 ∑ α_g c_g r_g = 0`,
    -- hence `∑ α_g c_g r_g = 0`!
    have hPolar : ∀ c r, q3_CX.mem c → q3_D.mem r →
        finSum (fun g : Fin 64 => rMul (α g) (rMul (c g) (r g))) = rZero := by
      intro c r hc hr
      have h1 := hPres r c hr hc
      have h0 := hPres vZero c q3_D.zero_mem hc
      have hF0 : localPowerPhase α 2 vZero = rZero := by
        unfold localPowerPhase vZero; apply finSum_eq_zero; intro g
        change rMul (α g) (rMul rZero (rMul rZero rOne)) = rZero; rw [rZero_mul, rMul_zero]
      have hFc : localPowerPhase α 2 c = rZero := by
        have hv : vAdd vZero c = c := by funext g; exact rZero_add _
        rw [hv, hF0] at h0; exact h0
      have hExp : localPowerPhase α 2 (vAdd r c) =
          rAdd (rAdd (localPowerPhase α 2 r) (localPowerPhase α 2 c))
               (rMul ⟨2, by decide⟩ (finSum (fun g : Fin 64 => rMul (α g) (rMul (c g) (r g))))) := by
        unfold localPowerPhase vAdd
        rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
        apply finSum_congr; intro g
        have hSq : ∀ a x y : Fin 5,
            rMul a (rPow (rAdd x y) 2) =
            rAdd (rAdd (rMul a (rPow x 2)) (rMul a (rPow y 2))) (rMul ⟨2, by decide⟩ (rMul a (rMul y x))) := by decide
        exact hSq (α g) (r g) (c g)
      rw [hExp, hFc, rAdd_zero] at h1
      have hSub := congrArg (fun z => rSub z (localPowerPhase α 2 r)) h1
      rw [rAdd_comm (localPowerPhase α 2 r), rSub_add_cancel, rSub_self] at hSub
      have h2ne : (⟨2, by decide⟩ : Fin 5) ≠ rZero := by decide
      have hInv := congrArg (fun z => rMul (fInv ⟨2, by decide⟩) z) hSub
      rw [← rMul_assoc, fInv_mul_cancel h2ne, rOne_mul, rMul_zero] at hInv
      exact hInv
    have hStabTriv : ∀ b : Fin 64, b ≠ (0 : Fin 64) →
        ∃ t : Fin 4, ∀ s : Fin 4, gAdd (q3_A s) (gAdd b (gNeg (q3_A t))) ≠ (0 : Fin 64) := by decide
    have hHatZero : ∀ b : Fin 64, b ≠ (0 : Fin 64) → dot α (charVec b) = rZero := by
      intro b hb
      obtain ⟨t, ht⟩ := hStabTriv b hb
      let c := charVec (q3_A t)
      let r := charVec (gAdd b (gNeg (q3_A t)))
      have hcMem : q3_CX.mem c := by
        refine ⟨basisVec t, ?_⟩; funext g
        rw [finSum_single t]; · simp [c, basisVec, rOne_mul]
        · intro s hs; simp [basisVec, hs, rZero_mul]
      have hrMem : q3_D.mem r := by
        intro s; rw [q3_char_orth_full]; simp [ht s]
      have hP := hPolar c r hcMem hrMem
      have hProd : ∀ g : Fin 64, rMul (c g) (r g) = charVec b g := by
        intro g; dsimp only [c, r]
        have hCharMul : ∀ x y z : Fin 64, rMul (charVec x z) (charVec y z) = charVec (gAdd x y) z := by
          intro x y z; unfold charVec gAdd
          have hPow : ∀ u v : Nat, rMul (rPow (⟨2, by decide⟩ : Fin 5) (u % 4)) (rPow (⟨2, by decide⟩ : Fin 5) (v % 4)) =
              rPow ⟨2, by decide⟩ ((u + v) % 4) := by
            intro u v
            have hu : u % 4 < 4 := Nat.mod_lt _ (by decide)
            have hv : v % 4 < 4 := Nat.mod_lt _ (by decide)
            rw [Nat.add_mod u v 4]
            generalize huEq : u % 4 = u' at hu ⊢
            generalize hvEq : v % 4 = v' at hv ⊢
            have hu' : u' = 0 ∨ u' = 1 ∨ u' = 2 ∨ u' = 3 := by omega
            have hv' : v' = 0 ∨ v' = 1 ∨ v' = 2 ∨ v' = 3 := by omega
            rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;> decide
          rw [hPow]; apply congrArg (rPow (⟨2, by decide⟩ : Fin 5))
          have hMod : ((x.val % 4 + y.val % 4) % 4 + 4 * (((x.val / 4) % 4 + (y.val / 4) % 4) % 4) +
                       16 * ((x.val / 16 + y.val / 16) % 4)) % 4 = (x.val % 4 + y.val % 4) % 4 ∧
                      (((x.val % 4 + y.val % 4) % 4 + 4 * (((x.val / 4) % 4 + (y.val / 4) % 4) % 4) +
                       16 * ((x.val / 16 + y.val / 16) % 4)) / 4) % 4 = ((x.val / 4) % 4 + (y.val / 4) % 4) % 4 ∧
                      ((x.val % 4 + y.val % 4) % 4 + 4 * (((x.val / 4) % 4 + (y.val / 4) % 4) % 4) +
                       16 * ((x.val / 16 + y.val / 16) % 4)) / 16 = (x.val / 16 + y.val / 16) % 4 := by omega
          rw [hMod.1, hMod.2.1, hMod.2.2]
          have hCong : ∀ p1 q1 p2 q2 p3 q3 a1 a2 a3 : Nat,
              (p1 * a1 + p2 * a2 + p3 * a3 + (q1 * a1 + q2 * a2 + q3 * a3)) % 4 =
              (((p1 + q1) % 4) * a1 + ((p2 + q2) % 4) * a2 + ((p3 + q3) % 4) * a3) % 4 := by
            intro p1 q1 p2 q2 p3 q3 a1 a2 a3
            have h1 : (p1 + q1) % 4 * a1 % 4 = (p1 + q1) * a1 % 4 := Nat.mod_mul_mod _ _ _
            have h2 : (p2 + q2) % 4 * a2 % 4 = (p2 + q2) * a2 % 4 := Nat.mod_mul_mod _ _ _
            have h3 : (p3 + q3) % 4 * a3 % 4 = (p3 + q3) * a3 % 4 := Nat.mod_mul_mod _ _ _
            have hL : p1 * a1 + p2 * a2 + p3 * a3 + (q1 * a1 + q2 * a2 + q3 * a3) =
                      (p1 + q1) * a1 + (p2 + q2) * a2 + (p3 + q3) * a3 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
            rw [hL, Nat.add_mod ((p1 + q1) * a1 + (p2 + q2) * a2), Nat.add_mod ((p1 + q1) * a1),
                Nat.add_mod (((p1 + q1) % 4) * a1 + ((p2 + q2) % 4) * a2), Nat.add_mod (((p1 + q1) % 4) * a1),
                h1, h2, h3]
          exact hCong _ _ _ _ _ _ _ _ _
        rw [hCharMul]
        have hCancel : ∀ u v : Fin 64, gAdd u (gAdd v (gNeg u)) = v := by decide
        rw [hCancel]
      rw [← hP]; unfold dot; apply finSum_congr; intro g; rw [hProd g]
    have hInvVal : ∀ g : Fin 64, rMul ⟨4, by decide⟩ (α g) = dot α (charVec (0 : Fin 64)) := by
      intro g
      have hSum1 : finSum (fun b : Fin 64 => rMul (charVec (gNeg b) g) (dot α (charVec b))) =
          dot α (charVec (0 : Fin 64)) := by
        rw [finSum_single (0 : Fin 64)]
        · have h0 : charVec (gNeg (0 : Fin 64)) g = rOne := by
            have hNeg0 : gNeg (0 : Fin 64) = (0 : Fin 64) := by decide
            rw [hNeg0]; unfold charVec; simp [rPow]
          rw [h0, rOne_mul]
        · intro b hb; rw [hHatZero b hb, rMul_zero]
      have hSum2 : finSum (fun b : Fin 64 => rMul (charVec (gNeg b) g) (dot α (charVec b))) =
          rMul ⟨4, by decide⟩ (α g) := by
        have hExch : finSum (fun b : Fin 64 => rMul (charVec (gNeg b) g) (finSum fun h : Fin 64 => rMul (α h) (charVec b h))) =
            finSum (fun h : Fin 64 => rMul (α h) (finSum fun b : Fin 64 => rMul (charVec (gNeg g) b) (charVec h b))) := by
          have hInner : ∀ b : Fin 64,
              rMul (charVec (gNeg b) g) (finSum fun h : Fin 64 => rMul (α h) (charVec b h)) =
              finSum (fun h : Fin 64 => rMul (α h) (rMul (charVec (gNeg g) b) (charVec h b))) := by
            intro b; rw [← finSum_mul_left]; apply finSum_congr; intro h
            have hSym1 : charVec (gNeg b) g = charVec (gNeg g) b := by
              unfold charVec gNeg; apply congrArg (rPow (⟨2, by decide⟩ : Fin 5))
              have hMod : ∀ u : Fin 64,
                  ((4 - u.val % 4) % 4 + 4 * ((4 - (u.val / 4) % 4) % 4) + 16 * ((4 - u.val / 16) % 4)) % 4 = (4 - u.val % 4) % 4 ∧
                  (((4 - u.val % 4) % 4 + 4 * ((4 - (u.val / 4) % 4) % 4) + 16 * ((4 - u.val / 16) % 4)) / 4) % 4 = (4 - (u.val / 4) % 4) % 4 ∧
                  ((4 - u.val % 4) % 4 + 4 * ((4 - (u.val / 4) % 4) % 4) + 16 * ((4 - u.val / 16) % 4)) / 16 = (4 - u.val / 16) % 4 := by
                intro u; omega
              rw [(hMod b).1, (hMod b).2.1, (hMod b).2.2, (hMod g).1, (hMod g).2.1, (hMod g).2.2]
              have hPair : ∀ x y : Nat, x < 4 → y < 4 → ((4 - x) % 4 * y) % 4 = ((4 - y) % 4 * x) % 4 := by
                intro x y hx hy
                have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
                have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
                rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> decide
              rw [Nat.add_mod (_ + _), Nat.add_mod (_ * (g.val % 4)),
                  Nat.add_mod (_ + _), Nat.add_mod (_ * (b.val % 4)),
                  hPair (b.val % 4) (g.val % 4) (by omega) (by omega),
                  hPair ((b.val / 4) % 4) ((g.val / 4) % 4) (by omega) (by omega),
                  hPair (b.val / 16) (g.val / 16) (by omega) (by omega)]
            have hSym2 : charVec b h = charVec h b := by
              unfold charVec; apply congrArg (rPow (⟨2, by decide⟩ : Fin 5))
              rw [Nat.mul_comm (b.val % 4), Nat.mul_comm ((b.val / 4) % 4), Nat.mul_comm (b.val / 16)]
            rw [hSym1, hSym2, ← rMul_assoc, rMul_comm (charVec (gNeg g) b) (α h), rMul_assoc]
          rw [finSum_congr hInner, finSum_comm]
          apply finSum_congr; intro h; rw [← finSum_mul_left]
        unfold dot
        rw [hExch]
        rw [finSum_single g]
        · have hDiag : dot (charVec (gNeg g)) (charVec g) = ⟨4, by decide⟩ := by
            rw [q3_char_orth_full]
            have hZ : ∀ x : Fin 64, gAdd (gNeg x) x = (0 : Fin 64) := by decide
            simp [hZ g]
          change rMul (α g) (dot (charVec (gNeg g)) (charVec g)) = _
          rw [hDiag, rMul_comm]
        · intro h hh
          have hOff : dot (charVec (gNeg g)) (charVec h) = rZero := by
            rw [q3_char_orth_full]
            have hNZ : ∀ x y : Fin 64, y ≠ x → gAdd (gNeg x) y ≠ (0 : Fin 64) := by decide
            simp [hNZ g h hh]
          change rMul (α h) (dot (charVec (gNeg g)) (charVec h)) = rZero
          rw [hOff, rMul_zero]
      exact hSum2.symm.trans hSum1
    intro g
    have hEq := (hInvVal g).trans (hInvVal (0 : Fin 64)).symm
    have h4ne : (⟨4, by decide⟩ : Fin 5) ≠ rZero := by decide
    have hCancel := congrArg (fun z => rMul (fInv ⟨4, by decide⟩) z) hEq
    rw [← rMul_assoc, ← rMul_assoc, fInv_mul_cancel h4ne, rOne_mul, rOne_mul] at hCancel
    exact hCancel

/-! ### Part 4: Sharp 2-Local HGP Contrast — `HGP(H_rep3, H_rep3) = [[13, 1, 3]]₅` Rigidity -/

/-- Exact 7-vector basis of `D = C_Z^⊥` for `HGP(H_rep3, H_rep3) = [[13, 1, 3]]₅`:
rows `0..5` are the 6 X-stabilizer generators spanning `C_X`, and row `6` is the logical codeword `l`. -/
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

/-- General homogeneous 2-local cubic polynomial on `n` qudits:
`F_{a,b}(x) = ∑_i a_i x_i³ + ∑_{i ≠ j} b_{i,j} x_i² x_j`. -/
@[expose] public def twoLocalCubic {n : Nat} (a : Fin n → Fin 5) (b : Fin n → Fin n → Fin 5)
    (x : Fin n → Fin 5) : Fin 5 :=
  rAdd (finSum (fun i : Fin n => rMul (a i) (rPow (x i) 3)))
       (finSum (fun i : Fin n => finSum (fun j : Fin n =>
         if i = j then rZero else rMul (b i j) (rMul (rPow (x i) 2) (x j)))))

/-- Exact 29-term dual tensor certificate for `HGP(H_rep3, H_rep3) = [[13, 1, 3]]₅`
expressing `τ(l, l, l) = ∑_{t < 29} coeff_t · τ(b_{p_t}, b_{q_t}, b_{r_t})` with `p_t < 6` (`b_{p_t} ∈ C_X`)! -/
private def hgp13_cert : Fin 29 → Fin 5 × Fin 6 × Fin 7 × Fin 7 := fun k =>
  let coeffs : Array (Fin 5) := #[3, 4, 4, 3, 4, 3, 3, 3, 3, 4, 4, 4, 2, 4, 4, 3, 4, 4, 4, 2, 4, 4, 4, 4, 4, 2, 1, 1, 1]
  let ps : Array (Fin 6) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 4, 5]
  let qs : Array (Fin 7) := #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 6, 1, 2, 2, 3, 4, 5, 6, 2, 2, 3, 4, 5, 6, 6, 6, 6]
  let rs : Array (Fin 7) := #[2, 5, 6, 2, 5, 6, 2, 3, 5, 5, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 3, 6, 5, 6, 6, 6, 6, 6, 6]
  (coeffs[k.val]!, ps[k.val]!, qs[k.val]!, rs[k.val]!)

private theorem diff3_twoLocalCubic_formula {n : Nat} (a : Fin n → Fin 5) (b : Fin n → Fin n → Fin 5)
    (u v w : Fin n → Fin 5) :
    diff3 vZero vAdd (twoLocalCubic a b) u v w =
      rAdd (finSum (fun i : Fin n => rMul (a i) (rMul ⟨1, by decide⟩ (rMul (u i) (rMul (v i) (w i))))))
           (finSum (fun i : Fin n => finSum (fun j : Fin n =>
             if i = j then rZero
             else rMul (b i j) (rMul ⟨2, by decide⟩
               (rAdd (rAdd (rMul (u i) (rMul (v i) (w j))) (rMul (u i) (rMul (w i) (v j))))
                     (rMul (v i) (rMul (w i) (u j)))))))) := by
  have hDiff3Add : ∀ (F G : (Fin n → Fin 5) → Fin 5),
      diff3 vZero vAdd (fun x => rAdd (F x) (G x)) u v w =
      rAdd (diff3 vZero vAdd F u v w) (diff3 vZero vAdd G u v w) := by
    intro F G; unfold diff3
    have h8 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Fin 5,
        rSub (rAdd (rAdd (rAdd a1 b1) (rAdd a2 b2)) (rAdd (rAdd a3 b3) (rAdd a4 b4)))
             (rAdd (rAdd (rAdd a5 b5) (rAdd a6 b6)) (rAdd (rAdd a7 b7) (rAdd a8 b8))) =
        rAdd (rSub (rAdd (rAdd a1 a2) (rAdd a3 a4)) (rAdd (rAdd a5 a6) (rAdd a7 a8)))
             (rSub (rAdd (rAdd b1 b2) (rAdd b3 b4)) (rAdd (rAdd b5 b6) (rAdd b7 b8))) := by
      intro a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
      rw [rAdd_swap4 a1 b1 a2 b2, rAdd_swap4 a3 b3 a4 b4, rAdd_swap4 (rAdd a1 a2) _ (rAdd a3 a4) _,
          rAdd_swap4 a5 b5 a6 b6, rAdd_swap4 a7 b7 a8 b8, rAdd_swap4 (rAdd a5 a6) _ (rAdd a7 a8) _]
      exact rSub_add_distrib _ _ _ _
    exact h8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hDiff3FinSum : ∀ {m : Nat} (F : Fin m → (Fin n → Fin 5) → Fin 5),
      diff3 vZero vAdd (fun x => finSum (fun i => F i x)) u v w =
      finSum (fun i => diff3 vZero vAdd (F i) u v w) := by
    intro m F; induction m with
    | zero => unfold diff3; simp only [finSum, rAdd_zero, rSub_self]
    | succ t ih =>
      have hEq : (fun x => finSum (fun i : Fin (t + 1) => F i x)) =
          fun x => rAdd (F 0 x) (finSum (fun i : Fin t => F i.succ x)) := rfl
      rw [hEq, hDiff3Add, ih]; rfl
  unfold twoLocalCubic
  rw [hDiff3Add, hDiff3FinSum, hDiff3FinSum]
  congr 1
  · apply finSum_congr; intro i
    unfold diff3 vAdd vZero
    have hCube : ∀ (c x y z : Fin 5),
        rSub (rAdd (rAdd (rMul c (rPow (rAdd (rAdd x y) z) 3)) (rMul c (rPow x 3)))
                   (rAdd (rMul c (rPow y 3)) (rMul c (rPow z 3))))
             (rAdd (rAdd (rMul c (rPow (rAdd x y) 3)) (rMul c (rPow (rAdd x z) 3)))
                   (rAdd (rMul c (rPow (rAdd y z) 3)) (rMul c (rPow rZero 3)))) =
        rMul c (rMul ⟨1, by decide⟩ (rMul x (rMul y z))) := by decide
    exact hCube (a i) (u i) (v i) (w i)
  · apply finSum_congr; intro i
    rw [hDiff3FinSum]
    apply finSum_congr; intro j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; unfold diff3; simp only [rAdd_zero, rSub_self]
    · simp only [hij, ↓reduceIte]; unfold diff3 vAdd vZero
      have hSqLin : ∀ (c x1 y1 z1 x2 y2 z2 : Fin 5),
          rSub (rAdd (rAdd (rMul c (rMul (rPow (rAdd (rAdd x1 y1) z1) 2) (rAdd (rAdd x2 y2) z2)))
                           (rMul c (rMul (rPow x1 2) x2)))
                     (rAdd (rMul c (rMul (rPow y1 2) y2))
                           (rMul c (rMul (rPow z1 2) z2))))
               (rAdd (rAdd (rMul c (rMul (rPow (rAdd x1 y1) 2) (rAdd x2 y2)))
                           (rMul c (rMul (rPow (rAdd x1 z1) 2) (rAdd x2 z2))))
                     (rAdd (rMul c (rMul (rPow (rAdd y1 z1) 2) (rAdd y2 z2)))
                           (rMul c (rMul (rPow rZero 2) rZero)))) =
          rMul c (rMul ⟨2, by decide⟩ (rAdd (rAdd (rMul x1 (rMul y1 z2)) (rMul x1 (rMul z1 y2))) (rMul y1 (rMul z1 x2)))) := by
        intro c x1 y1 z1 x2 y2 z2
        have hLin : ∀ (k : Fin 5) (a1 a2 a3 a4 a5 a6 a7 a8 : Fin 5),
            rSub (rAdd (rAdd (rMul k a1) (rMul k a2)) (rAdd (rMul k a3) (rMul k a4)))
                 (rAdd (rAdd (rMul k a5) (rMul k a6)) (rAdd (rMul k a7) (rMul k a8))) =
            rMul k (rSub (rAdd (rAdd a1 a2) (rAdd a3 a4)) (rAdd (rAdd a5 a6) (rAdd a7 a8))) := by
          intro k a1 a2 a3 a4 a5 a6 a7 a8
          rw [← rLeft_distrib k a1 a2, ← rLeft_distrib k a3 a4, ← rLeft_distrib k,
              ← rLeft_distrib k a5 a6, ← rLeft_distrib k a7 a8, ← rLeft_distrib k, ← rMul_rSub]
        rw [hLin]; congr 1
        have hSplit : ∀ (p q r : Fin 5),
            rSub (rAdd (rAdd (rMul (rPow (rAdd (rAdd p q) r) 2) (rAdd (rAdd x2 y2) z2)) (rMul (rPow p 2) x2))
                       (rAdd (rMul (rPow q 2) y2) (rMul (rPow r 2) z2)))
                 (rAdd (rAdd (rMul (rPow (rAdd p q) 2) (rAdd x2 y2)) (rMul (rPow (rAdd p r) 2) (rAdd x2 z2)))
                       (rAdd (rMul (rPow (rAdd q r) 2) (rAdd y2 z2)) (rMul (rPow rZero 2) rZero))) =
            rAdd (rAdd (rMul x2 (rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow p 2)) (rAdd (rPow (rAdd p q) 2) (rPow (rAdd p r) 2))))
                       (rMul y2 (rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow q 2)) (rAdd (rPow (rAdd p q) 2) (rPow (rAdd q r) 2)))))
                 (rMul z2 (rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow r 2)) (rAdd (rPow (rAdd p r) 2) (rPow (rAdd q r) 2)))) := by
          intro p q r
          generalize rPow (rAdd (rAdd p q) r) 2 = A
          generalize rPow (rAdd p q) 2 = B; generalize rPow (rAdd p r) 2 = C; generalize rPow (rAdd q r) 2 = D
          generalize rPow p 2 = P; generalize rPow q 2 = Q; generalize rPow r 2 = R0
          have h00 : rMul (rPow (rZero : Fin 5) 2) rZero = rZero := by decide
          rw [h00, rAdd_zero]
          have hL : rAdd (rAdd (rMul A (rAdd (rAdd x2 y2) z2)) (rMul P x2)) (rAdd (rMul Q y2) (rMul R0 z2)) =
              rAdd (rAdd (rMul x2 (rAdd A P)) (rMul y2 (rAdd A Q))) (rMul z2 (rAdd A R0)) := by
            rw [rLeft_distrib A, rLeft_distrib A, rLeft_distrib x2, rLeft_distrib y2, rLeft_distrib z2,
                rMul_comm x2 A, rMul_comm x2 P, rMul_comm y2 A, rMul_comm y2 Q, rMul_comm z2 A, rMul_comm z2 R0]
            generalize rMul A x2 = ax; generalize rMul A y2 = ay; generalize rMul A z2 = az
            generalize rMul P x2 = px; generalize rMul Q y2 = qy; generalize rMul R0 z2 = rz
            rw [rAdd_assoc (rAdd ax ay) az px, rAdd_comm az px, ← rAdd_assoc (rAdd ax ay) px az,
                rAdd_swap4 (rAdd (rAdd ax ay) px) az qy rz, rAdd_comm (rAdd ax ay) px,
                ← rAdd_assoc px ax ay, rAdd_comm px ax, rAdd_assoc (rAdd ax px) ay qy]
          have hR : rAdd (rAdd (rMul B (rAdd x2 y2)) (rMul C (rAdd x2 z2))) (rMul D (rAdd y2 z2)) =
              rAdd (rAdd (rMul x2 (rAdd B C)) (rMul y2 (rAdd B D))) (rMul z2 (rAdd C D)) := by
            rw [rLeft_distrib B, rLeft_distrib C, rLeft_distrib D,
                rLeft_distrib x2, rLeft_distrib y2, rLeft_distrib z2,
                rMul_comm x2 B, rMul_comm x2 C, rMul_comm y2 B, rMul_comm y2 D, rMul_comm z2 C, rMul_comm z2 D]
            generalize rMul B x2 = bx; generalize rMul B y2 = by0; generalize rMul C x2 = cx
            generalize rMul C z2 = cz; generalize rMul D y2 = dy; generalize rMul D z2 = dz
            rw [rAdd_swap4 bx by0 cx cz, rAdd_assoc (rAdd bx cx) (rAdd by0 cz) (rAdd dy dz),
                rAdd_swap4 by0 cz dy dz, ← rAdd_assoc]
          rw [hL, hR, rSub_add_distrib, rSub_add_distrib, ← rMul_rSub, ← rMul_rSub, ← rMul_rSub]
        rw [hSplit x1 y1 z1]
        have hId1 : ∀ p q r : Fin 5,
            rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow p 2)) (rAdd (rPow (rAdd p q) 2) (rPow (rAdd p r) 2)) =
            rMul ⟨2, by decide⟩ (rMul q r) := by decide
        have hId2 : ∀ p q r : Fin 5,
            rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow q 2)) (rAdd (rPow (rAdd p q) 2) (rPow (rAdd q r) 2)) =
            rMul ⟨2, by decide⟩ (rMul p r) := by decide
        have hId3 : ∀ p q r : Fin 5,
            rSub (rAdd (rPow (rAdd (rAdd p q) r) 2) (rPow r 2)) (rAdd (rPow (rAdd p r) 2) (rPow (rAdd q r) 2)) =
            rMul ⟨2, by decide⟩ (rMul p q) := by decide
        rw [hId1, hId2, hId3]
        rw [rLeft_distrib (⟨2, by decide⟩ : Fin 5), rLeft_distrib (⟨2, by decide⟩ : Fin 5)]
        have hTerm : ∀ a b d : Fin 5,
            rMul a (rMul (⟨2, by decide⟩ : Fin 5) (rMul b d)) =
            rMul (⟨2, by decide⟩ : Fin 5) (rMul b (rMul d a)) := by decide
        rw [hTerm x2 y1 z1, hTerm y2 x1 z1, hTerm z2 x1 y1]
        rw [rAdd_comm (rMul (⟨2, by decide⟩ : Fin 5) (rMul y1 (rMul z1 x2))),
            rAdd_comm _ (rMul (⟨2, by decide⟩ : Fin 5) (rMul x1 (rMul y1 z2))),
            ← rAdd_assoc]
      exact hSqLin (b i j) (u i) (v i) (w i) (u j) (v j) (w j)

private theorem hgp13_diag_cert : ∀ i : Fin 13,
    rMul ⟨1, by decide⟩ (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 i))) =
    finSum (fun k : Fin 29 =>
      let (cf, p, q, r) := hgp13_cert k
      rMul cf (rMul ⟨1, by decide⟩
        (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r i))))) := by decide

private theorem hgp13_off_cert : ∀ i j : Fin 13, i ≠ j →
    rMul ⟨2, by decide⟩ (rAdd (rAdd (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))
                                    (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))
                              (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))) =
    finSum (fun k : Fin 29 =>
      let (cf, p, q, r) := hgp13_cert k
      rMul cf (rMul ⟨2, by decide⟩
        (rAdd (rAdd (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r j)))
                    (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis r i) (hgp13_basis q j))))
              (rMul (hgp13_basis q i) (rMul (hgp13_basis r i) (hgp13_basis ⟨p.val, by omega⟩ j)))))) := by
  intro i j hij
  have hCheck : checkPow2 (fun ii =>
      checkPow2 (fun jj =>
        if hi : ii < 13 then if hj : jj < 13 then
          if ii == jj then true
          else decide (
            rMul (⟨2, by decide⟩ : Fin 5) (rAdd (rAdd (rMul (hgp13_basis 6 ⟨ii, hi⟩) (rMul (hgp13_basis 6 ⟨ii, hi⟩) (hgp13_basis 6 ⟨jj, hj⟩)))
                                                      (rMul (hgp13_basis 6 ⟨ii, hi⟩) (rMul (hgp13_basis 6 ⟨ii, hi⟩) (hgp13_basis 6 ⟨jj, hj⟩))))
                                                (rMul (hgp13_basis 6 ⟨ii, hi⟩) (rMul (hgp13_basis 6 ⟨ii, hi⟩) (hgp13_basis 6 ⟨jj, hj⟩)))) =
            finSum (fun k : Fin 29 =>
              let (cf, p, q, r) := hgp13_cert k
              rMul cf (rMul ⟨2, by decide⟩
                (rAdd (rAdd (rMul (hgp13_basis ⟨p.val, by omega⟩ ⟨ii, hi⟩) (rMul (hgp13_basis q ⟨ii, hi⟩) (hgp13_basis r ⟨jj, hj⟩)))
                            (rMul (hgp13_basis ⟨p.val, by omega⟩ ⟨ii, hi⟩) (rMul (hgp13_basis r ⟨ii, hi⟩) (hgp13_basis q ⟨jj, hj⟩))))
                      (rMul (hgp13_basis q ⟨ii, hi⟩) (rMul (hgp13_basis r ⟨ii, hi⟩) (hgp13_basis ⟨p.val, by omega⟩ ⟨jj, hj⟩)))))))
        else true else true) 4 0) 4 0 = true := by decide
  have hi1 := checkPow2_sound 4 0 hCheck i.val (Nat.zero_le _) (by have := i.isLt; omega)
  have hj1 := checkPow2_sound 4 0 hi1 j.val (Nat.zero_le _) (by have := j.isLt; omega)
  have hne : (i.val == j.val) = false := by
    cases h : (i.val == j.val)
    · rfl
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) hij
  simp only [i.isLt, j.isLt, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte] at hj1
  exact of_decide_eq_true hj1

/-- **Theorem T4d (`hgp13_2local_cubic_rigidity`)**:
Sharp 2-local contrast for Open Problem 3(a): on `HGP(H_rep3, H_rep3) = [[13, 1, 3]]₅`,
EVERY strictly CSS-preserving homogeneous 2-local cubic polynomial `F_{a,b}(x) = ∑ a_i x_i³ + ∑_{i≠j} b_{i,j} x_i² x_j`
vanishes identically on ALL of `D = C_Z^⊥` (logical 2-local cubic quotient dimension = 0!),
certified via the exact 29-term dual tensor certificate `hgp13_cert`. -/
public theorem t4d_hgp13_2local_cubic_rigidity
    (a : Fin 13 → Fin 5) (b : Fin 13 → Fin 13 → Fin 5)
    (hPres : StrictCSSPreserving hgp13_CX hgp13_D (twoLocalCubic a b)) :
    ∀ r : Fin 13 → Fin 5, hgp13_D.mem r → twoLocalCubic a b r = rZero := by
  have hRowD : ∀ t : Fin 7, hgp13_D.mem (hgp13_basis t) := by
    intro t; refine ⟨basisVec t, ?_⟩; funext j
    rw [finSum_single t]; · simp [basisVec, rOne_mul]
    · intro s hs; simp [basisVec, hs, rZero_mul]
  have hRowCX : ∀ t : Fin 6, hgp13_CX.mem (hgp13_basis ⟨t.val, by omega⟩) := by
    intro t; refine ⟨basisVec t, ?_⟩; funext j
    rw [finSum_single t]; · simp [basisVec, rOne_mul]
    · intro s hs; simp [basisVec, hs, rZero_mul]
  have hDiffZero : ∀ c u v, hgp13_CX.mem c → hgp13_D.mem u → hgp13_D.mem v →
      diff3 vZero vAdd (twoLocalCubic a b) c u v = rZero := by
    intro c u v hc hu hv
    unfold diff3
    have h1 : twoLocalCubic a b (vAdd (vAdd c u) v) = twoLocalCubic a b (vAdd u v) := by
      have hEq : vAdd (vAdd c u) v = vAdd (vAdd u v) c := by
        funext i; unfold vAdd; rw [rAdd_assoc (c i), rAdd_comm (c i)]
      rw [hEq]; exact hPres (vAdd u v) c (hgp13_D.add_mem hu hv) hc
    have h2 : twoLocalCubic a b (vAdd c u) = twoLocalCubic a b u := by
      have hEq : vAdd c u = vAdd u c := by funext i; exact rAdd_comm _ _
      rw [hEq]; exact hPres u c hu hc
    have h3 : twoLocalCubic a b (vAdd c v) = twoLocalCubic a b v := by
      have hEq : vAdd c v = vAdd v c := by funext i; exact rAdd_comm _ _
      rw [hEq]; exact hPres v c hv hc
    have h4 : twoLocalCubic a b c = twoLocalCubic a b vZero := by
      have hEq : c = vAdd vZero c := by funext i; exact (rZero_add _).symm
      rw [hEq]; exact hPres vZero c hgp13_D.zero_mem hc
    rw [h1, h2, h3, h4]
    generalize twoLocalCubic a b (vAdd u v) = X; generalize twoLocalCubic a b u = U
    generalize twoLocalCubic a b v = V; generalize twoLocalCubic a b vZero = Z
    revert X U V Z; decide
  have hDiagCert := hgp13_diag_cert
  have hOffCert := hgp13_off_cert
  -- Step 3: Deduce `diff3 (twoLocalCubic a b) l l l = 0`, hence `twoLocalCubic a b l = 0`!
  have hSwap : ∀ {m k : Nat} (G : Fin m → Fin k → Fin 5),
      finSum (fun i : Fin m => finSum (fun j : Fin k => G i j)) =
      finSum (fun j : Fin k => finSum (fun i : Fin m => G i j)) := by
    intro m k G; induction m with
    | zero => symm; exact finSum_eq_zero _ (fun _ => rfl)
    | succ t ih =>
      change rAdd (finSum fun j => G 0 j) (finSum fun i : Fin t => finSum fun j => G i.succ j) =
             finSum (fun j => rAdd (G 0 j) (finSum fun i : Fin t => G i.succ j))
      rw [ih, ← finSum_add]
  have hDiffLLL : diff3 vZero vAdd (twoLocalCubic a b) (hgp13_basis 6) (hgp13_basis 6) (hgp13_basis 6) = rZero := by
    rw [diff3_twoLocalCubic_formula]
    have hPart1 : finSum (fun i : Fin 13 => rMul (a i) (rMul ⟨1, by decide⟩ (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 i))))) =
        finSum (fun k : Fin 29 => let (cf, p, q, r) := hgp13_cert k
          rMul cf (finSum (fun i : Fin 13 => rMul (a i) (rMul ⟨1, by decide⟩
            (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r i))))))) := by
      have h1 : (fun i : Fin 13 => rMul (a i) (rMul ⟨1, by decide⟩ (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 i))))) =
          fun i : Fin 13 => finSum (fun k : Fin 29 =>
            let (cf, p, q, r) := hgp13_cert k
            rMul cf (rMul (a i) (rMul ⟨1, by decide⟩
              (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r i)))))) := by
        funext i; rw [hDiagCert i, ← finSum_mul_left]; apply finSum_congr; intro k
        rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only
        rw [← rMul_assoc, rMul_comm (a i) cf, rMul_assoc]
      rw [h1, hSwap]; apply finSum_congr; intro k
      rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only; rw [← finSum_mul_left]
    have hPart2 : finSum (fun i : Fin 13 => finSum (fun j : Fin 13 =>
          if i = j then rZero
          else rMul (b i j) (rMul ⟨2, by decide⟩
            (rAdd (rAdd (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))
                        (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))
                  (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))))) =
        finSum (fun k : Fin 29 => let (cf, p, q, r) := hgp13_cert k
          rMul cf (finSum (fun i : Fin 13 => finSum (fun j : Fin 13 =>
            if i = j then rZero
            else rMul (b i j) (rMul ⟨2, by decide⟩
              (rAdd (rAdd (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r j)))
                          (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis r i) (hgp13_basis q j))))
                    (rMul (hgp13_basis q i) (rMul (hgp13_basis r i) (hgp13_basis ⟨p.val, by omega⟩ j))))))))) := by
      have h2 : (fun i : Fin 13 => finSum (fun j : Fin 13 =>
            if i = j then rZero
            else rMul (b i j) (rMul ⟨2, by decide⟩
              (rAdd (rAdd (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))
                          (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))
                    (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))))) =
          fun i : Fin 13 => finSum (fun k : Fin 29 =>
            let (cf, p, q, r) := hgp13_cert k
            rMul cf (finSum (fun j : Fin 13 =>
              if i = j then rZero
              else rMul (b i j) (rMul ⟨2, by decide⟩
                (rAdd (rAdd (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r j)))
                            (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis r i) (hgp13_basis q j))))
                      (rMul (hgp13_basis q i) (rMul (hgp13_basis r i) (hgp13_basis ⟨p.val, by omega⟩ j)))))))) := by
        funext i
        have hIn : (fun j : Fin 13 =>
              if i = j then rZero
              else rMul (b i j) (rMul ⟨2, by decide⟩
                (rAdd (rAdd (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))
                            (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j))))
                      (rMul (hgp13_basis 6 i) (rMul (hgp13_basis 6 i) (hgp13_basis 6 j)))))) =
            fun j : Fin 13 => finSum (fun k : Fin 29 =>
              let (cf, p, q, r) := hgp13_cert k
              rMul cf (if i = j then rZero
                else rMul (b i j) (rMul ⟨2, by decide⟩
                  (rAdd (rAdd (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis q i) (hgp13_basis r j)))
                              (rMul (hgp13_basis ⟨p.val, by omega⟩ i) (rMul (hgp13_basis r i) (hgp13_basis q j))))
                        (rMul (hgp13_basis q i) (rMul (hgp13_basis r i) (hgp13_basis ⟨p.val, by omega⟩ j))))))) := by
          funext j
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]; symm; exact finSum_eq_zero _ (fun k => by rcases hgp13_cert k with ⟨cf, _, _, _⟩; exact rMul_zero cf)
          · simp only [hij, ↓reduceIte]; rw [hOffCert i j hij, ← finSum_mul_left]
            apply finSum_congr; intro k; rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only
            rw [← rMul_assoc, rMul_comm (b i j) cf, rMul_assoc]
        rw [hIn, hSwap]; apply finSum_congr; intro k
        rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only; rw [← finSum_mul_left]
      rw [h2, hSwap]; apply finSum_congr; intro k
      rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only; rw [← finSum_mul_left]
    rw [hPart1, hPart2, ← finSum_add]
    apply finSum_eq_zero; intro k
    rcases hgp13_cert k with ⟨cf, p, q, r⟩; dsimp only
    rw [← rLeft_distrib, ← diff3_twoLocalCubic_formula,
        hDiffZero _ _ _ (hRowCX p) (hRowD q) (hRowD r), rMul_zero]
  have hAddEq : ∀ {x1 x2 y1 y2 : Fin 5}, x1 = x2 → y1 = y2 → rAdd x1 y1 = rAdd x2 y2 := by
    intro _ _ _ _ h1 h2; rw [h1, h2]
  have hFlZero : twoLocalCubic a b (hgp13_basis 6) = rZero := by
    have hDiag : diff3 vZero vAdd (twoLocalCubic a b) (hgp13_basis 6) (hgp13_basis 6) (hgp13_basis 6) =
        twoLocalCubic a b (hgp13_basis 6) := by
      rw [diff3_twoLocalCubic_formula]; unfold twoLocalCubic
      apply hAddEq
      · apply finSum_congr; intro i
        have hx : ∀ x : Fin 5, rMul ⟨1, by decide⟩ (rMul x (rMul x x)) = rPow x 3 := by decide
        rw [hx]
      · apply finSum_congr; intro i; apply finSum_congr; intro j
        split
        · rfl
        · have hx : ∀ x y : Fin 5,
              rMul ⟨2, by decide⟩ (rAdd (rAdd (rMul x (rMul x y)) (rMul x (rMul x y))) (rMul x (rMul x y))) =
              rMul (rPow x 2) y := by decide
          rw [hx]
    rw [← hDiag]; exact hDiffLLL
  intro r ⟨coeffs, hrEq⟩; subst hrEq
  let c : Fin 13 → Fin 5 := fun j => finSum (fun t : Fin 6 => rMul (coeffs ⟨t.val, by omega⟩) (hgp13_basis ⟨t.val, by omega⟩ j))
  let lam : Fin 5 := coeffs 6
  have hcMem : hgp13_CX.mem c := ⟨fun t => coeffs ⟨t.val, by omega⟩, rfl⟩
  have hSplitR : (fun j => finSum (fun t : Fin 7 => rMul (coeffs t) (hgp13_basis t j))) =
      vAdd (vScale lam (hgp13_basis 6)) c := by
    funext j; dsimp only [vAdd, vScale, c, lam]
    change rAdd (rMul (coeffs 0) (hgp13_basis 0 j)) (rAdd (rMul (coeffs 1) (hgp13_basis 1 j))
      (rAdd (rMul (coeffs 2) (hgp13_basis 2 j)) (rAdd (rMul (coeffs 3) (hgp13_basis 3 j))
      (rAdd (rMul (coeffs 4) (hgp13_basis 4 j)) (rAdd (rMul (coeffs 5) (hgp13_basis 5 j))
      (rAdd (rMul (coeffs 6) (hgp13_basis 6 j)) rZero)))))) =
      rAdd (rMul (coeffs 6) (hgp13_basis 6 j))
      (rAdd (rMul (coeffs 0) (hgp13_basis 0 j)) (rAdd (rMul (coeffs 1) (hgp13_basis 1 j))
      (rAdd (rMul (coeffs 2) (hgp13_basis 2 j)) (rAdd (rMul (coeffs 3) (hgp13_basis 3 j))
      (rAdd (rMul (coeffs 4) (hgp13_basis 4 j)) (rAdd (rMul (coeffs 5) (hgp13_basis 5 j)) rZero))))))
    rw [rAdd_zero, rAdd_zero]
    generalize rMul (coeffs 0) (hgp13_basis 0 j) = x0
    generalize rMul (coeffs 1) (hgp13_basis 1 j) = x1
    generalize rMul (coeffs 2) (hgp13_basis 2 j) = x2
    generalize rMul (coeffs 3) (hgp13_basis 3 j) = x3
    generalize rMul (coeffs 4) (hgp13_basis 4 j) = x4
    generalize rMul (coeffs 5) (hgp13_basis 5 j) = x5
    generalize rMul (coeffs 6) (hgp13_basis 6 j) = x6
    rw [rAdd_comm x5 x6, ← rAdd_assoc x4 x6 x5, rAdd_comm x4 x6, rAdd_assoc x6 x4 x5,
        ← rAdd_assoc x3 x6, rAdd_comm x3 x6, rAdd_assoc x6 x3,
        ← rAdd_assoc x2 x6, rAdd_comm x2 x6, rAdd_assoc x6 x2,
        ← rAdd_assoc x1 x6, rAdd_comm x1 x6, rAdd_assoc x6 x1,
        ← rAdd_assoc x0 x6, rAdd_comm x0 x6, rAdd_assoc x6 x0]
  rw [hSplitR, hPres (vScale lam (hgp13_basis 6)) c (hgp13_D.scale_mem lam (hRowD 6)) hcMem]
  have hHom : twoLocalCubic a b (vScale lam (hgp13_basis 6)) = rMul (rPow lam 3) (twoLocalCubic a b (hgp13_basis 6)) := by
    unfold twoLocalCubic vScale
    rw [rLeft_distrib, ← finSum_mul_left, ← finSum_mul_left]
    apply hAddEq
    · apply finSum_congr; intro i
      have h1 : ∀ s c0 x : Fin 5, rMul c0 (rPow (rMul s x) 3) = rMul (rPow s 3) (rMul c0 (rPow x 3)) := by
        intro s c0 x
        change rMul c0 (rMul (rMul s x) (rMul (rMul s x) (rMul (rMul s x) rOne))) =
               rMul (rMul s (rMul s (rMul s rOne))) (rMul c0 (rMul x (rMul x (rMul x rOne))))
        rw [rMul_one, rMul_one, rMul_one]
        have h3 : ∀ u v : Fin 5, rMul (rMul u v) (rMul (rMul u v) (rMul u v)) = rMul (rMul u (rMul u u)) (rMul v (rMul v v)) := by decide
        rw [h3 s x, ← rMul_assoc c0, rMul_comm c0 (rMul s (rMul s s)), rMul_assoc]
      exact h1 lam (a i) (hgp13_basis 6 i)
    · apply finSum_congr; intro i; rw [← finSum_mul_left]; apply finSum_congr; intro j
      split
      · exact (rMul_zero _).symm
      · have h2 : ∀ s c0 x y : Fin 5, rMul c0 (rMul (rPow (rMul s x) 2) (rMul s y)) =
            rMul (rPow s 3) (rMul c0 (rMul (rPow x 2) y)) := by
          intro s c0 x y
          have hsq : rPow (rMul s x) 2 = rMul (rPow s 2) (rPow x 2) := by
            change rMul (rMul s x) (rMul (rMul s x) rOne) = rMul (rMul s (rMul s rOne)) (rMul x (rMul x rOne))
            rw [rMul_one, rMul_one, rMul_one, ← rMul_assoc, rMul_assoc s x s, rMul_comm x s, ← rMul_assoc s s x, rMul_assoc]
          have hc3 : rMul (rPow s 2) s = rPow s 3 := by
            change rMul (rMul s (rMul s rOne)) s = rMul s (rMul s (rMul s rOne))
            rw [rMul_one, rMul_assoc]
          rw [hsq, rMul_assoc (rPow s 2), ← rMul_assoc (rPow x 2) s, rMul_comm (rPow x 2) s,
              rMul_assoc s (rPow x 2), ← rMul_assoc (rPow s 2) s, hc3,
              ← rMul_assoc c0 (rPow s 3), rMul_comm c0 (rPow s 3), rMul_assoc]
        exact h2 lam (b i j) (hgp13_basis 6 i) (hgp13_basis 6 j)
  rw [hHom, hFlZero, rMul_zero]

end SchurClifford.Pillar4

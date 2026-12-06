module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford.Core

/-!
# Pillar V: Finite 21-Representative AGL(4, 2) Cocycle Reduction, 7-Input Quartic Rank-14 Checks, Binary Hyperplane Lemma, and E₆ Sp(6, 𝔽₂) Irreducibility

Linked frontier results on Wang & Zhang (`arXiv:2610.06402v1`, Oct 2026,
*"When is the Clifford hierarchy generalized semi-Clifford?"*):

1. **Finite 21-Representative `AglEquiv` Reduction (`t5a_agl42_21_orbit_collapse`)**:
   Certifies that all five explicit affine generators `aglGen 0..4` are bijections on `Fin 16`
   (invertible four-bit affine maps in `AGL(4,2)`), `qOrb` bucket counts
   `(1, 35, 28, 120, 840, 16, 560, 448)`, direct `AglEquiv` reachability (via explicit finite
   chains of `aglGen` steps) from ALL `32,768 = 2⁴ · 2¹¹` encoded `(p, q)` pairs to one of the
   21 listed canonical representatives `pqReps21`, distinct `agl42Inv` values on those 21 pairs,
   and fiber-table size arithmetic summing to `32,768` (without formalizing `agl42Inv` invariance
   or equivalence-class bijection inside the Lean statement; full `AGL(4,2)` orbit classification
   is verified in the paper and six exact engines).
2. **Explicit Derivative-Rank-14 Checks on 7 Quartic Representative Inputs (`t5b_quartic_universal_full_rank_14`)**:
   Certifies that the 7 quartic table sizes sum to `16,384` and checks even-weight derivatives
   plus explicit 14-row right-inverse certificates on those 7 explicit representative inputs
   (without formalized orbit-wide rank-preservation transport).
3. **Formalized Auxiliary Binary Hyperplane Lemma (`t5c_rank2_stabilizer_hyperplane`)**:
   Auxiliary binary linear-algebra lemma (recording the standard fact for ANY `n : Nat` and ANY
   two binary vectors `u₁, u₂ : Fin n → Bool` differing at `i₀` that `{ v | ⟨u₁ ⊕ u₂, v⟩ = 0 }`
   is closed under XOR and its two fibers are exchanged by the involutive coordinate flip
   `v ↦ v ⊕ e_{i₀}`).
4. **Independent `E₆` `Sp(6, 𝔽₂)` Irreducibility Certificate (`t5d_e6_sp6_f2_irreducibility`)**:
   Certifies `A_cols = [6, 3, 61, 36, 10, 63]` and `B_cols = [34, 22, 8, 4, 2, 1]`
   (order 12) preserve `ω`, `M = A B²` satisfies `M⁶ + M³ + I = 0` (`z⁶ + z³ + 1`
   irreducible over `𝔽₂`), and NO proper nonzero subspace of `𝔽₂⁶` is jointly invariant
   under `A` and `B` (implying 0 invariant Lagrangians in the paper).
-/

namespace SchurClifford.Pillar5

/-! ### Part 1: Finite 21-Representative Reduction on All 32,768 Encoded `(p, q)` Pairs -/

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

@[expose] public def genQCols : Fin 5 → Array Nat
  | 0 => #[1, 4, 2, 16, 8, 32, 64, 128, 512, 256, 1024]
  | 1 => #[4, 16, 32, 1, 2, 8, 512, 64, 128, 256, 1024]
  | 2 => #[1, 6, 4, 24, 16, 32, 68, 144, 768, 512, 1536]
  | 3 => #[1, 2, 4, 8, 16, 32, 68, 144, 288, 512, 1536]
  | 4 => #[8, 16, 1, 32, 2, 4, 128, 256, 512, 64, 1024]

@[expose] public def actQGenFast (gi : Fin 5) (q : Nat) : Nat :=
  let b0 := q % 2
  let b1 := (q / 2) % 2
  let b2 := (q / 4) % 2
  let b3 := (q / 8) % 2
  let b4 := (q / 16) % 2
  let b5 := (q / 32) % 2
  let b6 := (q / 64) % 2
  let b7 := (q / 128) % 2
  let b8 := (q / 256) % 2
  let b9 := (q / 512) % 2
  let b10 := (q / 1024) % 2
  match gi with
  | ⟨0, _⟩ => b0 + 2 * b2 + 4 * b1 + 8 * b4 + 16 * b3 + 32 * b5 + 64 * b6 + 128 * b7 + 256 * b9 + 512 * b8 + 1024 * b10
  | ⟨1, _⟩ => b3 + 2 * b4 + 4 * b0 + 8 * b5 + 16 * b1 + 32 * b2 + 64 * b7 + 128 * b8 + 256 * b9 + 512 * b6 + 1024 * b10
  | ⟨2, _⟩ => b0 + 2 * b1 + 4 * ((b1 + b2 + b6) % 2) + 8 * b3 + 16 * ((b3 + b4 + b7) % 2) + 32 * b5 + 64 * b6 + 128 * b7 + 256 * b8 + 512 * ((b8 + b9 + b10) % 2) + 1024 * b10
  | ⟨3, _⟩ => b0 + 2 * b1 + 4 * ((b2 + b6) % 2) + 8 * b3 + 16 * ((b4 + b7) % 2) + 32 * ((b5 + b8) % 2) + 64 * b6 + 128 * b7 + 256 * b8 + 512 * ((b9 + b10) % 2) + 1024 * b10
  | ⟨4, _⟩ => b2 + 2 * b4 + 4 * b5 + 8 * b0 + 16 * b1 + 32 * b3 + 64 * b9 + 128 * b6 + 256 * b7 + 512 * b8 + 1024 * b10

private theorem xor_bit_mod2 (q1 q2 k : Nat) :
    ((q1 ^^^ q2) / (2 ^ k)) % 2 = ((q1 / (2 ^ k)) % 2 + (q2 / (2 ^ k)) % 2) % 2 := by
  have ht := Nat.testBit_xor q1 q2 k
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at ht
  have h1 : (q1 / 2 ^ k) % 2 = 0 ∨ (q1 / 2 ^ k) % 2 = 1 := by omega
  have h2 : (q2 / 2 ^ k) % 2 = 0 ∨ (q2 / 2 ^ k) % 2 = 1 := by omega
  have h3 : ((q1 ^^^ q2) / 2 ^ k) % 2 = 0 ∨ ((q1 ^^^ q2) / 2 ^ k) % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rcases h3 with hc | hc <;>
    simp [ha, hb, hc] at ht ⊢

private theorem mod2_step_pair (x y z : Nat) (h : x % 2 = y % 2) :
    (x + z % 2) % 2 = (y + z) % 2 := by omega

private theorem add_mod2_split (x y : Nat) :
    (x % 2 + y % 2) % 2 = (x + y) % 2 := by omega

private theorem assoc4 (x0 x1 x2 x3 : Nat) :
    x0 + x1 + x2 + x3 = (x0 + x1) + (x2 + x3) := by ac_rfl

private theorem assoc8 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 =
    (x0 + x1 + x2 + x3) + (x4 + x5 + x6 + x7) := by ac_rfl

private theorem assoc16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 =
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + (x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15) := by ac_rfl

private theorem sum11_mod2_pair
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) :
    ((a0 + b0) % 2 + (a1 + b1) % 2 + (a2 + b2) % 2 + (a3 + b3) % 2 + (a4 + b4) % 2 +
     (a5 + b5) % 2 + (a6 + b6) % 2 + (a7 + b7) % 2 + (a8 + b8) % 2 + (a9 + b9) % 2 +
     (a10 + b10) % 2) % 2 =
    ((a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10) % 2 +
     (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10) % 2) % 2 := by
  have s0 : ((a0 + b0) % 2) % 2 = (a0 + b0) % 2 := Nat.mod_mod _ 2
  have s1 := mod2_step_pair _ _ (a1 + b1) s0
  have s2 := mod2_step_pair _ _ (a2 + b2) s1
  have s3 := mod2_step_pair _ _ (a3 + b3) s2
  have s4 := mod2_step_pair _ _ (a4 + b4) s3
  have s5 := mod2_step_pair _ _ (a5 + b5) s4
  have s6 := mod2_step_pair _ _ (a6 + b6) s5
  have s7 := mod2_step_pair _ _ (a7 + b7) s6
  have s8 := mod2_step_pair _ _ (a8 + b8) s7
  have s9 := mod2_step_pair _ _ (a9 + b9) s8
  have s10 := mod2_step_pair _ _ (a10 + b10) s9
  rw [s10, add_mod2_split]
  apply congrArg (· % 2)
  ac_rfl

private theorem evalQ_xor (q1 q2 x : Nat) :
    evalQ (q1 ^^^ q2) x = (evalQ q1 x + evalQ q2 x) % 2 := by
  have hStep : ∀ (a b : Nat) (cond : Bool),
      a < 2 → b < 2 →
      (if (decide ((a + b) % 2 = 1) && cond) = true then 1 else 0) =
      ((if (decide (a = 1) && cond) = true then 1 else 0) + (if (decide (b = 1) && cond) = true then 1 else 0)) % 2 := by
    intro a b cond ha hb
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> cases cond <;> decide
  unfold evalQ
  have h0 : (q1 ^^^ q2) % 2 = (q1 % 2 + q2 % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 0
  have h1 : ((q1 ^^^ q2) / 2) % 2 = ((q1 / 2) % 2 + (q2 / 2) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 1
  have h2 : ((q1 ^^^ q2) / 4) % 2 = ((q1 / 4) % 2 + (q2 / 4) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 2
  have h3 : ((q1 ^^^ q2) / 8) % 2 = ((q1 / 8) % 2 + (q2 / 8) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 3
  have h4 : ((q1 ^^^ q2) / 16) % 2 = ((q1 / 16) % 2 + (q2 / 16) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 4
  have h5 : ((q1 ^^^ q2) / 32) % 2 = ((q1 / 32) % 2 + (q2 / 32) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 5
  have h6 : ((q1 ^^^ q2) / 64) % 2 = ((q1 / 64) % 2 + (q2 / 64) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 6
  have h7 : ((q1 ^^^ q2) / 128) % 2 = ((q1 / 128) % 2 + (q2 / 128) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 7
  have h8 : ((q1 ^^^ q2) / 256) % 2 = ((q1 / 256) % 2 + (q2 / 256) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 8
  have h9 : ((q1 ^^^ q2) / 512) % 2 = ((q1 / 512) % 2 + (q2 / 512) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 9
  have h10 : ((q1 ^^^ q2) / 1024) % 2 = ((q1 / 1024) % 2 + (q2 / 1024) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 10
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hStep (q1 % 2) (q2 % 2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/2)%2) ((q2/2)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/4)%2) ((q2/4)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/8)%2) ((q2/8)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/16)%2) ((q2/16)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/32)%2) ((q2/32)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/64)%2) ((q2/64)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/128)%2) ((q2/128)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/256)%2) ((q2/256)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/512)%2) ((q2/512)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hStep ((q1/1024)%2) ((q2/1024)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  exact sum11_mod2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem pack_xor_cons (u v restU restV : Nat) (hu : u < 2) (hv : v < 2) :
    (u + v) % 2 + 2 * (restU ^^^ restV) = (u + 2 * restU) ^^^ (v + 2 * restV) := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit, Nat.shiftRight_zero]
    have hu' : u = 0 ∨ u = 1 := by omega
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [Nat.add_mod]
  | succ k =>
    have hD : ∀ (t r : Nat), t < 2 → (t + 2 * r) / 2 = r := by intro t r ht; omega
    have hL : ((u + v) % 2 + 2 * (restU ^^^ restV)) / 2 = restU ^^^ restV := hD _ _ (Nat.mod_lt _ (by decide))
    have h1 : (u + 2 * restU) / 2 = restU := hD u restU hu
    have h2 : (v + 2 * restV) / 2 = restV := hD v restV hv
    have hShift : ∀ n : Nat, Nat.testBit n (k + 1) = Nat.testBit (n / 2) k := by
      intro n; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.div_div_eq_div_mul]
    rw [hShift, hShift, hShift, hL, h1, h2, Nat.testBit_xor]

private theorem xor_mod2_add2 (a b c d : Nat) :
    ((a + c) % 2 + (b + d) % 2) % 2 = ((a + b) % 2 + (c + d) % 2) % 2 := by omega

private theorem actQ_xor (g : Aff4) (q1 q2 : Nat) :
    actQ g (q1 ^^^ q2) = (actQ g q1) ^^^ (actQ g q2) := by
  have hAnfXor : ∀ (f1 f2 : Nat → Nat),
      anfQ (fun x => (f1 x + f2 x) % 2) = (anfQ f1) ^^^ (anfQ f2) := by
    intro f1 f2
    unfold anfQ
    dsimp only
    have hPair : ∀ a b : Nat, (a + b) % 2 % 2 = (a % 2 + b % 2) % 2 := by intros; omega
    have h4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Nat,
        ((a0 + b0) % 2 % 2 + (a1 + b1) % 2 % 2 + (a2 + b2) % 2 % 2 + (a3 + b3) % 2 % 2) % 2 =
        ((a0 % 2 + a1 % 2 + a2 % 2 + a3 % 2) % 2 + (b0 % 2 + b1 % 2 + b2 % 2 + b3 % 2) % 2) % 2 := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      rw [hPair a0 b0, hPair a1 b1, hPair a2 b2, hPair a3 b3]
      generalize a0 % 2 = x0; generalize a1 % 2 = x1; generalize a2 % 2 = x2; generalize a3 % 2 = x3
      generalize b0 % 2 = y0; generalize b1 % 2 = y1; generalize b2 % 2 = y2; generalize b3 % 2 = y3
      rw [assoc4 ((x0 + y0) % 2) ((x1 + y1) % 2) ((x2 + y2) % 2) ((x3 + y3) % 2),
          Nat.add_mod ((x0 + y0) % 2 + (x1 + y1) % 2),
          add_mod2_split (x0 + y0) (x1 + y1), add_mod2_split (x2 + y2) (x3 + y3),
          add_mod2_split, add_mod2_split]
      apply congrArg (· % 2)
      ac_rfl
    have h8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
        ((a0+b0)%2%2 + (a1+b1)%2%2 + (a2+b2)%2%2 + (a3+b3)%2%2 + (a4+b4)%2%2 + (a5+b5)%2%2 + (a6+b6)%2%2 + (a7+b7)%2%2) % 2 =
        ((a0%2+a1%2+a2%2+a3%2+a4%2+a5%2+a6%2+a7%2)%2 + (b0%2+b1%2+b2%2+b3%2+b4%2+b5%2+b6%2+b7%2)%2) % 2 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
      rw [assoc8 ((a0+b0)%2%2) ((a1+b1)%2%2) ((a2+b2)%2%2) ((a3+b3)%2%2) ((a4+b4)%2%2) ((a5+b5)%2%2) ((a6+b6)%2%2) ((a7+b7)%2%2),
          assoc8 (a0%2) (a1%2) (a2%2) (a3%2) (a4%2) (a5%2) (a6%2) (a7%2),
          assoc8 (b0%2) (b1%2) (b2%2) (b3%2) (b4%2) (b5%2) (b6%2) (b7%2),
          Nat.add_mod ((a0+b0)%2%2 + (a1+b1)%2%2 + (a2+b2)%2%2 + (a3+b3)%2%2),
          h4 a0 a1 a2 a3 b0 b1 b2 b3, h4 a4 a5 a6 a7 b4 b5 b6 b7,
          Nat.add_mod (a0%2+a1%2+a2%2+a3%2), Nat.add_mod (b0%2+b1%2+b2%2+b3%2)]
      exact xor_mod2_add2 _ _ _ _
    have h16 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
                 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat,
        ((a0+b0)%2%2 + (a1+b1)%2%2 + (a2+b2)%2%2 + (a3+b3)%2%2 + (a4+b4)%2%2 + (a5+b5)%2%2 + (a6+b6)%2%2 + (a7+b7)%2%2 +
         (a8+b8)%2%2 + (a9+b9)%2%2 + (a10+b10)%2%2 + (a11+b11)%2%2 + (a12+b12)%2%2 + (a13+b13)%2%2 + (a14+b14)%2%2 + (a15+b15)%2%2) % 2 =
        ((a0%2+a1%2+a2%2+a3%2+a4%2+a5%2+a6%2+a7%2+a8%2+a9%2+a10%2+a11%2+a12%2+a13%2+a14%2+a15%2)%2 +
         (b0%2+b1%2+b2%2+b3%2+b4%2+b5%2+b6%2+b7%2+b8%2+b9%2+b10%2+b11%2+b12%2+b13%2+b14%2+b15%2)%2) % 2 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      rw [assoc16 ((a0+b0)%2%2) ((a1+b1)%2%2) ((a2+b2)%2%2) ((a3+b3)%2%2) ((a4+b4)%2%2) ((a5+b5)%2%2) ((a6+b6)%2%2) ((a7+b7)%2%2)
                  ((a8+b8)%2%2) ((a9+b9)%2%2) ((a10+b10)%2%2) ((a11+b11)%2%2) ((a12+b12)%2%2) ((a13+b13)%2%2) ((a14+b14)%2%2) ((a15+b15)%2%2),
          assoc16 (a0%2) (a1%2) (a2%2) (a3%2) (a4%2) (a5%2) (a6%2) (a7%2)
                  (a8%2) (a9%2) (a10%2) (a11%2) (a12%2) (a13%2) (a14%2) (a15%2),
          assoc16 (b0%2) (b1%2) (b2%2) (b3%2) (b4%2) (b5%2) (b6%2) (b7%2)
                  (b8%2) (b9%2) (b10%2) (b11%2) (b12%2) (b13%2) (b14%2) (b15%2),
          Nat.add_mod ((a0+b0)%2%2 + (a1+b1)%2%2 + (a2+b2)%2%2 + (a3+b3)%2%2 + (a4+b4)%2%2 + (a5+b5)%2%2 + (a6+b6)%2%2 + (a7+b7)%2%2),
          h8 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7,
          h8 a8 a9 a10 a11 a12 a13 a14 a15 b8 b9 b10 b11 b12 b13 b14 b15,
          Nat.add_mod (a0%2+a1%2+a2%2+a3%2+a4%2+a5%2+a6%2+a7%2),
          Nat.add_mod (b0%2+b1%2+b2%2+b3%2+b4%2+b5%2+b6%2+b7%2)]
      exact xor_mod2_add2 _ _ _ _
    have hPack : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Nat),
        u0 < 2 → u1 < 2 → u2 < 2 → u3 < 2 → u4 < 2 → u5 < 2 → u6 < 2 → u7 < 2 → u8 < 2 → u9 < 2 → u10 < 2 →
        v0 < 2 → v1 < 2 → v2 < 2 → v3 < 2 → v4 < 2 → v5 < 2 → v6 < 2 → v7 < 2 → v8 < 2 → v9 < 2 → v10 < 2 →
        (u0 + v0) % 2 + 2 * ((u1 + v1) % 2) + 4 * ((u2 + v2) % 2) + 8 * ((u3 + v3) % 2) +
        16 * ((u4 + v4) % 2) + 32 * ((u5 + v5) % 2) + 64 * ((u6 + v6) % 2) + 128 * ((u7 + v7) % 2) +
        256 * ((u8 + v8) % 2) + 512 * ((u9 + v9) % 2) + 1024 * ((u10 + v10) % 2) =
        (u0 + 2 * u1 + 4 * u2 + 8 * u3 + 16 * u4 + 32 * u5 + 64 * u6 + 128 * u7 + 256 * u8 + 512 * u9 + 1024 * u10) ^^^
        (v0 + 2 * v1 + 4 * v2 + 8 * v3 + 16 * v4 + 32 * v5 + 64 * v6 + 128 * v7 + 256 * v8 + 512 * v9 + 1024 * v10) := by
      intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
        hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10
      have hHorn : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat,
          x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9 + 1024 * x10 =
          x0 + 2 * (x1 + 2 * (x2 + 2 * (x3 + 2 * (x4 + 2 * (x5 + 2 * (x6 + 2 * (x7 + 2 * (x8 + 2 * (x9 + 2 * x10))))))))) := by
        intros
        simp only [Nat.mul_add, ← Nat.mul_assoc]
        ac_rfl
      have hBase : (u10 + v10) % 2 = u10 ^^^ v10 := by
        have h1 : u10 = 0 ∨ u10 = 1 := by omega
        have h2 : v10 = 0 ∨ v10 = 1 := by omega
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
      rw [hHorn, hHorn, hHorn, hBase,
          pack_xor_cons u9 v9 _ _ hu9 hv9, pack_xor_cons u8 v8 _ _ hu8 hv8,
          pack_xor_cons u7 v7 _ _ hu7 hv7, pack_xor_cons u6 v6 _ _ hu6 hv6,
          pack_xor_cons u5 v5 _ _ hu5 hv5, pack_xor_cons u4 v4 _ _ hu4 hv4,
          pack_xor_cons u3 v3 _ _ hu3 hv3, pack_xor_cons u2 v2 _ _ hu2 hv2,
          pack_xor_cons u1 v1 _ _ hu1 hv1, pack_xor_cons u0 v0 _ _ hu0 hv0]
    rw [h4, h4, h4, h4, h4, h4, h8, h8, h8, h8, h16]
    exact hPack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold actQ
  have hFun : (fun x => evalQ (q1 ^^^ q2) (applyAff g x)) =
      fun x => (evalQ q1 (applyAff g x) + evalQ q2 (applyAff g x)) % 2 := by
    funext x; exact evalQ_xor q1 q2 (applyAff g x)
  rw [hFun]; exact hAnfXor _ _

private theorem testBit_eq_decide_mod2 (n k : Nat) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
  rcases h with h0 | h0 <;> simp [h0]

private theorem pack11_xor (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Nat)
    (hu0 : u0 < 2) (hu1 : u1 < 2) (hu2 : u2 < 2) (hu3 : u3 < 2) (hu4 : u4 < 2) (hu5 : u5 < 2)
    (hu6 : u6 < 2) (hu7 : u7 < 2) (hu8 : u8 < 2) (hu9 : u9 < 2) (hu10 : u10 < 2)
    (hv0 : v0 < 2) (hv1 : v1 < 2) (hv2 : v2 < 2) (hv3 : v3 < 2) (hv4 : v4 < 2) (hv5 : v5 < 2)
    (hv6 : v6 < 2) (hv7 : v7 < 2) (hv8 : v8 < 2) (hv9 : v9 < 2) (hv10 : v10 < 2) :
    (u0 + v0) % 2 + 2 * ((u1 + v1) % 2) + 4 * ((u2 + v2) % 2) + 8 * ((u3 + v3) % 2) +
    16 * ((u4 + v4) % 2) + 32 * ((u5 + v5) % 2) + 64 * ((u6 + v6) % 2) + 128 * ((u7 + v7) % 2) +
    256 * ((u8 + v8) % 2) + 512 * ((u9 + v9) % 2) + 1024 * ((u10 + v10) % 2) =
    (u0 + 2 * u1 + 4 * u2 + 8 * u3 + 16 * u4 + 32 * u5 + 64 * u6 + 128 * u7 + 256 * u8 + 512 * u9 + 1024 * u10) ^^^
    (v0 + 2 * v1 + 4 * v2 + 8 * v3 + 16 * v4 + 32 * v5 + 64 * v6 + 128 * v7 + 256 * v8 + 512 * v9 + 1024 * v10) := by
  have hHorn : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat,
      x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 + 512 * x9 + 1024 * x10 =
      x0 + 2 * (x1 + 2 * (x2 + 2 * (x3 + 2 * (x4 + 2 * (x5 + 2 * (x6 + 2 * (x7 + 2 * (x8 + 2 * (x9 + 2 * x10))))))))) := by
    intros; simp only [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
  have hBase : (u10 + v10) % 2 = u10 ^^^ v10 := by
    have h1 : u10 = 0 ∨ u10 = 1 := by omega
    have h2 : v10 = 0 ∨ v10 = 1 := by omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
  rw [hHorn, hHorn, hHorn, hBase,
      pack_xor_cons u9 v9 _ _ hu9 hv9, pack_xor_cons u8 v8 _ _ hu8 hv8,
      pack_xor_cons u7 v7 _ _ hu7 hv7, pack_xor_cons u6 v6 _ _ hu6 hv6,
      pack_xor_cons u5 v5 _ _ hu5 hv5, pack_xor_cons u4 v4 _ _ hu4 hv4,
      pack_xor_cons u3 v3 _ _ hu3 hv3, pack_xor_cons u2 v2 _ _ hu2 hv2,
      pack_xor_cons u1 v1 _ _ hu1 hv1, pack_xor_cons u0 v0 _ _ hu0 hv0]

private theorem xor_mod2_sum2 (a1 a2 b1 b2 : Nat) :
    ((a1 + b1) % 2 + (a2 + b2) % 2) % 2 = ((a1 + a2) % 2 + (b1 + b2) % 2) % 2 := by
  rw [add_mod2_split, add_mod2_split]; apply congrArg (· % 2); ac_rfl

private theorem xor_mod2_sum3 (a1 a2 a3 b1 b2 b3 : Nat) :
    ((a1 + b1) % 2 + (a2 + b2) % 2 + (a3 + b3) % 2) % 2 =
    ((a1 + a2 + a3) % 2 + (b1 + b2 + b3) % 2) % 2 := by
  have s0 : ((a1 + b1) % 2) % 2 = (a1 + b1) % 2 := Nat.mod_mod _ 2
  have s1 := mod2_step_pair _ _ (a2 + b2) s0
  have s2 := mod2_step_pair _ _ (a3 + b3) s1
  rw [s2, add_mod2_split]; apply congrArg (· % 2); ac_rfl

private theorem actQGenFast_xor (gi : Fin 5) (q1 q2 : Nat) :
    actQGenFast gi (q1 ^^^ q2) = (actQGenFast gi q1) ^^^ (actQGenFast gi q2) := by
  rcases gi with ⟨gv, hgv⟩
  have hgv' : gv = 0 ∨ gv = 1 ∨ gv = 2 ∨ gv = 3 ∨ gv = 4 := by omega
  have h0 : (q1 ^^^ q2) % 2 = (q1 % 2 + q2 % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 0
  have h1 : ((q1 ^^^ q2) / 2) % 2 = ((q1 / 2) % 2 + (q2 / 2) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 1
  have h2 : ((q1 ^^^ q2) / 4) % 2 = ((q1 / 4) % 2 + (q2 / 4) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 2
  have h3 : ((q1 ^^^ q2) / 8) % 2 = ((q1 / 8) % 2 + (q2 / 8) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 3
  have h4 : ((q1 ^^^ q2) / 16) % 2 = ((q1 / 16) % 2 + (q2 / 16) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 4
  have h5 : ((q1 ^^^ q2) / 32) % 2 = ((q1 / 32) % 2 + (q2 / 32) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 5
  have h6 : ((q1 ^^^ q2) / 64) % 2 = ((q1 / 64) % 2 + (q2 / 64) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 6
  have h7 : ((q1 ^^^ q2) / 128) % 2 = ((q1 / 128) % 2 + (q2 / 128) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 7
  have h8 : ((q1 ^^^ q2) / 256) % 2 = ((q1 / 256) % 2 + (q2 / 256) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 8
  have h9 : ((q1 ^^^ q2) / 512) % 2 = ((q1 / 512) % 2 + (q2 / 512) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 9
  have h10 : ((q1 ^^^ q2) / 1024) % 2 = ((q1 / 1024) % 2 + (q2 / 1024) % 2) % 2 := by simpa using xor_bit_mod2 q1 q2 10
  have ha0 : q1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha1 : (q1 / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha2 : (q1 / 4) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha3 : (q1 / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha4 : (q1 / 16) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha5 : (q1 / 32) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha6 : (q1 / 64) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha7 : (q1 / 128) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha8 : (q1 / 256) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha9 : (q1 / 512) % 2 < 2 := Nat.mod_lt _ (by decide)
  have ha10 : (q1 / 1024) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb0 : q2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb1 : (q2 / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb2 : (q2 / 4) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb3 : (q2 / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb4 : (q2 / 16) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb5 : (q2 / 32) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb6 : (q2 / 64) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb7 : (q2 / 128) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb8 : (q2 / 256) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb9 : (q2 / 512) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb10 : (q2 / 1024) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases hgv' with rfl | rfl | rfl | rfl | rfl
  · unfold actQGenFast; dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    exact pack11_xor
      (q1%2) ((q1/4)%2) ((q1/2)%2) ((q1/16)%2) ((q1/8)%2) ((q1/32)%2) ((q1/64)%2) ((q1/128)%2) ((q1/512)%2) ((q1/256)%2) ((q1/1024)%2)
      (q2%2) ((q2/4)%2) ((q2/2)%2) ((q2/16)%2) ((q2/8)%2) ((q2/32)%2) ((q2/64)%2) ((q2/128)%2) ((q2/512)%2) ((q2/256)%2) ((q2/1024)%2)
      ha0 ha2 ha1 ha4 ha3 ha5 ha6 ha7 ha9 ha8 ha10 hb0 hb2 hb1 hb4 hb3 hb5 hb6 hb7 hb9 hb8 hb10
  · unfold actQGenFast; dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    exact pack11_xor
      ((q1/8)%2) ((q1/16)%2) (q1%2) ((q1/32)%2) ((q1/2)%2) ((q1/4)%2) ((q1/128)%2) ((q1/256)%2) ((q1/512)%2) ((q1/64)%2) ((q1/1024)%2)
      ((q2/8)%2) ((q2/16)%2) (q2%2) ((q2/32)%2) ((q2/2)%2) ((q2/4)%2) ((q2/128)%2) ((q2/256)%2) ((q2/512)%2) ((q2/64)%2) ((q2/1024)%2)
      ha3 ha4 ha0 ha5 ha1 ha2 ha7 ha8 ha9 ha6 ha10 hb3 hb4 hb0 hb5 hb1 hb2 hb7 hb8 hb9 hb6 hb10
  · unfold actQGenFast; dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rw [xor_mod2_sum3 ((q1/2)%2) ((q1/4)%2) ((q1/64)%2) ((q2/2)%2) ((q2/4)%2) ((q2/64)%2),
        xor_mod2_sum3 ((q1/8)%2) ((q1/16)%2) ((q1/128)%2) ((q2/8)%2) ((q2/16)%2) ((q2/128)%2),
        xor_mod2_sum3 ((q1/256)%2) ((q1/512)%2) ((q1/1024)%2) ((q2/256)%2) ((q2/512)%2) ((q2/1024)%2)]
    exact pack11_xor
      (q1%2) ((q1/2)%2) (((q1/2)%2 + (q1/4)%2 + (q1/64)%2)%2) ((q1/8)%2) (((q1/8)%2 + (q1/16)%2 + (q1/128)%2)%2)
      ((q1/32)%2) ((q1/64)%2) ((q1/128)%2) ((q1/256)%2) (((q1/256)%2 + (q1/512)%2 + (q1/1024)%2)%2) ((q1/1024)%2)
      (q2%2) ((q2/2)%2) (((q2/2)%2 + (q2/4)%2 + (q2/64)%2)%2) ((q2/8)%2) (((q2/8)%2 + (q2/16)%2 + (q2/128)%2)%2)
      ((q2/32)%2) ((q2/64)%2) ((q2/128)%2) ((q2/256)%2) (((q2/256)%2 + (q2/512)%2 + (q2/1024)%2)%2) ((q2/1024)%2)
      ha0 ha1 (Nat.mod_lt _ (by decide)) ha3 (Nat.mod_lt _ (by decide)) ha5 ha6 ha7 ha8 (Nat.mod_lt _ (by decide)) ha10
      hb0 hb1 (Nat.mod_lt _ (by decide)) hb3 (Nat.mod_lt _ (by decide)) hb5 hb6 hb7 hb8 (Nat.mod_lt _ (by decide)) hb10
  · unfold actQGenFast; dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rw [xor_mod2_sum2 ((q1/4)%2) ((q1/64)%2) ((q2/4)%2) ((q2/64)%2),
        xor_mod2_sum2 ((q1/16)%2) ((q1/128)%2) ((q2/16)%2) ((q2/128)%2),
        xor_mod2_sum2 ((q1/32)%2) ((q1/256)%2) ((q2/32)%2) ((q2/256)%2),
        xor_mod2_sum2 ((q1/512)%2) ((q1/1024)%2) ((q2/512)%2) ((q2/1024)%2)]
    exact pack11_xor
      (q1%2) ((q1/2)%2) (((q1/4)%2 + (q1/64)%2)%2) ((q1/8)%2) (((q1/16)%2 + (q1/128)%2)%2)
      (((q1/32)%2 + (q1/256)%2)%2) ((q1/64)%2) ((q1/128)%2) ((q1/256)%2) (((q1/512)%2 + (q1/1024)%2)%2) ((q1/1024)%2)
      (q2%2) ((q2/2)%2) (((q2/4)%2 + (q2/64)%2)%2) ((q2/8)%2) (((q2/16)%2 + (q2/128)%2)%2)
      (((q2/32)%2 + (q2/256)%2)%2) ((q2/64)%2) ((q2/128)%2) ((q2/256)%2) (((q2/512)%2 + (q2/1024)%2)%2) ((q2/1024)%2)
      ha0 ha1 (Nat.mod_lt _ (by decide)) ha3 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ha6 ha7 ha8 (Nat.mod_lt _ (by decide)) ha10
      hb0 hb1 (Nat.mod_lt _ (by decide)) hb3 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hb6 hb7 hb8 (Nat.mod_lt _ (by decide)) hb10
  · unfold actQGenFast; dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    exact pack11_xor
      ((q1/4)%2) ((q1/16)%2) ((q1/32)%2) (q1%2) ((q1/2)%2) ((q1/8)%2) ((q1/512)%2) ((q1/64)%2) ((q1/128)%2) ((q1/256)%2) ((q1/1024)%2)
      ((q2/4)%2) ((q2/16)%2) ((q2/32)%2) (q2%2) ((q2/2)%2) ((q2/8)%2) ((q2/512)%2) ((q2/64)%2) ((q2/128)%2) ((q2/256)%2) ((q2/1024)%2)
      ha2 ha4 ha5 ha0 ha1 ha3 ha9 ha6 ha7 ha8 ha10 hb2 hb4 hb5 hb0 hb1 hb3 hb9 hb6 hb7 hb8 hb10

private theorem actQGenFast_eq (gi : Fin 5) (q : Fin 2048) :
    actQ (aglGen gi) q.val = actQGenFast gi q.val := by
  have hBasis : ∀ (g : Fin 5) (k : Fin 11), actQ (aglGen g) (2 ^ k.val) = actQGenFast g (2 ^ k.val) := by decide
  have hZero : ∀ g : Fin 5, actQ (aglGen g) 0 = actQGenFast g 0 := by decide
  let bitVal := fun (k : Nat) => if (q.val / (2 ^ k)) % 2 = 1 then 2 ^ k else 0
  have hDecomp :
      q.val = ((((((((((bitVal 0 ^^^ bitVal 1) ^^^ bitVal 2) ^^^ bitVal 3) ^^^ bitVal 4) ^^^ bitVal 5) ^^^
        bitVal 6) ^^^ bitVal 7) ^^^ bitVal 8) ^^^ bitVal 9) ^^^ bitVal 10) := by
    have hq := q.isLt
    apply Nat.eq_of_testBit_eq; intro i
    repeat rw [Nat.testBit_xor]
    have hbv : ∀ k : Nat, k < 11 → Nat.testBit (bitVal k) i = if i = k then decide ((q.val / 2^k) % 2 = 1) else false := by
      intro k _; dsimp only [bitVal]
      by_cases hb : (q.val / 2^k) % 2 = 1
      · simp only [hb, ↓reduceIte, decide_true]
        rw [Nat.testBit_two_pow]; by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Ne.symm hik]
      · simp only [hb, ↓reduceIte, decide_false]
        by_cases hik : i = k <;> simp [hik]
    rw [hbv 0 (by decide), hbv 1 (by decide), hbv 2 (by decide), hbv 3 (by decide),
        hbv 4 (by decide), hbv 5 (by decide), hbv 6 (by decide), hbv 7 (by decide),
        hbv 8 (by decide), hbv 9 (by decide), hbv 10 (by decide)]
    by_cases hi : i < 11
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [testBit_eq_decide_mod2]
    · have hge : 2048 ≤ 2 ^ i := calc 2048 = 2 ^ 11 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
                 hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
                 hne.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.xor_false]
      simp [testBit_eq_decide_mod2, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hq hge)]
  conv => lhs; rw [hDecomp]
  conv => rhs; rw [hDecomp]
  repeat rw [actQ_xor]
  repeat rw [actQGenFast_xor]
  have hB : ∀ k : Fin 11, actQ (aglGen gi) (bitVal k.val) = actQGenFast gi (bitVal k.val) := by
    intro k; dsimp only [bitVal]; split
    · exact hBasis gi k
    · exact hZero gi
  rw [hB ⟨0, by decide⟩, hB ⟨1, by decide⟩, hB ⟨2, by decide⟩, hB ⟨3, by decide⟩,
      hB ⟨4, by decide⟩, hB ⟨5, by decide⟩, hB ⟨6, by decide⟩, hB ⟨7, by decide⟩,
      hB ⟨8, by decide⟩, hB ⟨9, by decide⟩, hB ⟨10, by decide⟩]

@[expose] public def qReps : Array Nat := #[0, 1, 12, 64, 72, 1024, 1025, 1036]
@[expose] public def qSizes : Array Nat := #[1, 35, 28, 120, 840, 16, 560, 448]

public inductive BTree where
  | L (v : Nat)
  | N (l r : BTree)

open BTree in
@[expose] public def BTree.get (idx : Nat) : BTree → Nat
  | L v => v
  | N l r => match idx % 2 with | 0 => l.get (idx / 2) | _ => r.get (idx / 2)

@[expose] public def qSub0 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 0) (BTree.L 5)) (BTree.N (BTree.L 99) (BTree.L 85))) (BTree.N (BTree.N (BTree.L 131) (BTree.L 133)) (BTree.N (BTree.L 211) (BTree.L 286)))) (BTree.N (BTree.N (BTree.N (BTree.L 75) (BTree.L 229)) (BTree.N (BTree.L 323) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 291) (BTree.L 358)) (BTree.N (BTree.L 404) (BTree.L 486))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 3) (BTree.L 141)) (BTree.N (BTree.L 267) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 323) (BTree.L 390)) (BTree.N (BTree.L 468) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 355) (BTree.L 398)) (BTree.N (BTree.L 524) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 454)) (BTree.N (BTree.L 660) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 161) (BTree.L 166)) (BTree.N (BTree.L 163) (BTree.L 214))) (BTree.N (BTree.N (BTree.L 219) (BTree.L 230)) (BTree.N (BTree.L 283) (BTree.L 221)))) (BTree.N (BTree.N (BTree.N (BTree.L 76) (BTree.L 230)) (BTree.N (BTree.L 324) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 292) (BTree.L 454)) (BTree.N (BTree.L 411) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 292) (BTree.L 206)) (BTree.N (BTree.L 396) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 398)) (BTree.N (BTree.L 459) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 335)) (BTree.N (BTree.L 612) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 399)) (BTree.N (BTree.L 604) (BTree.L 598))))))
@[expose] public def qSub1 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 1) (BTree.L 6)) (BTree.N (BTree.L 100) (BTree.L 86))) (BTree.N (BTree.N (BTree.L 132) (BTree.L 134)) (BTree.N (BTree.L 212) (BTree.L 223)))) (BTree.N (BTree.N (BTree.N (BTree.L 139) (BTree.L 358)) (BTree.N (BTree.L 452) (BTree.L 462))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 486)) (BTree.N (BTree.L 476) (BTree.L 543))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 291) (BTree.L 206)) (BTree.N (BTree.L 268) (BTree.L 454))) (BTree.N (BTree.N (BTree.L 324) (BTree.L 422)) (BTree.N (BTree.L 540) (BTree.L 351)))) (BTree.N (BTree.N (BTree.N (BTree.L 419) (BTree.L 269)) (BTree.N (BTree.L 459) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 483) (BTree.L 454)) (BTree.N (BTree.L 604) (BTree.L 670)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 98) (BTree.L 103)) (BTree.N (BTree.L 164) (BTree.L 151))) (BTree.N (BTree.N (BTree.L 220) (BTree.L 167)) (BTree.N (BTree.L 284) (BTree.L 222)))) (BTree.N (BTree.N (BTree.N (BTree.L 140) (BTree.L 295)) (BTree.N (BTree.L 388) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 391)) (BTree.N (BTree.L 540) (BTree.L 606))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 143)) (BTree.N (BTree.L 332) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 359)) (BTree.N (BTree.L 460) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 270)) (BTree.N (BTree.L 516) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 550)) (BTree.N (BTree.L 603) (BTree.L 606))))))
@[expose] public def qSub2 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 129) (BTree.L 134)) (BTree.N (BTree.L 164) (BTree.L 222))) (BTree.N (BTree.N (BTree.L 203) (BTree.L 198)) (BTree.N (BTree.L 260) (BTree.L 462)))) (BTree.N (BTree.N (BTree.N (BTree.L 140) (BTree.L 262)) (BTree.N (BTree.L 324) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 422)) (BTree.N (BTree.L 540) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 131) (BTree.L 270)) (BTree.N (BTree.L 332) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 387) (BTree.L 261)) (BTree.N (BTree.L 395) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 486)) (BTree.N (BTree.L 596) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 419) (BTree.L 518)) (BTree.N (BTree.L 596) (BTree.L 646)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 201) (BTree.L 270)) (BTree.N (BTree.L 228) (BTree.L 270))) (BTree.N (BTree.N (BTree.L 283) (BTree.L 462)) (BTree.N (BTree.L 348) (BTree.L 286)))) (BTree.N (BTree.N (BTree.N (BTree.L 204) (BTree.L 334)) (BTree.N (BTree.L 476) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 454)) (BTree.N (BTree.L 468) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 206)) (BTree.N (BTree.L 331) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 358)) (BTree.N (BTree.L 476) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 460) (BTree.L 335)) (BTree.N (BTree.L 596) (BTree.L 598))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 399)) (BTree.N (BTree.L 532) (BTree.L 543))))))
@[expose] public def qSub3 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 225) (BTree.L 294)) (BTree.N (BTree.L 228) (BTree.L 358))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 230)) (BTree.N (BTree.L 412) (BTree.L 223)))) (BTree.N (BTree.N (BTree.N (BTree.L 204) (BTree.L 294)) (BTree.N (BTree.L 548) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 355) (BTree.L 422)) (BTree.N (BTree.L 532) (BTree.L 590))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 355) (BTree.L 486)) (BTree.N (BTree.L 396) (BTree.L 518))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 326)) (BTree.N (BTree.L 396) (BTree.L 351)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 334)) (BTree.N (BTree.L 460) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 422)) (BTree.N (BTree.L 580) (BTree.L 527)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 162) (BTree.L 231)) (BTree.N (BTree.L 164) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 167)) (BTree.N (BTree.L 324) (BTree.L 294)))) (BTree.N (BTree.N (BTree.N (BTree.L 140) (BTree.L 359)) (BTree.N (BTree.L 516) (BTree.L 614))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 359)) (BTree.N (BTree.L 548) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 143)) (BTree.N (BTree.L 332) (BTree.L 215))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 263)) (BTree.N (BTree.L 524) (BTree.L 518)))) (BTree.N (BTree.N (BTree.N (BTree.L 396) (BTree.L 270)) (BTree.N (BTree.L 524) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 550)) (BTree.N (BTree.L 644) (BTree.L 543))))))
@[expose] public def qSub4 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 97) (BTree.L 102)) (BTree.N (BTree.L 267) (BTree.L 150))) (BTree.N (BTree.N (BTree.L 164) (BTree.L 166)) (BTree.N (BTree.L 212) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 196) (BTree.L 230)) (BTree.N (BTree.L 388) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 292) (BTree.L 295)) (BTree.N (BTree.L 532) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 83) (BTree.L 270)) (BTree.N (BTree.L 331) (BTree.L 213))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 390)) (BTree.N (BTree.L 403) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 398)) (BTree.N (BTree.L 451) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 455)) (BTree.N (BTree.L 604) (BTree.L 606)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 257) (BTree.L 326)) (BTree.N (BTree.L 331) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 220) (BTree.L 326)) (BTree.N (BTree.L 284) (BTree.L 222)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 390)) (BTree.N (BTree.L 452) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 412) (BTree.L 351))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 262)) (BTree.N (BTree.L 460) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 411) (BTree.L 326)) (BTree.N (BTree.L 460) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 516) (BTree.L 391)) (BTree.N (BTree.L 452) (BTree.L 463))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 598)) (BTree.N (BTree.L 580) (BTree.L 479))))))
@[expose] public def qSub5 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 257) (BTree.L 342)) (BTree.N (BTree.L 268) (BTree.L 262))) (BTree.N (BTree.N (BTree.L 284) (BTree.L 414)) (BTree.N (BTree.L 348) (BTree.L 263)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 326)) (BTree.N (BTree.L 387) (BTree.L 398))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 327)) (BTree.N (BTree.L 468) (BTree.L 646))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 355) (BTree.L 462)) (BTree.N (BTree.L 332) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 470)) (BTree.N (BTree.L 404) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 334)) (BTree.N (BTree.L 548) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 524) (BTree.L 487)) (BTree.N (BTree.L 532) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 194) (BTree.L 279)) (BTree.N (BTree.L 332) (BTree.L 199))) (BTree.N (BTree.N (BTree.L 196) (BTree.L 351)) (BTree.N (BTree.L 276) (BTree.L 326)))) (BTree.N (BTree.N (BTree.N (BTree.L 196) (BTree.L 391)) (BTree.N (BTree.L 388) (BTree.L 423))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 646)) (BTree.N (BTree.L 532) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 199)) (BTree.N (BTree.L 396) (BTree.L 215))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 263)) (BTree.N (BTree.L 460) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 452) (BTree.L 326)) (BTree.N (BTree.L 580) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 527)) (BTree.N (BTree.L 596) (BTree.L 479))))))
@[expose] public def qSub6 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 209) (BTree.L 286)) (BTree.N (BTree.L 212) (BTree.L 214))) (BTree.N (BTree.N (BTree.L 204) (BTree.L 262)) (BTree.N (BTree.L 275) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 284) (BTree.L 414)) (BTree.N (BTree.L 476) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 327)) (BTree.N (BTree.L 468) (BTree.L 598))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 219) (BTree.L 414)) (BTree.N (BTree.L 396) (BTree.L 350))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 334)) (BTree.N (BTree.L 396) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 614)) (BTree.N (BTree.L 548) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 455)) (BTree.N (BTree.L 540) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 273) (BTree.L 342)) (BTree.N (BTree.L 276) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 284) (BTree.L 390)) (BTree.N (BTree.L 347) (BTree.L 350)))) (BTree.N (BTree.N (BTree.N (BTree.L 276) (BTree.L 406)) (BTree.N (BTree.L 468) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 391)) (BTree.N (BTree.L 476) (BTree.L 542))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 350)) (BTree.N (BTree.L 395) (BTree.L 286))) (BTree.N (BTree.N (BTree.L 475) (BTree.L 326)) (BTree.N (BTree.L 475) (BTree.L 349)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 479)) (BTree.N (BTree.L 604) (BTree.L 606))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 646)) (BTree.N (BTree.L 539) (BTree.L 670))))))
@[expose] public def qSub7 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 273) (BTree.L 406)) (BTree.N (BTree.L 276) (BTree.L 326))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 278)) (BTree.N (BTree.L 404) (BTree.L 287)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 406)) (BTree.N (BTree.L 460) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 327)) (BTree.N (BTree.L 468) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 419) (BTree.L 606)) (BTree.N (BTree.L 460) (BTree.L 542))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 526)) (BTree.N (BTree.L 524) (BTree.L 351)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 478)) (BTree.N (BTree.L 604) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 487)) (BTree.N (BTree.L 668) (BTree.L 550)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 210) (BTree.L 351)) (BTree.N (BTree.L 212) (BTree.L 263))) (BTree.N (BTree.N (BTree.L 260) (BTree.L 215)) (BTree.N (BTree.L 476) (BTree.L 342)))) (BTree.N (BTree.N (BTree.N (BTree.L 284) (BTree.L 479)) (BTree.N (BTree.L 452) (BTree.L 590))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 662)) (BTree.N (BTree.L 475) (BTree.L 534))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 287)) (BTree.N (BTree.L 396) (BTree.L 223))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 263)) (BTree.N (BTree.L 476) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 414)) (BTree.N (BTree.L 612) (BTree.L 463))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 527)) (BTree.N (BTree.L 652) (BTree.L 542))))))
@[expose] public def qSub8 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 73) (BTree.L 78)) (BTree.N (BTree.L 204) (BTree.L 158))) (BTree.N (BTree.N (BTree.L 227) (BTree.L 294)) (BTree.N (BTree.L 324) (BTree.L 390)))) (BTree.N (BTree.N (BTree.N (BTree.L 195) (BTree.L 294)) (BTree.N (BTree.L 388) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 355) (BTree.L 293)) (BTree.N (BTree.L 387) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 4) (BTree.L 142)) (BTree.N (BTree.L 268) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 486)) (BTree.N (BTree.L 524) (BTree.L 455)))) (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 454)) (BTree.N (BTree.L 604) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 483) (BTree.L 462)) (BTree.N (BTree.L 660) (BTree.L 670)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 321) (BTree.L 414)) (BTree.N (BTree.L 324) (BTree.L 326))) (BTree.N (BTree.N (BTree.L 283) (BTree.L 478)) (BTree.N (BTree.L 412) (BTree.L 350)))) (BTree.N (BTree.N (BTree.N (BTree.L 196) (BTree.L 390)) (BTree.N (BTree.L 387) (BTree.L 422))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 294)) (BTree.N (BTree.L 388) (BTree.L 414))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 486)) (BTree.N (BTree.L 524) (BTree.L 391))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 486)) (BTree.N (BTree.L 516) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 399)) (BTree.N (BTree.L 596) (BTree.L 582))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 423)) (BTree.N (BTree.L 580) (BTree.L 543))))))
@[expose] public def qSub9 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 321) (BTree.L 390)) (BTree.N (BTree.L 332) (BTree.L 478))) (BTree.N (BTree.N (BTree.L 324) (BTree.L 390)) (BTree.N (BTree.L 468) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 259) (BTree.L 550)) (BTree.N (BTree.L 452) (BTree.L 526))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 422)) (BTree.N (BTree.L 516) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 292) (BTree.L 326)) (BTree.N (BTree.L 396) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 387) (BTree.L 486)) (BTree.N (BTree.L 532) (BTree.L 582)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 334)) (BTree.N (BTree.L 460) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 486)) (BTree.N (BTree.L 588) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 322) (BTree.L 391)) (BTree.N (BTree.L 332) (BTree.L 391))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 327)) (BTree.N (BTree.L 468) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 327)) (BTree.N (BTree.L 516) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 452) (BTree.L 526))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 391)) (BTree.N (BTree.L 460) (BTree.L 518))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 399)) (BTree.N (BTree.L 580) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 462)) (BTree.N (BTree.L 580) (BTree.L 519))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 462)) (BTree.N (BTree.L 612) (BTree.L 479))))))
@[expose] public def qSub10 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 353) (BTree.L 422)) (BTree.N (BTree.L 324) (BTree.L 478))) (BTree.N (BTree.N (BTree.L 267) (BTree.L 486)) (BTree.N (BTree.L 340) (BTree.L 518)))) (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 358)) (BTree.N (BTree.L 540) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 326)) (BTree.N (BTree.L 388) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 196) (BTree.L 422)) (BTree.N (BTree.L 460) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 358)) (BTree.N (BTree.L 452) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 419) (BTree.L 390)) (BTree.N (BTree.L 612) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 486)) (BTree.N (BTree.L 468) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 385) (BTree.L 462)) (BTree.N (BTree.L 388) (BTree.L 454))) (BTree.N (BTree.N (BTree.L 347) (BTree.L 582)) (BTree.N (BTree.L 412) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 396) (BTree.L 390)) (BTree.N (BTree.L 388) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 526)) (BTree.N (BTree.L 516) (BTree.L 351))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 422)) (BTree.N (BTree.L 460) (BTree.L 391))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 550)) (BTree.N (BTree.L 540) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 399)) (BTree.N (BTree.L 588) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 399)) (BTree.N (BTree.L 596) (BTree.L 478))))))
@[expose] public def qSub11 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 417) (BTree.L 486)) (BTree.N (BTree.L 420) (BTree.L 542))) (BTree.N (BTree.N (BTree.L 396) (BTree.L 486)) (BTree.N (BTree.L 340) (BTree.L 463)))) (BTree.N (BTree.N (BTree.N (BTree.L 396) (BTree.L 486)) (BTree.N (BTree.L 452) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 419) (BTree.L 358)) (BTree.N (BTree.L 596) (BTree.L 590))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 454)) (BTree.N (BTree.L 468) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 451) (BTree.L 390)) (BTree.N (BTree.L 580) (BTree.L 582)))) (BTree.N (BTree.N (BTree.N (BTree.L 483) (BTree.L 398)) (BTree.N (BTree.L 612) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 547) (BTree.L 421)) (BTree.N (BTree.L 579) (BTree.L 606)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 354) (BTree.L 423)) (BTree.N (BTree.L 420) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 423)) (BTree.N (BTree.L 412) (BTree.L 550)))) (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 423)) (BTree.N (BTree.L 516) (BTree.L 614))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 532) (BTree.L 351))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 396) (BTree.L 582))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 391)) (BTree.N (BTree.L 588) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 462)) (BTree.N (BTree.L 523) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 422)) (BTree.N (BTree.L 580) (BTree.L 478))))))
@[expose] public def qSub12 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 2) (BTree.L 7)) (BTree.N (BTree.L 268) (BTree.L 95))) (BTree.N (BTree.N (BTree.L 228) (BTree.L 199)) (BTree.N (BTree.L 276) (BTree.L 327)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 231)) (BTree.N (BTree.L 452) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 294)) (BTree.N (BTree.L 404) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 92) (BTree.L 207)) (BTree.N (BTree.L 332) (BTree.L 222))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 327)) (BTree.N (BTree.L 516) (BTree.L 518)))) (BTree.N (BTree.N (BTree.N (BTree.L 404) (BTree.L 335)) (BTree.N (BTree.L 540) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 534)) (BTree.N (BTree.L 515) (BTree.L 606)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 258) (BTree.L 351)) (BTree.N (BTree.L 388) (BTree.L 263))) (BTree.N (BTree.N (BTree.L 284) (BTree.L 263)) (BTree.N (BTree.L 348) (BTree.L 287)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 327)) (BTree.N (BTree.L 452) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 390)) (BTree.N (BTree.L 404) (BTree.L 414))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 292) (BTree.L 391)) (BTree.N (BTree.L 468) (BTree.L 422))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 463)) (BTree.N (BTree.L 524) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 532) (BTree.L 582)) (BTree.N (BTree.L 516) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 455)) (BTree.N (BTree.L 516) (BTree.L 479))))))
@[expose] public def qSub13 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 258) (BTree.L 327)) (BTree.N (BTree.L 268) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 260) (BTree.L 327)) (BTree.N (BTree.L 404) (BTree.L 582)))) (BTree.N (BTree.N (BTree.N (BTree.L 324) (BTree.L 263)) (BTree.N (BTree.L 460) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 390)) (BTree.N (BTree.L 580) (BTree.L 487))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 263)) (BTree.N (BTree.L 332) (BTree.L 414))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 327)) (BTree.N (BTree.L 516) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 468) (BTree.L 271)) (BTree.N (BTree.L 532) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 454)) (BTree.N (BTree.L 532) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 513) (BTree.L 670)) (BTree.N (BTree.L 388) (BTree.L 582))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 670)) (BTree.N (BTree.L 404) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 646)) (BTree.N (BTree.L 451) (BTree.L 646))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 455)) (BTree.N (BTree.L 516) (BTree.L 462))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 606)) (BTree.N (BTree.L 460) (BTree.L 455))) (BTree.N (BTree.N (BTree.L 451) (BTree.L 598)) (BTree.N (BTree.L 596) (BTree.L 550)))) (BTree.N (BTree.N (BTree.N (BTree.L 468) (BTree.L 455)) (BTree.N (BTree.L 660) (BTree.L 486))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 390)) (BTree.N (BTree.L 532) (BTree.L 479))))))
@[expose] public def qSub14 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 194) (BTree.L 263)) (BTree.N (BTree.L 324) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 268) (BTree.L 199)) (BTree.N (BTree.L 404) (BTree.L 391)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 415)) (BTree.N (BTree.L 516) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 390)) (BTree.N (BTree.L 452) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 284) (BTree.L 359)) (BTree.N (BTree.L 460) (BTree.L 478))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 327)) (BTree.N (BTree.L 460) (BTree.L 486)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 479)) (BTree.N (BTree.L 516) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 462)) (BTree.N (BTree.L 532) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 322) (BTree.L 327)) (BTree.N (BTree.L 388) (BTree.L 327))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 391)) (BTree.N (BTree.L 476) (BTree.L 287)))) (BTree.N (BTree.N (BTree.N (BTree.L 324) (BTree.L 479)) (BTree.N (BTree.L 452) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 454)) (BTree.N (BTree.L 516) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 391)) (BTree.N (BTree.L 524) (BTree.L 454))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 327)) (BTree.N (BTree.L 540) (BTree.L 414)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 582)) (BTree.N (BTree.L 515) (BTree.L 678))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 455)) (BTree.N (BTree.L 604) (BTree.L 542))))))
@[expose] public def qSub15 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 322) (BTree.L 391)) (BTree.N (BTree.L 388) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 324) (BTree.L 391)) (BTree.N (BTree.L 404) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 324) (BTree.L 391)) (BTree.N (BTree.L 516) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 390)) (BTree.N (BTree.L 451) (BTree.L 654))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 391)) (BTree.N (BTree.L 532) (BTree.L 518))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 327)) (BTree.N (BTree.L 596) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 612) (BTree.L 423)) (BTree.N (BTree.L 652) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 580) (BTree.L 398)) (BTree.N (BTree.L 588) (BTree.L 606)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 577) (BTree.L 662)) (BTree.N (BTree.L 420) (BTree.L 646))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 670)) (BTree.N (BTree.L 476) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 260) (BTree.L 654)) (BTree.N (BTree.L 580) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 407)) (BTree.N (BTree.L 452) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 670)) (BTree.N (BTree.L 460) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 515) (BTree.L 670)) (BTree.N (BTree.L 580) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 516) (BTree.L 455)) (BTree.N (BTree.L 612) (BTree.L 463))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 390)) (BTree.N (BTree.L 668) (BTree.L 542))))))
@[expose] public def qSub16 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 129) (BTree.L 134)) (BTree.N (BTree.L 227) (BTree.L 214))) (BTree.N (BTree.N (BTree.L 228) (BTree.L 198)) (BTree.N (BTree.L 276) (BTree.L 350)))) (BTree.N (BTree.N (BTree.N (BTree.L 147) (BTree.L 294)) (BTree.N (BTree.L 403) (BTree.L 277))) (BTree.N (BTree.N (BTree.L 356) (BTree.L 390)) (BTree.N (BTree.L 339) (BTree.L 486))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 68) (BTree.L 198)) (BTree.N (BTree.L 332) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 324) (BTree.L 327)) (BTree.N (BTree.L 596) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 398)) (BTree.N (BTree.L 483) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 391)) (BTree.N (BTree.L 596) (BTree.L 670)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 289) (BTree.L 358)) (BTree.N (BTree.L 291) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 284) (BTree.L 294)) (BTree.N (BTree.L 348) (BTree.L 286)))) (BTree.N (BTree.N (BTree.N (BTree.L 148) (BTree.L 358)) (BTree.N (BTree.L 404) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 347) (BTree.L 454)) (BTree.N (BTree.L 340) (BTree.L 414))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 486)) (BTree.N (BTree.L 396) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 359)) (BTree.N (BTree.L 460) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 423)) (BTree.N (BTree.L 532) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 526)) (BTree.N (BTree.L 524) (BTree.L 543))))))
@[expose] public def qSub17 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 265) (BTree.L 334)) (BTree.N (BTree.L 292) (BTree.L 334))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 462)) (BTree.N (BTree.L 404) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 211) (BTree.L 462)) (BTree.N (BTree.L 532) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 534)) (BTree.N (BTree.L 468) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 268) (BTree.L 270)) (BTree.N (BTree.L 331) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 335)) (BTree.N (BTree.L 524) (BTree.L 550)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 390)) (BTree.N (BTree.L 484) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 391)) (BTree.N (BTree.L 548) (BTree.L 607)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 290) (BTree.L 343)) (BTree.N (BTree.L 356) (BTree.L 271))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 359)) (BTree.N (BTree.L 404) (BTree.L 462)))) (BTree.N (BTree.N (BTree.N (BTree.L 212) (BTree.L 295)) (BTree.N (BTree.L 468) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 455)) (BTree.N (BTree.L 404) (BTree.L 542))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 335)) (BTree.N (BTree.L 460) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 486)) (BTree.N (BTree.L 524) (BTree.L 455)))) (BTree.N (BTree.N (BTree.N (BTree.L 452) (BTree.L 486)) (BTree.N (BTree.L 516) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 463)) (BTree.N (BTree.L 604) (BTree.L 543))))))
@[expose] public def qSub18 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 66) (BTree.L 71)) (BTree.N (BTree.L 228) (BTree.L 159))) (BTree.N (BTree.N (BTree.L 268) (BTree.L 135)) (BTree.N (BTree.L 340) (BTree.L 287)))) (BTree.N (BTree.N (BTree.N (BTree.L 220) (BTree.L 231)) (BTree.N (BTree.L 412) (BTree.L 350))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 452) (BTree.L 518))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 132) (BTree.L 207)) (BTree.N (BTree.L 396) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 262)) (BTree.N (BTree.L 468) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 468) (BTree.L 335)) (BTree.N (BTree.L 524) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 590)) (BTree.N (BTree.L 467) (BTree.L 646)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 226) (BTree.L 295)) (BTree.N (BTree.L 292) (BTree.L 207))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 231)) (BTree.N (BTree.L 412) (BTree.L 223)))) (BTree.N (BTree.N (BTree.N (BTree.L 204) (BTree.L 295)) (BTree.N (BTree.L 388) (BTree.L 334))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 423)) (BTree.N (BTree.L 452) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 292) (BTree.L 351)) (BTree.N (BTree.L 396) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 422)) (BTree.N (BTree.L 532) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 532) (BTree.L 526)) (BTree.N (BTree.L 548) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 463)) (BTree.N (BTree.L 468) (BTree.L 543))))))
@[expose] public def qSub19 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 202) (BTree.L 271)) (BTree.N (BTree.L 228) (BTree.L 271))) (BTree.N (BTree.N (BTree.L 268) (BTree.L 359)) (BTree.N (BTree.L 404) (BTree.L 550)))) (BTree.N (BTree.N (BTree.N (BTree.L 284) (BTree.L 231)) (BTree.N (BTree.L 484) (BTree.L 358))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 391)) (BTree.N (BTree.L 532) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 332) (BTree.L 207)) (BTree.N (BTree.L 396) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 398)) (BTree.N (BTree.L 460) (BTree.L 487)))) (BTree.N (BTree.N (BTree.N (BTree.L 532) (BTree.L 335)) (BTree.N (BTree.L 532) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 580) (BTree.L 454)) (BTree.N (BTree.L 612) (BTree.L 527)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 481) (BTree.L 614)) (BTree.N (BTree.L 292) (BTree.L 614))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 526)) (BTree.N (BTree.L 476) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 220) (BTree.L 590)) (BTree.N (BTree.L 532) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 411) (BTree.L 590)) (BTree.N (BTree.L 468) (BTree.L 486))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 550)) (BTree.N (BTree.L 395) (BTree.L 598))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 423)) (BTree.N (BTree.L 588) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 468) (BTree.L 423)) (BTree.N (BTree.L 596) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 518)) (BTree.N (BTree.L 596) (BTree.L 543))))))
@[expose] public def qSub20 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 289) (BTree.L 358)) (BTree.N (BTree.L 323) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 292) (BTree.L 422)) (BTree.N (BTree.L 340) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 276) (BTree.L 294)) (BTree.N (BTree.L 468) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 295)) (BTree.N (BTree.L 340) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 148) (BTree.L 358)) (BTree.N (BTree.L 396) (BTree.L 278))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 359)) (BTree.N (BTree.L 404) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 403) (BTree.L 334)) (BTree.N (BTree.L 452) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 518)) (BTree.N (BTree.L 532) (BTree.L 479)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 353) (BTree.L 486)) (BTree.N (BTree.L 387) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 422)) (BTree.N (BTree.L 412) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 340) (BTree.L 358)) (BTree.N (BTree.L 532) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 359)) (BTree.N (BTree.L 468) (BTree.L 351))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 486)) (BTree.N (BTree.L 460) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 359)) (BTree.N (BTree.L 596) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 404) (BTree.L 423)) (BTree.N (BTree.L 580) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 471)) (BTree.N (BTree.L 660) (BTree.L 518))))))
@[expose] public def qSub21 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 329) (BTree.L 398)) (BTree.N (BTree.L 332) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 462)) (BTree.N (BTree.L 404) (BTree.L 463)))) (BTree.N (BTree.N (BTree.N (BTree.L 340) (BTree.L 398)) (BTree.N (BTree.L 467) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 407)) (BTree.N (BTree.L 596) (BTree.L 678))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 340) (BTree.L 398)) (BTree.N (BTree.L 395) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 407)) (BTree.N (BTree.L 524) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 467) (BTree.L 334)) (BTree.N (BTree.L 523) (BTree.L 341))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 518)) (BTree.N (BTree.L 531) (BTree.L 606)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 394) (BTree.L 399)) (BTree.N (BTree.L 396) (BTree.L 463))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 519)) (BTree.N (BTree.L 476) (BTree.L 542)))) (BTree.N (BTree.N (BTree.N (BTree.L 276) (BTree.L 487)) (BTree.N (BTree.L 468) (BTree.L 423))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 646)) (BTree.N (BTree.L 532) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 399)) (BTree.N (BTree.L 524) (BTree.L 335))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 534)) (BTree.N (BTree.L 604) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 468) (BTree.L 486)) (BTree.N (BTree.L 596) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 539) (BTree.L 582)) (BTree.N (BTree.L 532) (BTree.L 518))))))
@[expose] public def qSub22 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 146) (BTree.L 223)) (BTree.N (BTree.L 276) (BTree.L 151))) (BTree.N (BTree.N (BTree.L 292) (BTree.L 215)) (BTree.N (BTree.L 340) (BTree.L 351)))) (BTree.N (BTree.N (BTree.N (BTree.L 212) (BTree.L 351)) (BTree.N (BTree.L 404) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 454)) (BTree.N (BTree.L 404) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 220) (BTree.L 295)) (BTree.N (BTree.L 460) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 460) (BTree.L 422)) (BTree.N (BTree.L 532) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 479)) (BTree.N (BTree.L 516) (BTree.L 542))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 455)) (BTree.N (BTree.L 524) (BTree.L 479)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 274) (BTree.L 279)) (BTree.N (BTree.L 340) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 279)) (BTree.N (BTree.L 412) (BTree.L 287)))) (BTree.N (BTree.N (BTree.N (BTree.L 276) (BTree.L 415)) (BTree.N (BTree.L 540) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 518)) (BTree.N (BTree.L 468) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 343)) (BTree.N (BTree.L 460) (BTree.L 271))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 422)) (BTree.N (BTree.L 524) (BTree.L 350)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 526)) (BTree.N (BTree.L 668) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 475) (BTree.L 726)) (BTree.N (BTree.L 644) (BTree.L 582))))))
@[expose] public def qSub23 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 274) (BTree.L 335)) (BTree.N (BTree.L 276) (BTree.L 335))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 407)) (BTree.N (BTree.L 340) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 276) (BTree.L 351)) (BTree.N (BTree.L 524) (BTree.L 342))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 470)) (BTree.N (BTree.L 403) (BTree.L 662))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 351)) (BTree.N (BTree.L 460) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 580) (BTree.L 462)) (BTree.N (BTree.L 524) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 359)) (BTree.N (BTree.L 540) (BTree.L 414))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 455)) (BTree.N (BTree.L 676) (BTree.L 550)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 529) (BTree.L 590)) (BTree.N (BTree.L 340) (BTree.L 662))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 614)) (BTree.N (BTree.L 412) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 212) (BTree.L 590)) (BTree.N (BTree.L 524) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 407)) (BTree.N (BTree.L 404) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 590)) (BTree.N (BTree.L 459) (BTree.L 606))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 463)) (BTree.N (BTree.L 540) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 423)) (BTree.N (BTree.L 604) (BTree.L 350))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 527)) (BTree.N (BTree.L 588) (BTree.L 478))))))
@[expose] public def qSub24 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 145) (BTree.L 222)) (BTree.N (BTree.L 276) (BTree.L 150))) (BTree.N (BTree.N (BTree.L 292) (BTree.L 198)) (BTree.N (BTree.L 275) (BTree.L 358)))) (BTree.N (BTree.N (BTree.N (BTree.L 283) (BTree.L 414)) (BTree.N (BTree.L 476) (BTree.L 350))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 358)) (BTree.N (BTree.L 468) (BTree.L 350))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 156) (BTree.L 286)) (BTree.N (BTree.L 404) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 327)) (BTree.N (BTree.L 532) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 550)) (BTree.N (BTree.L 484) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 391)) (BTree.N (BTree.L 612) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 353) (BTree.L 406)) (BTree.N (BTree.L 404) (BTree.L 422))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 422)) (BTree.N (BTree.L 347) (BTree.L 286)))) (BTree.N (BTree.N (BTree.N (BTree.L 284) (BTree.L 486)) (BTree.N (BTree.L 475) (BTree.L 422))) (BTree.N (BTree.N (BTree.L 411) (BTree.L 422)) (BTree.N (BTree.L 475) (BTree.L 349))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 486)) (BTree.N (BTree.L 396) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 423)) (BTree.N (BTree.L 540) (BTree.L 606)))) (BTree.N (BTree.N (BTree.N (BTree.L 524) (BTree.L 487)) (BTree.N (BTree.L 604) (BTree.L 582))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 526)) (BTree.N (BTree.L 603) (BTree.L 598))))))
@[expose] public def qSub25 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 329) (BTree.L 414)) (BTree.N (BTree.L 404) (BTree.L 334))) (BTree.N (BTree.N (BTree.L 396) (BTree.L 390)) (BTree.N (BTree.L 404) (BTree.L 399)))) (BTree.N (BTree.N (BTree.N (BTree.L 347) (BTree.L 606)) (BTree.N (BTree.L 540) (BTree.L 606))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 526)) (BTree.N (BTree.L 540) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 398)) (BTree.N (BTree.L 404) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 335)) (BTree.N (BTree.L 532) (BTree.L 551)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 478)) (BTree.N (BTree.L 596) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 391)) (BTree.N (BTree.L 604) (BTree.L 478)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 402) (BTree.L 423)) (BTree.N (BTree.L 404) (BTree.L 455))) (BTree.N (BTree.N (BTree.L 396) (BTree.L 407)) (BTree.N (BTree.L 476) (BTree.L 462)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 479)) (BTree.N (BTree.L 604) (BTree.L 415))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 359)) (BTree.N (BTree.L 604) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 535)) (BTree.N (BTree.L 460) (BTree.L 582))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 550)) (BTree.N (BTree.L 523) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 550)) (BTree.N (BTree.L 652) (BTree.L 527))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 463)) (BTree.N (BTree.L 604) (BTree.L 542))))))
@[expose] public def qSub26 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 130) (BTree.L 199)) (BTree.N (BTree.L 260) (BTree.L 287))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 135)) (BTree.N (BTree.L 324) (BTree.L 327)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 295)) (BTree.N (BTree.L 452) (BTree.L 414))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 295)) (BTree.N (BTree.L 516) (BTree.L 526))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 132) (BTree.L 359)) (BTree.N (BTree.L 460) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 388) (BTree.L 262)) (BTree.N (BTree.L 532) (BTree.L 487)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 335)) (BTree.N (BTree.L 548) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 462)) (BTree.N (BTree.L 548) (BTree.L 543)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 354) (BTree.L 359)) (BTree.N (BTree.L 324) (BTree.L 423))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 423)) (BTree.N (BTree.L 412) (BTree.L 223)))) (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 359)) (BTree.N (BTree.L 476) (BTree.L 454))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 359)) (BTree.N (BTree.L 476) (BTree.L 414))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 471)) (BTree.N (BTree.L 460) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 486)) (BTree.N (BTree.L 604) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 614)) (BTree.N (BTree.L 547) (BTree.L 646))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 463)) (BTree.N (BTree.L 604) (BTree.L 542))))))
@[expose] public def qSub27 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 330) (BTree.L 423)) (BTree.N (BTree.L 420) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 327)) (BTree.N (BTree.L 388) (BTree.L 550)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 399)) (BTree.N (BTree.L 540) (BTree.L 550))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 295)) (BTree.N (BTree.L 596) (BTree.L 415))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 332) (BTree.L 423)) (BTree.N (BTree.L 396) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 398)) (BTree.N (BTree.L 459) (BTree.L 662)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 335)) (BTree.N (BTree.L 580) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 454)) (BTree.N (BTree.L 596) (BTree.L 478)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 545) (BTree.L 614)) (BTree.N (BTree.L 356) (BTree.L 614))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 606)) (BTree.N (BTree.L 476) (BTree.L 399)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 654)) (BTree.N (BTree.L 548) (BTree.L 463))) (BTree.N (BTree.N (BTree.L 475) (BTree.L 590)) (BTree.N (BTree.L 668) (BTree.L 422))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 388) (BTree.L 590)) (BTree.N (BTree.L 468) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 580) (BTree.L 471)) (BTree.N (BTree.L 540) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 548) (BTree.L 487)) (BTree.N (BTree.L 548) (BTree.L 551))) (BTree.N (BTree.N (BTree.L 612) (BTree.L 526)) (BTree.N (BTree.L 612) (BTree.L 478))))))
@[expose] public def qSub28 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 82) (BTree.L 159)) (BTree.N (BTree.L 340) (BTree.L 87))) (BTree.N (BTree.N (BTree.L 228) (BTree.L 279)) (BTree.N (BTree.L 276) (BTree.L 295)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 231)) (BTree.N (BTree.L 540) (BTree.L 279))) (BTree.N (BTree.N (BTree.L 420) (BTree.L 358)) (BTree.N (BTree.L 468) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 84) (BTree.L 351)) (BTree.N (BTree.L 340) (BTree.L 214))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 518)) (BTree.N (BTree.L 468) (BTree.L 479)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 271)) (BTree.N (BTree.L 532) (BTree.L 518))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 455)) (BTree.N (BTree.L 596) (BTree.L 479)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 290) (BTree.L 343)) (BTree.N (BTree.L 452) (BTree.L 359))) (BTree.N (BTree.N (BTree.L 284) (BTree.L 343)) (BTree.N (BTree.L 348) (BTree.L 263)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 295)) (BTree.N (BTree.L 540) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 412) (BTree.L 422)) (BTree.N (BTree.L 476) (BTree.L 350))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 471)) (BTree.N (BTree.L 460) (BTree.L 486))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 518)) (BTree.N (BTree.L 532) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 484) (BTree.L 654)) (BTree.N (BTree.L 580) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 539) (BTree.L 590)) (BTree.N (BTree.L 596) (BTree.L 526))))))
@[expose] public def qSub29 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 266) (BTree.L 351)) (BTree.N (BTree.L 340) (BTree.L 271))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 407)) (BTree.N (BTree.L 340) (BTree.L 582)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 335)) (BTree.N (BTree.L 524) (BTree.L 351))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 462)) (BTree.N (BTree.L 532) (BTree.L 487))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 268) (BTree.L 335)) (BTree.N (BTree.L 468) (BTree.L 406))) (BTree.N (BTree.N (BTree.L 452) (BTree.L 534)) (BTree.N (BTree.L 467) (BTree.L 614)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 271)) (BTree.N (BTree.L 524) (BTree.L 414))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 423)) (BTree.N (BTree.L 644) (BTree.L 542)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 593) (BTree.L 662)) (BTree.N (BTree.L 452) (BTree.L 646))) (BTree.N (BTree.N (BTree.L 332) (BTree.L 646)) (BTree.N (BTree.L 412) (BTree.L 463)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 718)) (BTree.N (BTree.L 539) (BTree.L 646))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 551)) (BTree.N (BTree.L 596) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 356) (BTree.L 598)) (BTree.N (BTree.L 524) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 471)) (BTree.N (BTree.L 524) (BTree.L 415)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 487)) (BTree.N (BTree.L 668) (BTree.L 486))) (BTree.N (BTree.N (BTree.L 540) (BTree.L 487)) (BTree.N (BTree.L 668) (BTree.L 542))))))
@[expose] public def qSub30 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 401) (BTree.L 542)) (BTree.N (BTree.L 324) (BTree.L 470))) (BTree.N (BTree.N (BTree.L 268) (BTree.L 518)) (BTree.N (BTree.L 339) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 478)) (BTree.N (BTree.L 532) (BTree.L 343))) (BTree.N (BTree.N (BTree.L 524) (BTree.L 343)) (BTree.N (BTree.L 532) (BTree.L 542))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 220) (BTree.L 542)) (BTree.N (BTree.L 532) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 532) (BTree.L 407)) (BTree.N (BTree.L 524) (BTree.L 422)))) (BTree.N (BTree.N (BTree.N (BTree.L 475) (BTree.L 534)) (BTree.N (BTree.L 580) (BTree.L 454))) (BTree.N (BTree.N (BTree.L 548) (BTree.L 398)) (BTree.N (BTree.L 596) (BTree.L 479)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 465) (BTree.L 534)) (BTree.N (BTree.L 388) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 582)) (BTree.N (BTree.L 411) (BTree.L 606)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 534)) (BTree.N (BTree.L 540) (BTree.L 407))) (BTree.N (BTree.N (BTree.L 484) (BTree.L 407)) (BTree.N (BTree.L 540) (BTree.L 478))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 292) (BTree.L 534)) (BTree.N (BTree.L 516) (BTree.L 487))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 407)) (BTree.N (BTree.L 604) (BTree.L 350)))) (BTree.N (BTree.N (BTree.N (BTree.L 476) (BTree.L 463)) (BTree.N (BTree.L 516) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 476) (BTree.L 487)) (BTree.N (BTree.L 540) (BTree.L 542))))))
@[expose] public def qSub31 : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 465) (BTree.L 606)) (BTree.N (BTree.L 324) (BTree.L 534))) (BTree.N (BTree.N (BTree.L 268) (BTree.L 534)) (BTree.N (BTree.L 468) (BTree.L 487)))) (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 598)) (BTree.N (BTree.L 524) (BTree.L 391))) (BTree.N (BTree.N (BTree.L 524) (BTree.L 343)) (BTree.N (BTree.L 532) (BTree.L 479))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 412) (BTree.L 598)) (BTree.N (BTree.L 460) (BTree.L 479))) (BTree.N (BTree.N (BTree.L 516) (BTree.L 407)) (BTree.N (BTree.L 460) (BTree.L 463)))) (BTree.N (BTree.N (BTree.N (BTree.L 539) (BTree.L 542)) (BTree.N (BTree.L 588) (BTree.L 478))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 398)) (BTree.N (BTree.L 668) (BTree.L 478)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 402) (BTree.L 543)) (BTree.N (BTree.L 388) (BTree.L 471))) (BTree.N (BTree.N (BTree.L 348) (BTree.L 471)) (BTree.N (BTree.L 540) (BTree.L 598)))) (BTree.N (BTree.N (BTree.N (BTree.L 348) (BTree.L 535)) (BTree.N (BTree.L 596) (BTree.L 734))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 654)) (BTree.N (BTree.L 539) (BTree.L 470))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 420) (BTree.L 479)) (BTree.N (BTree.L 532) (BTree.L 670))) (BTree.N (BTree.N (BTree.L 604) (BTree.L 710)) (BTree.N (BTree.L 539) (BTree.L 478)))) (BTree.N (BTree.N (BTree.N (BTree.L 540) (BTree.L 606)) (BTree.N (BTree.L 587) (BTree.L 542))) (BTree.N (BTree.N (BTree.L 603) (BTree.L 550)) (BTree.N (BTree.L 667) (BTree.L 477))))))
@[expose] public def qDataTree : BTree := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (qSub0) (qSub16)) (BTree.N (qSub8) (qSub24))) (BTree.N (BTree.N (qSub4) (qSub20)) (BTree.N (qSub12) (qSub28)))) (BTree.N (BTree.N (BTree.N (qSub2) (qSub18)) (BTree.N (qSub10) (qSub26))) (BTree.N (BTree.N (qSub6) (qSub22)) (BTree.N (qSub14) (qSub30))))) (BTree.N (BTree.N (BTree.N (BTree.N (qSub1) (qSub17)) (BTree.N (qSub9) (qSub25))) (BTree.N (BTree.N (qSub5) (qSub21)) (BTree.N (qSub13) (qSub29)))) (BTree.N (BTree.N (BTree.N (qSub3) (qSub19)) (BTree.N (qSub11) (qSub27))) (BTree.N (BTree.N (qSub7) (qSub23)) (BTree.N (qSub15) (qSub31)))))

@[expose] public def qOrbChunk : Nat → Nat
  | 0 => 1682925976781698038602490841775980424450304302205620228680
  | 1 => 3586915277363817579334736813261523666344203111122303039195
  | 2 => 3586915277363817579334736813261523623842902232020557121819
  | 3 => 3586915277363817579334736813250382205980258395097088018715
  | 4 => 3586915277363817579248336988385673571178273708622635747555
  | 5 => 3586915277363814748185422937347519853330228373660724512995
  | 6 => 3586723341265349904229448750068204878853929127352126818083
  | 7 => 2800745058322859227007841656416833307924516352981814364380
  | 8 => 3586915277272451426256356525652870007639018450303155583267
  | 9 => 3586915230584347203204174977437106191434893169232603920675
  | 10 => 3574654938892471268199250783025095778312722954387662686499
  | 11 => 2802253615197656105212142825305402627318843759259500558620
  | 12 => 3488835188603981535688634774112686456637720452660418464035
  | 13 => 2802274567285129230166065884947208499202456063842880469220
  | 14 => 2802277186296063327143949921638546911374282208151419898148
  | 15 => 2802277186296063327144095305395988749529085439399227967780
  | 16 => 6166570073486470012770911858352885007380558191108502023605
  | 17 => 6166570073486470012770911858352885007380558191108502023605
  | 18 => 6166570073486470012770911858352885007380558191108502023605
  | 19 => 5490904577945937120066982784736102211438219920869846379950
  | 20 => 6166570073486470012770911858352885007380558191108502023605
  | 21 => 5490904577945934643416298030387918145193152010436904447350
  | 22 => 5490739580247254382423376030869728662735538117335335304630
  | 23 => 5490739580247251904563093728237708515403783726392007458230
  | 24 => 6166570073486470012770911858352885007380558191108502023605
  | 25 => 5490904537653463612501566788943314983542139293823946939830
  | 26 => 5480179728810373028482845290646371128478879844657155502070
  | 27 => 5480179687238773377820105268310155198176187217324061716470
  | 28 => 5394380935725860992537850059864222903801929353456051285950
  | 29 => 5394380883921249012831034261141842684332772553202897514430
  | 30 => 5380372595337463964010027941824651094171575077802990075390
  | 31 => 4595735199135437258476398811409990698213193634214077001655
  | _ => 0
@[expose] public def qOrb (q : Nat) : Nat := (qOrbChunk (q / 64) / (8 ^ (q % 64))) % 8
@[expose] public def qParent (q : Nat) : Nat := (qDataTree.get q / 8) % 8
@[expose] public def qDepth (q : Nat) : Nat := qDataTree.get q / 64

@[expose] public def fiberOrb : Array (Array Nat) := #[
  #[0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[1, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  #[2, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
  #[3, 12, 12, 12, 12, 12, 12, 12, 15, 15, 15, 15, 15, 15, 15, 15],
  #[4, 13, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16],
  #[5, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
  #[6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19],
  #[7, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20]
]

private def fiberWords : Array (Array (Nat × List (Fin 5))) := #[
  #[(0, []), (8, []), (8, [0]), (8, [2]), (8, [4, 0]), (8, [0, 4, 2]), (8, [4, 2]), (8, [2, 0, 4, 2]), (8, [1]), (8, [1, 2]), (8, [0, 1, 2]), (8, [2, 1, 2]), (8, [4, 4, 2]), (8, [1, 2, 1, 2]), (8, [4, 2, 0, 4, 2]), (8, [2, 1, 2, 1, 2])],
  #[(1, []), (9, []), (9, [0]), (9, [2]), (10, []), (10, [0, 4, 0, 2, 0, 1]), (10, [4, 0, 2, 0, 1]), (10, [2, 0, 4, 0, 2, 0, 1]), (10, [1, 0, 4, 0, 1]), (10, [1, 2, 0, 4, 0, 1]), (10, [1, 0, 4, 2, 0, 1]), (10, [2, 1, 2, 0, 4, 0, 1]), (10, [4, 4, 2, 1, 1]), (10, [1, 2, 1, 2, 1, 1]), (10, [0, 1, 2, 1, 2, 1, 1]), (10, [2, 1, 2, 1, 2, 1, 1])],
  #[(2, []), (11, []), (11, [0, 1, 0]), (11, [2, 1, 1, 2, 4, 4]), (11, [4, 4]), (11, [0, 1, 2, 4, 4, 0, 2]), (11, [4, 2, 0, 4]), (11, [4, 2, 4, 2, 4, 4, 2]), (11, [1, 0, 4]), (11, [1, 2, 0, 4]), (11, [0, 4, 2, 4, 4, 0, 2]), (11, [2, 1, 1, 2, 4, 2, 0, 4]), (11, [2, 4, 4, 2]), (11, [1, 2, 4, 2, 4, 4, 2]), (11, [2, 4, 0, 2, 0, 4, 2]), (11, [2, 4, 2, 4, 2, 0, 4, 0, 2])],
  #[(3, []), (12, []), (12, [0]), (12, [2, 3]), (12, [4, 0, 1, 0]), (12, [4, 0, 1, 2, 3]), (12, [4, 2, 1, 0, 3]), (12, [4, 2, 1, 0, 2]), (15, []), (15, [1, 2, 4]), (15, [0, 1, 2, 4]), (15, [2, 3, 1, 2, 4]), (15, [4, 4, 0, 2, 4]), (15, [1, 2, 1, 0, 2, 4]), (15, [0, 1, 2, 1, 0, 2, 4]), (15, [2, 3, 1, 2, 1, 0, 2, 4])],
  #[(4, []), (13, []), (14, []), (14, [0, 2, 3, 0]), (14, [4, 0, 1]), (14, [4, 0, 1, 0, 2, 3, 0]), (14, [4, 2, 3, 1]), (14, [4, 2, 1, 0, 2, 0]), (16, []), (16, [1, 2, 4]), (16, [0, 1, 2, 0, 1, 2, 1]), (16, [2, 1, 2, 1, 3, 4, 4, 2]), (16, [4, 2, 4, 0, 2, 4, 0]), (16, [4, 2, 4, 0, 2, 0, 4, 2, 4]), (16, [4, 2, 0, 3, 4, 3, 0, 2, 4, 0]), (16, [4, 3, 0, 2, 1, 2, 1, 2, 4, 2])],
  #[(5, []), (17, []), (17, [0]), (17, [2, 3]), (17, [4, 0]), (17, [0, 4, 2, 3]), (17, [4, 2, 3]), (17, [2, 0, 4, 2]), (17, [1]), (17, [1, 2, 3]), (17, [0, 1, 2, 3]), (17, [2, 1, 0, 2]), (17, [4, 4, 2, 3]), (17, [1, 2, 1, 0, 2]), (17, [4, 2, 0, 4, 2]), (17, [2, 1, 0, 2, 1, 2, 3])],
  #[(6, []), (18, []), (18, [0]), (18, [2, 3]), (19, []), (19, [0, 4, 0, 2, 3, 0, 1]), (19, [4, 0, 2, 3, 0, 1]), (19, [2, 0, 4, 0, 2, 0, 3, 1]), (19, [1, 0, 4, 0, 1]), (19, [1, 2, 0, 4, 3, 0, 1]), (19, [1, 0, 4, 2, 3, 0, 1]), (19, [1, 2, 0, 4, 2, 0, 1]), (19, [4, 4, 2, 3, 1, 1]), (19, [1, 2, 1, 0, 2, 1, 1]), (19, [4, 4, 2, 1, 0, 2, 0, 1]), (19, [2, 3, 1, 2, 1, 0, 2, 1, 1])],
  #[(7, []), (20, []), (20, [0, 1, 0]), (20, [2, 1, 1, 3, 2, 4, 4, 3]), (20, [4, 4]), (20, [0, 1, 3, 2, 4, 4, 0, 2, 3]), (20, [4, 2, 0, 4, 3]), (20, [4, 3, 0, 2, 4, 2, 4, 4, 2, 3]), (20, [1, 0, 4]), (20, [1, 2, 0, 4, 3]), (20, [3, 0, 4, 2, 4, 4, 0, 2, 3]), (20, [1, 2, 0, 1, 2, 3, 4, 4, 2]), (20, [3, 2, 4, 4, 2, 3]), (20, [3, 1, 2, 4, 2, 4, 4, 2, 3]), (20, [3, 2, 4, 0, 2, 0, 4, 2]), (20, [2, 4, 2, 3, 4, 2, 0, 4, 3, 0, 2])]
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

private def qAllStepOk (t : Nat) : Bool :=
  let v := qDataTree.get t
  let o := qOrb t
  let p := (v / 8) % 8
  let d := v / 64
  let g0 := actQGenFast ⟨0, by decide⟩ t
  let g1 := actQGenFast ⟨1, by decide⟩ t
  let g2 := actQGenFast ⟨2, by decide⟩ t
  let g3 := actQGenFast ⟨3, by decide⟩ t
  let g4 := actQGenFast ⟨4, by decide⟩ t
  let rep := match o with
    | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 64 | 4 => 72 | 5 => 1024 | 6 => 1025 | _ => 1036
  let pNext := match p with
    | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => g4
  Nat.blt o 8 && Nat.blt p 5 &&
    Nat.blt g0 2048 && Nat.beq (qOrb g0) o &&
    Nat.blt g1 2048 && Nat.beq (qOrb g1) o &&
    Nat.blt g2 2048 && Nat.beq (qOrb g2) o &&
    Nat.blt g3 2048 && Nat.beq (qOrb g3) o &&
    Nat.blt g4 2048 && Nat.beq (qOrb g4) o &&
    (Nat.beq t rep || Nat.blt (qDepth pNext) d)

private theorem qAllValid : checkPow2 qAllStepOk 11 0 = true := by decide +kernel

private theorem qStep_sound (q : Fin 2048) :
    let v := qDataTree.get q.val
    let o := qOrb q.val
    let p := (v / 8) % 8
    let d := v / 64
    let g0 := actQGenFast ⟨0, by decide⟩ q.val
    let g1 := actQGenFast ⟨1, by decide⟩ q.val
    let g2 := actQGenFast ⟨2, by decide⟩ q.val
    let g3 := actQGenFast ⟨3, by decide⟩ q.val
    let g4 := actQGenFast ⟨4, by decide⟩ q.val
    let rep := match o with
      | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 64 | 4 => 72 | 5 => 1024 | 6 => 1025 | _ => 1036
    let pNext := match p with
      | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => g4
    o < 8 ∧ p < 5 ∧
      g0 < 2048 ∧ qOrb g0 = o ∧
      g1 < 2048 ∧ qOrb g1 = o ∧
      g2 < 2048 ∧ qOrb g2 = o ∧
      g3 < 2048 ∧ qOrb g3 = o ∧
      g4 < 2048 ∧ qOrb g4 = o ∧
      (q.val = rep ∨ qDepth pNext < d) := by
  have h := checkPow2_sound 11 0 qAllValid q.val (Nat.zero_le _) q.isLt
  unfold qAllStepOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem qOrb_lt8 (q : Fin 2048) : qOrb q.val < 8 :=
  (qStep_sound q).1

private theorem qParent_lt5 (q : Fin 2048) : qParent q.val < 5 :=
  (qStep_sound q).2.1

private theorem actQGenFast_lt2048 (gi : Fin 5) (q : Fin 2048) : actQGenFast gi q.val < 2048 := by
  have h := qStep_sound q
  rcases gi with ⟨gv, hgv⟩
  have hgv' : gv = 0 ∨ gv = 1 ∨ gv = 2 ∨ gv = 3 ∨ gv = 4 := by omega
  rcases hgv' with rfl | rfl | rfl | rfl | rfl
  · exact h.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1

private theorem qOrb_invariant (gi : Fin 5) (q : Fin 2048) :
    qOrb (actQGenFast gi q.val) = qOrb q.val := by
  have h := qStep_sound q
  rcases gi with ⟨gv, hgv⟩
  have hgv' : gv = 0 ∨ gv = 1 ∨ gv = 2 ∨ gv = 3 ∨ gv = 4 := by omega
  rcases hgv' with rfl | rfl | rfl | rfl | rfl
  · exact h.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1

private theorem qDepth_decreases (q : Fin 2048) :
    q.val = qReps[qOrb q.val]! ∨
    qDepth (actQGenFast ⟨qParent q.val, qParent_lt5 q⟩ q.val) < qDepth q.val := by
  have h := qStep_sound q
  have hTail : q.val = (match qOrb q.val with
      | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 64 | 4 => 72 | 5 => 1024 | 6 => 1025 | _ => 1036) ∨
      qDepth (match qParent q.val with
      | 0 => actQGenFast ⟨0, by decide⟩ q.val
      | 1 => actQGenFast ⟨1, by decide⟩ q.val
      | 2 => actQGenFast ⟨2, by decide⟩ q.val
      | 3 => actQGenFast ⟨3, by decide⟩ q.val
      | _ => actQGenFast ⟨4, by decide⟩ q.val) < qDepth q.val := h.2.2.2.2.2.2.2.2.2.2.2.2
  have ho : qOrb q.val < 8 := h.1
  have hp : qParent q.val < 5 := h.2.1
  have hRep : (match qOrb q.val with
      | 0 => 0 | 1 => 1 | 2 => 12 | 3 => 64 | 4 => 72 | 5 => 1024 | 6 => 1025 | _ => 1036) = qReps[qOrb q.val]! := by
    generalize qOrb q.val = o at ho ⊢
    have ho' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7 := by omega
    rcases ho' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hNext : (match qParent q.val with
      | 0 => actQGenFast ⟨0, by decide⟩ q.val
      | 1 => actQGenFast ⟨1, by decide⟩ q.val
      | 2 => actQGenFast ⟨2, by decide⟩ q.val
      | 3 => actQGenFast ⟨3, by decide⟩ q.val
      | _ => actQGenFast ⟨4, by decide⟩ q.val) = actQGenFast ⟨qParent q.val, hp⟩ q.val := by
    generalize qParent q.val = p at hp ⊢
    have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hRep, hNext] at hTail
  exact hTail

private def count8Pow2 : Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0, s =>
    match qOrb s with
    | 0 => (1, 0, 0, 0, 0, 0, 0, 0) | 1 => (0, 1, 0, 0, 0, 0, 0, 0)
    | 2 => (0, 0, 1, 0, 0, 0, 0, 0) | 3 => (0, 0, 0, 1, 0, 0, 0, 0)
    | 4 => (0, 0, 0, 0, 1, 0, 0, 0) | 5 => (0, 0, 0, 0, 0, 1, 0, 0)
    | 6 => (0, 0, 0, 0, 0, 0, 1, 0) | _ => (0, 0, 0, 0, 0, 0, 0, 1)
  | d + 1, s =>
    let a := count8Pow2 d s
    let b := count8Pow2 d (s + 2 ^ d)
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1,
     a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2.1 + b.2.2.2.2.2.1,
     a.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 + b.2.2.2.2.2.2.2)

private def proj8 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
  match i with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1 | 5 => t.2.2.2.2.2.1 | 6 => t.2.2.2.2.2.2.1 | _ => t.2.2.2.2.2.2.2

private theorem countPow2_eq_proj8 (qi : Fin 8) (d s : Nat) (hLt : ∀ t, s ≤ t → t < s + 2 ^ d → qOrb t < 8) :
    countPow2 (fun q => qOrb q == qi.val) d s = proj8 (count8Pow2 d s) qi.val := by
  induction d generalizing s with
  | zero =>
    have ho : qOrb s < 8 := hLt s (Nat.le_refl _) (by omega)
    rcases qi with ⟨qv, hqv⟩
    have hq' : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5 ∨ qv = 6 ∨ qv = 7 := by omega
    have ho' : qOrb s = 0 ∨ qOrb s = 1 ∨ qOrb s = 2 ∨ qOrb s = 3 ∨ qOrb s = 4 ∨ qOrb s = 5 ∨ qOrb s = 6 ∨ qOrb s = 7 := by omega
    unfold countPow2 count8Pow2 proj8
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ho' with h | h | h | h | h | h | h | h <;> simp [h]
  | succ m ih =>
    have hL := ih s (fun t h1 h2 => hLt t h1 (by rw [Nat.pow_succ]; omega))
    have hR := ih (s + 2 ^ m) (fun t h1 h2 => hLt t (by omega) (by rw [Nat.pow_succ]; omega))
    unfold countPow2 count8Pow2
    rw [hL, hR]
    rcases qi with ⟨qv, hqv⟩
    have hq' : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5 ∨ qv = 6 ∨ qv = 7 := by omega
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem qSizes_exact :
    ∀ qi : Fin 8, countPow2 (fun q => qOrb q == qi.val) 11 0 = qSizes[qi.val]! := by
  intro qi
  have h1 := countPow2_eq_proj8 qi 11 0 (fun t _ ht => qOrb_lt8 ⟨t, ht⟩)
  rw [h1]
  have hAll : count8Pow2 11 0 = (1, 35, 28, 120, 840, 16, 560, 448) := rfl
  rw [hAll]
  rcases qi with ⟨qv, hqv⟩
  have hq' : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 ∨ qv = 4 ∨ qv = 5 ∨ qv = 6 ∨ qv = 7 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pqSizes_exact :
    ∀ oid : Fin 21,
      let (_, qr, sz) := pqReps21[oid.val]!
      let qi := qOrb qr
      qSizes[qi]! * (List.finRange 16).countP (fun p => fiberOrb[qi]![p.val]! == oid.val) = sz := by decide +kernel

private theorem pqSizes_sum_32768 :
    ((List.finRange 21).map (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 32768 := by decide

private def pqInvs21 : Array (Nat × Bool × (Nat × Nat)) := #[
  (0, true, (0, 0)), (1, true, (0, 0)), (2, true, (0, 0)), (3, true, (0, 0)),
  (4, true, (0, 0)), (5, true, (0, 0)), (6, true, (0, 0)), (7, true, (0, 0)),
  (0, false, (64, 64)), (1, false, (64, 64)), (1, false, (40, 40)), (2, false, (40, 40)),
  (3, false, (40, 64)), (4, false, (40, 64)), (4, false, (40, 40)), (3, false, (22, 22)),
  (4, false, (22, 22)), (5, false, (22, 64)), (6, false, (22, 64)), (6, false, (22, 40)),
  (7, false, (22, 40))
]

private theorem pqInvs21_eq :
    ∀ i : Fin 21, agl42Inv (pqReps21[i.val]!).1 (pqReps21[i.val]!).2.1 = pqInvs21[i.val]! := by decide +kernel

private theorem all_21_invariants_distinct :
    ∀ (i j : Fin 21), i ≠ j →
      agl42Inv (pqReps21[i.val]!).1 (pqReps21[i.val]!).2.1 ≠
      agl42Inv (pqReps21[j.val]!).1 (pqReps21[j.val]!).2.1 := by
  intro i j hij
  rw [pqInvs21_eq i, pqInvs21_eq j]
  have hDiff : ∀ a b : Fin 21, a ≠ b → pqInvs21[a.val]! ≠ pqInvs21[b.val]! := by decide
  exact hDiff i j hij

private theorem aglGen_bijective :
    ∀ gi : Fin 5, ∀ x : Fin 16, applyAff (aglGen gi) x.val < 16 ∧
      ∀ y : Fin 16, applyAff (aglGen gi) x.val = applyAff (aglGen gi) y.val → x = y := by decide

private def applyWordFast (ws : List (Fin 5)) (p q : Nat) : Nat × Nat :=
  match ws with
  | [] => (p, q)
  | gi :: rest => applyWordFast rest (actP (aglGen gi) p) (actQGenFast gi q)

private theorem aglEquiv_of_applyWordFast (ws : List (Fin 5)) (p : Nat) (q : Fin 2048) :
    AglEquiv (p, q.val) (applyWordFast ws p q.val) := by
  induction ws generalizing p q with
  | nil => exact AglEquiv.refl _
  | cons gi rest ih =>
    have hQLt : actQGenFast gi q.val < 2048 := actQGenFast_lt2048 gi q
    have hStep := ih (actP (aglGen gi) p) ⟨actQGenFast gi q.val, hQLt⟩
    apply AglEquiv.step gi
    rw [actQGenFast_eq gi q]
    exact hStep

private theorem fiberWords_valid :
    ∀ (qi : Fin 8) (p : Fin 16),
      let (oid, ws) := fiberWords[qi.val]![p.val]!
      oid < 21 ∧
      applyWordFast ws p.val (qReps[qi.val]!) = ((pqReps21[oid]!).1, (pqReps21[oid]!).2.1) := by decide +kernel

public theorem q_reaches_rep (p : Fin 16) (q : Fin 2048) :
    ∃ p' : Fin 16, AglEquiv (p.val, q.val) (p'.val, qReps[qOrb q.val]!) := by
  have hGen : ∀ (d : Nat) (p : Fin 16) (q : Fin 2048), qDepth q.val ≤ d →
      ∃ p' : Fin 16, AglEquiv (p.val, q.val) (p'.val, qReps[qOrb q.val]!) := by
    intro d
    induction d with
    | zero =>
      intro p q hd
      have h0 : q.val = qReps[qOrb q.val]! := by
        rcases qDepth_decreases q with hEq | hLt
        · exact hEq
        · omega
      exact ⟨p, by rw [← h0]; exact AglEquiv.refl _⟩
    | succ d ih =>
      intro p q hd
      rcases qDepth_decreases q with hEq | hLt
      · exact ⟨p, by rw [← hEq]; exact AglEquiv.refl _⟩
      · let gi : Fin 5 := ⟨qParent q.val, qParent_lt5 q⟩
        have hQLt : actQGenFast gi q.val < 2048 := actQGenFast_lt2048 gi q
        have hPLt : actP (aglGen gi) p.val < 16 := by
          have h : ∀ (g : Fin 5) (t : Fin 16), actP (aglGen g) t.val < 16 := by decide
          exact h gi p
        let q' : Fin 2048 := ⟨actQGenFast gi q.val, hQLt⟩
        let p' : Fin 16 := ⟨actP (aglGen gi) p.val, hPLt⟩
        have hStep : qDepth q'.val ≤ d := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hd)
        obtain ⟨pFin, hFin⟩ := ih p' q' hStep
        have hOrbSame : qOrb q'.val = qOrb q.val := qOrb_invariant gi q
        rw [hOrbSame] at hFin
        refine ⟨pFin, AglEquiv.step gi ?_⟩
        rw [actQGenFast_eq gi q]
        exact hFin
  exact hGen (qDepth q.val) p q (Nat.le_refl _)

/-- **Theorem T5a (`agl42_21_orbit_collapse`)**:
Bijectivity of all 5 affine generators `aglGen 0..4` on `Fin 16`, direct `AglEquiv` reachability
of all `32,768` encoded `(p, q)` pairs to the 21 listed representatives `pqReps21`, distinct
`agl42Inv` labels on those 21 pairs, and table-size arithmetic summing to `32,768`. -/
public theorem t5a_agl42_21_orbit_collapse :
    (∀ gi : Fin 5, ∀ x : Fin 16, applyAff (aglGen gi) x.val < 16 ∧
      ∀ y : Fin 16, applyAff (aglGen gi) x.val = applyAff (aglGen gi) y.val → x = y) ∧
    (∀ qi : Fin 8, countPow2 (fun q => qOrb q == qi.val) 11 0 = qSizes[qi.val]!) ∧
    (∀ (p : Fin 16) (q : Fin 2048),
      ∃ oid : Fin 21,
        AglEquiv (p.val, q.val) ((pqReps21[oid.val]!).1, (pqReps21[oid.val]!).2.1)) ∧
    (∀ i j : Fin 21, i ≠ j →
      agl42Inv (pqReps21[i.val]!).1 (pqReps21[i.val]!).2.1 ≠
      agl42Inv (pqReps21[j.val]!).1 (pqReps21[j.val]!).2.1) ∧
    (∀ oid : Fin 21,
      let (_, qr, sz) := pqReps21[oid.val]!
      let qi := qOrb qr
      qSizes[qi]! * (List.finRange 16).countP (fun p => fiberOrb[qi]![p.val]! == oid.val) = sz) ∧
    (((List.finRange 21).map (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 32768) := by
  refine ⟨aglGen_bijective, qSizes_exact, ?_, all_21_invariants_distinct, pqSizes_exact, pqSizes_sum_32768⟩
  intro p q
  obtain ⟨p', hReach⟩ := q_reaches_rep p q
  let qi : Fin 8 := ⟨qOrb q.val, qOrb_lt8 q⟩
  have hFw := fiberWords_valid qi p'
  have hQRepLt : qReps[qi.val]! < 2048 := by
    have hAll : ∀ i : Fin 8, qReps[i.val]! < 2048 := by decide
    exact hAll qi
  generalize hEntry : fiberWords[qi.val]![p'.val]! = entry at hFw
  rcases entry with ⟨oid, ws⟩
  have hWordEq : AglEquiv (p'.val, qReps[qi.val]!) ((pqReps21[oid]!).1, (pqReps21[oid]!).2.1) := by
    rw [← hFw.2]
    exact aglEquiv_of_applyWordFast ws p'.val ⟨qReps[qi.val]!, hQRepLt⟩
  exact ⟨⟨oid, hFw.1⟩, AglEquiv.trans hReach hWordEq⟩

/-! ### Part 2: Explicit Derivative-Rank-14 Checks on 7 Listed Quartic Representative Inputs -/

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

private def combDerivMaskFrom (dms : Array Nat) (sel : Nat) : Nat :=
  combMaskAux (fun j => dms[j - 1]!) sel 15 0

private theorem combDerivMask_eq_from (p q sel : Nat) :
    combDerivMask p q sel =
      combDerivMaskFrom #[
        cocycleDerivMask p q 1, cocycleDerivMask p q 2, cocycleDerivMask p q 3,
        cocycleDerivMask p q 4, cocycleDerivMask p q 5, cocycleDerivMask p q 6,
        cocycleDerivMask p q 7, cocycleDerivMask p q 8, cocycleDerivMask p q 9,
        cocycleDerivMask p q 10, cocycleDerivMask p q 11, cocycleDerivMask p q 12,
        cocycleDerivMask p q 13, cocycleDerivMask p q 14, cocycleDerivMask p q 15
      ] sel := by
  let f := cocycleDerivMask p q
  let dms : Array Nat := #[f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15]
  have hAt : ∀ k : Nat, k < 15 → dms[k]! = f (k + 1) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
               k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hGo : ∀ (k : Nat), k ≤ 15 → ∀ (acc : Nat),
      combMaskAux f sel k acc = combMaskAux (fun j => dms[j - 1]!) sel k acc := by
    intro k; induction k with
    | zero => intro _ acc; rfl
    | succ j ih =>
      intro hj acc
      change combMaskAux f sel j (if (sel / (2 ^ j)) % 2 = 1 then acc ^^^ (f (j + 1)) else acc) =
        combMaskAux (fun j => dms[j - 1]!) sel j (if (sel / (2 ^ j)) % 2 = 1 then acc ^^^ (dms[j + 1 - 1]!) else acc)
      have hSub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      rw [hSub, hAt j (Nat.lt_of_succ_le hj)]
      exact ih (Nat.le_of_succ_le hj) _
  exact hGo 15 (Nat.le_refl 15) 0

/-- **Theorem T5b (`quartic_universal_full_rank_14`)**:
Table-size sum `16,384` for the 7 listed quartic entries plus explicit even-weight and
14-row right-inverse derivative-rank-14 checks on those 7 explicit representative inputs. -/
public theorem t5b_quartic_universal_full_rank_14 :
    (((List.finRange 21).filter (fun oid => (pqReps21[oid.val]!).2.1 ≥ 1024)).map
      (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 16384 ∧
    (∀ idx : Fin 7,
      let (p, q, masks) := quarticInvCerts[idx.val]!
      (∀ a : Fin 15,
        let m := cocycleDerivMask p q (a.val + 1)
        ((List.finRange 15).countP (fun (b : Fin 15) => (m / (2 ^ b.val)) % 2 == 1)) % 2 = 0) ∧
      (∀ c : Fin 14,
        combDerivMask p q (masks[c.val]!) = (2 ^ c.val) ^^^ (2 ^ 14))) := by
  refine ⟨by decide, ?_⟩
  intro idx
  refine ⟨by revert idx; decide, ?_⟩
  intro c
  rw [combDerivMask_eq_from]
  have hCheck : ∀ (i : Fin 7),
      let (p, q, masks) := quarticInvCerts[i.val]!
      let dms := #[
        cocycleDerivMask p q 1, cocycleDerivMask p q 2, cocycleDerivMask p q 3,
        cocycleDerivMask p q 4, cocycleDerivMask p q 5, cocycleDerivMask p q 6,
        cocycleDerivMask p q 7, cocycleDerivMask p q 8, cocycleDerivMask p q 9,
        cocycleDerivMask p q 10, cocycleDerivMask p q 11, cocycleDerivMask p q 12,
        cocycleDerivMask p q 13, cocycleDerivMask p q 14, cocycleDerivMask p q 15
      ]
      ∀ j : Fin 14, combDerivMaskFrom dms (masks[j.val]!) = (2 ^ j.val) ^^^ (2 ^ 14) := by decide +kernel
  exact hCheck idx c

/-! ### Part 3: Universal Binary Hyperplane Lemma (Arbitrary `n`) -/

@[expose] public def innerBool {n : Nat} (u v : Fin n → Bool) : Bool :=
  Fin.foldl n (fun acc i => xor acc (u i && v i)) false

@[expose] public def xorVec {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

@[expose] public def basisBool {n : Nat} (i0 : Fin n) : Fin n → Bool :=
  fun i => decide (i = i0)

private theorem innerBool_xor_right {n : Nat} (a u v : Fin n → Bool) :
    innerBool a (xorVec u v) = xor (innerBool a u) (innerBool a v) := by
  unfold innerBool xorVec
  have hGen : ∀ (k : Nat) (hk : k ≤ n) (init1 init2 : Bool),
      Fin.foldl k (fun acc (i : Fin k) => xor acc (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ &&
        xor (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))) (xor init1 init2) =
      xor (Fin.foldl k (fun acc (i : Fin k) => xor acc (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) init1)
          (Fin.foldl k (fun acc (i : Fin k) => xor acc (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) init2) := by
    intro k; induction k with
    | zero => intro _ init1 init2; rfl
    | succ m ih =>
      intro hm init1 init2
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm) init1 init2]
      generalize Fin.foldl m _ init1 = s1; generalize Fin.foldl m _ init2 = s2
      cases s1 <;> cases s2 <;> cases a ⟨m, hm⟩ <;> cases u ⟨m, hm⟩ <;> cases v ⟨m, hm⟩ <;> rfl
  exact hGen n (Nat.le_refl n) false false

private theorem innerBool_basis {n : Nat} (a : Fin n → Bool) (i0 : Fin n) :
    innerBool a (basisBool i0) = a i0 := by
  unfold innerBool basisBool
  have hGen : ∀ (k : Nat) (hk : k ≤ n) (init : Bool),
      Fin.foldl k (fun acc (i : Fin k) => xor acc (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && decide (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = i0))) init =
      if i0.val < k then xor init (a i0) else init := by
    intro k; induction k with
    | zero => intro _ init; simp
    | succ m ih =>
      intro hm init
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm) init]
      by_cases hlt : i0.val < m
      · have hlt1 : i0.val < m + 1 := Nat.lt_succ_of_lt hlt
        have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have hv : m = i0.val := congrArg Fin.val h; omega
        simp [hlt, hlt1, hne]
      · by_cases heq : i0.val = m
        · have hlt1 : i0.val < m + 1 := by omega
          have hi : (⟨m, hm⟩ : Fin n) = i0 := Fin.ext heq.symm
          simp [hlt, hlt1, hi]
        · have hlt1 : ¬ (i0.val < m + 1) := by omega
          have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have hv : m = i0.val := congrArg Fin.val h; omega
          simp [hlt, hlt1, hne]
  have hFull := hGen n (Nat.le_refl n) false
  simp only [i0.isLt, ↓reduceIte, Bool.false_xor] at hFull
  exact hFull

/-- **Theorem T5c (`rank2_stabilizer_hyperplane`)**:
Formalized auxiliary binary linear-algebra lemma for ANY `n : Nat` and ANY two binary vectors
`u₁, u₂` differing at `i₀` (kernel closure under XOR and coset swap under coordinate flip). -/
public theorem t5c_rank2_stabilizer_hyperplane {n : Nat}
    (u1 u2 : Fin n → Bool) (i0 : Fin n) (hNe : u1 i0 ≠ u2 i0) :
    let d := xorVec u1 u2
    let phi : (Fin n → Bool) → (Fin n → Bool) := fun v => xorVec v (basisBool i0)
    (innerBool d (fun _ => false) = false) ∧
    (∀ v w, innerBool d v = false → innerBool d w = false → innerBool d (xorVec v w) = false) ∧
    (∀ v, phi (phi v) = v) ∧
    (∀ v, innerBool d (phi v) = !(innerBool d v)) := by
  intro d phi
  have hdi0 : d i0 = true := by
    dsimp only [d, xorVec]
    cases h1 : u1 i0 <;> cases h2 : u2 i0 <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold innerBool
    have hZ : ∀ (k : Nat) (hk : k ≤ n), Fin.foldl k (fun acc (i : Fin k) => xor acc (d ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ && false)) false = false := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; rw [Fin.foldl_succ_last]
        have hFn : (fun acc (i : Fin m) => xor acc (d ⟨(i.castSucc).val, Nat.lt_of_lt_of_le (i.castSucc).isLt hm⟩ && false)) =
            (fun acc (i : Fin m) => xor acc (d ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩ && false)) := rfl
        rw [hFn, ih (Nat.le_of_succ_le hm)]; simp [Bool.and_false]
    exact hZ n (Nat.le_refl n)
  · intro v w hv hw; rw [innerBool_xor_right, hv, hw]; rfl
  · intro v; funext i; dsimp only [phi, xorVec]; cases v i <;> cases basisBool i0 i <;> rfl
  · intro v; dsimp only [phi]; rw [innerBool_xor_right, innerBool_basis, hdi0]; cases innerBool d v <;> rfl

/-! ### Part 4: Independent `E₆` `Sp(6, 𝔽₂)` Non-GSC Irreducibility Certificate -/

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

private def e6CycInv : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0],
  #[1, 11, 49, 18, 28, 21],
  #[43, 1, 7, 60, 40, 54],
  #[51, 50, 12, 58, 44, 49],
  #[22, 24, 1, 33, 62, 10],
  #[39, 60, 38, 63, 42, 17],
  #[40, 28, 29, 10, 12, 9],
  #[54, 21, 34, 41, 9, 57],
  #[4, 44, 31, 1, 57, 29],
  #[46, 38, 41, 47, 13, 62],
  #[29, 20, 37, 21, 33, 15],
  #[7, 49, 5, 55, 29, 34],
  #[13, 54, 16, 17, 30, 50],
  #[15, 32, 59, 53, 38, 24],
  #[58, 40, 3, 42, 11, 30],
  #[55, 30, 19, 59, 21, 44],
  #[6, 58, 52, 37, 1, 55],
  #[25, 56, 58, 20, 24, 18],
  #[38, 55, 23, 45, 54, 4],
  #[49, 36, 39, 30, 20, 27],
  #[21, 5, 27, 23, 26, 53],
  #[60, 18, 55, 15, 10, 41],
  #[23, 19, 48, 51, 34, 31],
  #[48, 47, 22, 12, 8, 14],
  #[12, 61, 33, 3, 2, 39],
  #[34, 27, 8, 44, 15, 25],
  #[47, 45, 24, 61, 17, 43],
  #[18, 52, 30, 32, 7, 23],
  #[27, 46, 17, 48, 32, 56],
  #[52, 3, 9, 13, 49, 19],
  #[62, 4, 28, 43, 50, 3],
  #[26, 37, 32, 34, 60, 45],
  #[45, 59, 51, 25, 41, 1],
  #[61, 25, 6, 29, 22, 60],
  #[17, 41, 4, 22, 35, 40],
  #[33, 6, 18, 26, 43, 38],
  #[2, 22, 43, 36, 56, 42],
  #[57, 53, 25, 28, 47, 33],
  #[5, 39, 46, 19, 37, 8],
  #[19, 63, 47, 50, 27, 2],
  #[24, 51, 11, 6, 4, 7],
  #[28, 31, 20, 7, 61, 26],
  #[14, 43, 10, 39, 58, 13],
  #[35, 16, 57, 62, 19, 12],
  #[59, 35, 50, 56, 23, 11],
  #[41, 23, 44, 24, 16, 28],
  #[20, 14, 42, 5, 6, 32],
  #[44, 48, 2, 11, 53, 20],
  #[8, 17, 62, 2, 59, 58],
  #[9, 26, 15, 16, 39, 47],
  #[36, 33, 60, 9, 14, 46],
  #[56, 62, 40, 14, 51, 52],
  #[3, 29, 26, 54, 36, 63],
  #[37, 42, 13, 27, 18, 59],
  #[10, 7, 21, 38, 3, 16],
  #[42, 10, 54, 46, 52, 35],
  #[63, 15, 45, 57, 46, 22],
  #[53, 8, 56, 31, 45, 6],
  #[32, 13, 35, 8, 55, 51],
  #[30, 9, 63, 35, 5, 48],
  #[50, 57, 61, 40, 48, 36],
  #[11, 12, 36, 52, 31, 5],
  #[31, 2, 14, 49, 25, 37],
  #[16, 34, 53, 4, 63, 61]
]

@[expose] public def polyMulGo (p q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun j ih acc => ih (if (q / (2 ^ j)) % 2 = 1 then acc ^^^ (p * (2 ^ j)) else acc))

@[expose] public def polyMulF2 (p q : Nat) : Nat :=
  polyMulGo p q 7 0

private def polyMulBit (p q t : Nat) : Nat → Bool
  | 0 => false
  | j + 1 =>
    let term := if Nat.beq ((q / (2 ^ j)) % 2) 1 && Nat.ble j t then Nat.beq ((p / (2 ^ (t - j))) % 2) 1 else false
    xor (polyMulBit p q t j) term

private theorem testBit_mul_two_pow (p j t : Nat) :
    (p * 2 ^ j).testBit t = if j ≤ t then ((p / 2 ^ (t - j)) % 2 == 1) else false := by
  rw [testBit_eq_decide_mod2]
  by_cases h : j ≤ t
  · simp only [h, ↓reduceIte]
    have hPow : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' h]
    have hDiv : (p * 2 ^ j) / (2 ^ j * 2 ^ (t - j)) = p / 2 ^ (t - j) := by
      rw [Nat.mul_comm p (2 ^ j), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos j)]
    rw [hPow, hDiv]
    cases hEq : ((p / 2 ^ (t - j)) % 2 == 1)
    · have : (p / 2 ^ (t - j)) % 2 ≠ 1 := by simpa using hEq
      simp [this]
    · have : (p / 2 ^ (t - j)) % 2 = 1 := by simpa using hEq
      simp [this]
  · simp only [h, ↓reduceIte]
    have hGt : t < j := Nat.lt_of_not_ge h
    have hPow : 2 ^ j = 2 ^ t * (2 * 2 ^ (j - t - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hDiv : (p * 2 ^ j) / 2 ^ t = p * (2 * 2 ^ (j - t - 1)) := by
      rw [hPow, ← Nat.mul_assoc, Nat.mul_comm p (2 ^ t), Nat.mul_assoc,
          Nat.mul_div_right _ (Nat.two_pow_pos t)]
    rw [hDiv]
    have hEven : (p * (2 * 2 ^ (j - t - 1))) % 2 = 0 := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    simp [hEven]

private theorem polyMulGo_testBit (p q t : Nat) :
    ∀ k acc, (polyMulGo p q k acc).testBit t = xor (acc.testBit t) (polyMulBit p q t k) := by
  intro k; induction k with
  | zero => intro acc; change acc.testBit t = xor (acc.testBit t) false; simp
  | succ j ih =>
    intro acc
    change (polyMulGo p q j (if (q / (2 ^ j)) % 2 = 1 then acc ^^^ (p * (2 ^ j)) else acc)).testBit t =
      xor (acc.testBit t) (polyMulBit p q t (j + 1))
    unfold polyMulBit; dsimp only
    rw [ih]
    by_cases hq : (q / 2 ^ j) % 2 = 1
    · have hqT : Nat.beq ((q / 2 ^ j) % 2) 1 = true := Nat.beq_eq.mpr hq
      have hTerm : (if (Nat.beq ((q / 2 ^ j) % 2) 1 && Nat.ble j t) = true then Nat.beq ((p / 2 ^ (t - j)) % 2) 1 else false) =
          (if j ≤ t then ((p / 2 ^ (t - j)) % 2 == 1) else false) := by
        rw [hqT, Bool.true_and]
        by_cases hle : j ≤ t
        · simp only [hle, Nat.ble_eq.mpr hle, ↓reduceIte]; rfl
        · have hble : Nat.ble j t = false := by
            cases hb : Nat.ble j t; rfl; exact absurd (Nat.ble_eq.mp hb) hle
          simp only [hle, hble, Bool.false_eq_true, ↓reduceIte]
      rw [hTerm]
      simp only [hq, ↓reduceIte, Nat.testBit_xor, testBit_mul_two_pow]
      cases acc.testBit t <;> cases polyMulBit p q t j <;>
        cases (if j ≤ t then (p / 2 ^ (t - j)) % 2 == 1 else false) <;> rfl
    · have hqF : Nat.beq ((q / 2 ^ j) % 2) 1 = false := by
        cases hb : Nat.beq ((q / 2 ^ j) % 2) 1; rfl; exact absurd (Nat.beq_eq.mp hb) hq
      simp only [hq, ↓reduceIte, hqF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

private theorem polyMulF2_testBit (p q t : Nat) :
    (polyMulF2 p q).testBit t = polyMulBit p q t 7 := by
  unfold polyMulF2
  rw [polyMulGo_testBit]
  simp

private def polyNe73Witness (a b : Nat) : Bool :=
  (polyMulBit a b 0 7 != true) ||
  (polyMulBit a b 6 7 != true) ||
  (polyMulBit a b 7 7 != false) ||
  (polyMulBit a b 8 7 != false) ||
  (polyMulBit a b 9 7 != false) ||
  (polyMulBit a b 10 7 != false) ||
  (polyMulBit a b 1 7 != false) ||
  (polyMulBit a b 2 7 != false) ||
  (polyMulBit a b 3 7 != true) ||
  (polyMulBit a b 4 7 != false) ||
  (polyMulBit a b 5 7 != false)

private theorem polyNe73_of_witness (a b : Nat) (hw : polyNe73Witness a b = true) :
    polyMulF2 a b ≠ 73 := by
  intro hEq
  have hBit : ∀ t, polyMulBit a b t 7 = (73 : Nat).testBit t := by
    intro t; rw [← polyMulF2_testBit, hEq]
  unfold polyNe73Witness at hw
  rw [hBit 0, hBit 6, hBit 7, hBit 8, hBit 9, hBit 10, hBit 1, hBit 2, hBit 3, hBit 4, hBit 5] at hw
  revert hw; decide

private theorem matVec6_mem_subspace (L : Nat → Prop) (hL0 : L 0)
    (hLXor : ∀ x y, L x → L y → L (x ^^^ y))
    (v0 v1 v2 v3 v4 v5 : Nat)
    (h0 : L v0) (h1 : L v1) (h2 : L v2) (h3 : L v3) (h4 : L v4) (h5 : L v5) (c : Nat) :
    L (matVec6 #[v0, v1, v2, v3, v4, v5] c) := by
  have hStep : ∀ (a b : Nat) (cond : Prop) [Decidable cond], L a → L b → L (if cond then a ^^^ b else a) := by
    intro a b cond _ ha hb; split; exact hLXor a b ha hb; exact ha
  unfold matVec6
  have r0 : L (if c % 2 = 1 then (#[v0, v1, v2, v3, v4, v5])[0]! else 0) := by
    split; exact h0; exact hL0
  have r1 := hStep _ _ ((c / 2) % 2 = 1) r0 h1
  have r2 := hStep _ _ ((c / 4) % 2 = 1) r1 h2
  have r3 := hStep _ _ ((c / 8) % 2 = 1) r2 h3
  have r4 := hStep _ _ ((c / 16) % 2 = 1) r3 h4
  exact hStep _ _ ((c / 32) % 2 = 1) r4 h5

private theorem matVec6_xor (cols : Array Nat) (x y : Nat) :
    matVec6 cols (x ^^^ y) = matVec6 cols x ^^^ matVec6 cols y := by
  have hStep : ∀ (a b : Nat) (p : Prop) [Decidable p], (if p then a ^^^ b else a) = a ^^^ (if p then b else 0) := by
    intro a b p _; split <;> simp [Nat.xor_zero]
  have hBit : ∀ (u v c : Nat), u < 2 → v < 2 →
      (if (u + v) % 2 = 1 then c else 0) = (if u = 1 then c else 0) ^^^ (if v = 1 then c else 0) := by
    intro u v c hu hv
    have hu' : u = 0 ∨ u = 1 := by omega
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [Nat.xor_zero, Nat.zero_xor, Nat.xor_self]
  have hSwap : ∀ a b c d : Nat, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
    intro a b c d; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]; cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
  have hLift : ∀ p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 : Nat,
      ((((((p0 ^^^ q0) ^^^ (p1 ^^^ q1)) ^^^ (p2 ^^^ q2)) ^^^ (p3 ^^^ q3)) ^^^ (p4 ^^^ q4)) ^^^ (p5 ^^^ q5)) =
      (((((p0 ^^^ p1) ^^^ p2) ^^^ p3) ^^^ p4) ^^^ p5) ^^^ (((((q0 ^^^ q1) ^^^ q2) ^^^ q3) ^^^ q4) ^^^ q5) := by
    intro p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5
    rw [hSwap p0 q0 p1 q1,
        hSwap (p0 ^^^ p1) (q0 ^^^ q1) p2 q2,
        hSwap ((p0 ^^^ p1) ^^^ p2) ((q0 ^^^ q1) ^^^ q2) p3 q3,
        hSwap (((p0 ^^^ p1) ^^^ p2) ^^^ p3) (((q0 ^^^ q1) ^^^ q2) ^^^ q3) p4 q4,
        hSwap ((((p0 ^^^ p1) ^^^ p2) ^^^ p3) ^^^ p4) ((((q0 ^^^ q1) ^^^ q2) ^^^ q3) ^^^ q4) p5 q5]
  have h0 : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by simpa using xor_bit_mod2 x y 0
  have h1 : ((x ^^^ y) / 2) % 2 = ((x / 2) % 2 + (y / 2) % 2) % 2 := by simpa using xor_bit_mod2 x y 1
  have h2 : ((x ^^^ y) / 4) % 2 = ((x / 4) % 2 + (y / 4) % 2) % 2 := by simpa using xor_bit_mod2 x y 2
  have h3 : ((x ^^^ y) / 8) % 2 = ((x / 8) % 2 + (y / 8) % 2) % 2 := by simpa using xor_bit_mod2 x y 3
  have h4 : ((x ^^^ y) / 16) % 2 = ((x / 16) % 2 + (y / 16) % 2) % 2 := by simpa using xor_bit_mod2 x y 4
  have h5 : ((x ^^^ y) / 32) % 2 = ((x / 32) % 2 + (y / 32) % 2) % 2 := by simpa using xor_bit_mod2 x y 5
  unfold matVec6; dsimp only
  simp only [hStep, h0, h1, h2, h3, h4, h5]
  rw [hBit (x%2) (y%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hBit ((x/2)%2) ((y/2)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hBit ((x/4)%2) ((y/4)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hBit ((x/8)%2) ((y/8)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hBit ((x/16)%2) ((y/16)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      hBit ((x/32)%2) ((y/32)%2) _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  rw [hLift]

private theorem poly_irred_73 :
    ∀ p q : Fin 64, 2 ≤ p.val → 2 ≤ q.val → polyMulF2 p.val q.val ≠ 73 := by
  intro p q hp hq
  have hCheck : checkPow2 (fun a =>
      if Nat.blt a 2 then true
      else checkPow2 (fun b => if Nat.blt b 2 then true else polyNe73Witness a b) 6 0) 6 0 = true := by decide +kernel
  have h1 := checkPow2_sound 6 0 hCheck p.val (Nat.zero_le _) p.isLt
  have hp' : Nat.blt p.val 2 = false := by
    cases hb : Nat.blt p.val 2
    · rfl
    · have : p.val < 2 := Nat.blt_eq.mp hb; omega
  simp only [hp', Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := checkPow2_sound 6 0 h1 q.val (Nat.zero_le _) q.isLt
  have hq' : Nat.blt q.val 2 = false := by
    cases hb : Nat.blt q.val 2
    · rfl
    · have : q.val < 2 := Nat.blt_eq.mp hb; omega
  simp only [hq', Bool.false_eq_true, ↓reduceIte] at h2
  exact polyNe73_of_witness p.val q.val h2

/-- **Theorem T5d (`e6_sp6_f2_irreducibility`)**:
Independent machine-checked `E₆` `Sp(6, 𝔽₂)` irreducibility certificate:
`e6A, e6B ∈ Sp(6, 𝔽₂)`, `ord(e6B) = 12`, `M = A B²` satisfies `M⁶ + M³ + I = 0` with `z⁶ + z³ + 1`
irreducible over `𝔽₂`, and NO proper nonzero subspace of `𝔽₂⁶` (hence 0 of 135 Lagrangians)
is jointly invariant under `e6A` and `e6B`. -/
public theorem t5d_e6_sp6_f2_irreducibility :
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
      ∀ w : Fin 64, L w.val) := by
  refine ⟨by decide, by decide, by decide, ⟨by decide, poly_irred_73⟩, ?_⟩
  intro L hL0 hLXor hLA hLB ⟨v, hvNe, hvL⟩ w
  have hLM : ∀ x, L x → L (matVec6 e6M x) := by
    intro x hx
    have hGen64 : ∀ y : Nat, matVec6 e6M y = matVec6 e6A (matVec6 e6B (matVec6 e6B y)) := by
      intro y
      have hMod : ∀ (C : Array Nat) (z : Nat), matVec6 C z = matVec6 C (z % 64) := by
        intro C z
        have hBitMod : ∀ (d : Nat), d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 →
            (z / d) % 2 = ((z % 64) / d) % 2 := by
          intro d hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        unfold matVec6
        rw [show z % 2 = (z % 64) % 2 by omega,
            hBitMod 2 (Or.inr (Or.inl rfl)),
            hBitMod 4 (Or.inr (Or.inr (Or.inl rfl))),
            hBitMod 8 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            hBitMod 16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
            hBitMod 32 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
      rw [hMod e6M y, hMod e6B y]
      have h6 : ∀ t : Fin 64, matVec6 e6M t.val = matVec6 e6A (matVec6 e6B (matVec6 e6B t.val)) := by
        intro t
        have hCheck : checkPow2 (fun z => decide (matVec6 e6M z = matVec6 e6A (matVec6 e6B (matVec6 e6B z)))) 6 0 = true := by decide
        exact of_decide_eq_true (checkPow2_sound 6 0 hCheck t.val (Nat.zero_le _) t.isLt)
      exact h6 ⟨y % 64, Nat.mod_lt _ (by decide)⟩
    rw [hGen64 x]; exact hLA _ (hLB _ (hLB _ hx))
  let v0 := v.val
  let v1 := matVec6 e6M v0
  let v2 := matVec6 e6M v1
  let v3 := matVec6 e6M v2
  let v4 := matVec6 e6M v3
  let v5 := matVec6 e6M v4
  have hv1 : L v1 := hLM v0 hvL
  have hv2 : L v2 := hLM v1 hv1
  have hv3 : L v3 := hLM v2 hv2
  have hv4 : L v4 := hLM v3 hv3
  have hv5 : L v5 := hLM v4 hv4
  let c := matVec6 e6CycInv[v.val]! w.val
  have hRecon : matVec6 #[v0, v1, v2, v3, v4, v5] c = w.val := by
    have hBasis : ∀ k : Fin 6, matVec6 #[v0, v1, v2, v3, v4, v5] (matVec6 e6CycInv[v.val]! (2 ^ k.val)) = 2 ^ k.val := by
      intro k
      have hCheck : checkPow2 (fun u =>
          if u = 0 then true
          else
            let u1 := matVec6 e6M u
            let u2 := matVec6 e6M u1
            let u3 := matVec6 e6M u2
            let u4 := matVec6 e6M u3
            let u5 := matVec6 e6M u4
            checkPow2 (fun j => if j < 6 then decide (matVec6 #[u, u1, u2, u3, u4, u5] (matVec6 e6CycInv[u]! (2 ^ j)) = 2 ^ j) else true) 3 0) 6 0 = true := by decide +kernel
      have hU := checkPow2_sound 6 0 hCheck v.val (Nat.zero_le _) v.isLt
      simp only [hvNe, ↓reduceIte] at hU
      have hJ := checkPow2_sound 3 0 hU k.val (Nat.zero_le _) (by have := k.isLt; omega)
      simp only [k.isLt, ↓reduceIte] at hJ
      exact of_decide_eq_true hJ
    have hZero : matVec6 #[v0, v1, v2, v3, v4, v5] (matVec6 e6CycInv[v.val]! 0) = 0 := by
      have h0 : matVec6 e6CycInv[v.val]! 0 = 0 := by unfold matVec6; simp
      rw [h0]; unfold matVec6; simp
    let bVal := fun k : Nat => if (w.val / (2 ^ k)) % 2 = 1 then 2 ^ k else 0
    have hDecomp : w.val = (((((bVal 0 ^^^ bVal 1) ^^^ bVal 2) ^^^ bVal 3) ^^^ bVal 4) ^^^ bVal 5) := by
      have hw := w.isLt
      apply Nat.eq_of_testBit_eq; intro i
      repeat rw [Nat.testBit_xor]
      have hbv : ∀ k : Nat, k < 6 → Nat.testBit (bVal k) i = if i = k then decide ((w.val / 2^k) % 2 = 1) else false := by
        intro k _; dsimp only [bVal]
        by_cases hb : (w.val / 2^k) % 2 = 1
        · simp only [hb, ↓reduceIte, decide_true]; rw [Nat.testBit_two_pow]; by_cases hik : i = k
          · subst hik; simp
          · simp [hik, Ne.symm hik]
        · simp only [hb, ↓reduceIte, decide_false]; by_cases hik : i = k <;> simp [hik]
      rw [hbv 0 (by decide), hbv 1 (by decide), hbv 2 (by decide), hbv 3 (by decide), hbv 4 (by decide), hbv 5 (by decide)]
      by_cases hi : i < 6
      · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [testBit_eq_decide_mod2]
      · have hge : 64 ≤ 2 ^ i := calc 64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
        simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte, Bool.xor_false]
        simp [testBit_eq_decide_mod2, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hw hge)]
    have hB : ∀ k : Fin 6, matVec6 #[v0, v1, v2, v3, v4, v5] (matVec6 e6CycInv[v.val]! (bVal k.val)) = bVal k.val := by
      intro k; dsimp only [bVal]; split
      · exact hBasis k
      · exact hZero
    dsimp only [c]
    conv => lhs; rw [hDecomp]
    repeat rw [matVec6_xor]
    rw [hB ⟨0, by decide⟩, hB ⟨1, by decide⟩, hB ⟨2, by decide⟩, hB ⟨3, by decide⟩, hB ⟨4, by decide⟩, hB ⟨5, by decide⟩]
    exact hDecomp.symm
  rw [← hRecon]
  exact matVec6_mem_subspace L hL0 hLXor v0 v1 v2 v3 v4 v5 hvL hv1 hv2 hv3 hv4 hv5 c

end SchurClifford.Pillar5

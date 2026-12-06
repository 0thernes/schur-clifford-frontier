module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford

/-!
# Formal Challenge Specification (`T1a`–`T5d`, Non-Vacuity & Adversarial Refutations)

Human-readable theorem contract (253 lines, < 15 KiB — well within the Palomar 1,000-line / 100 KiB limit) for independent 6-kernel
verification (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`,
`con-ron`) via `lean/comparator.json` (`lake comparator --config comparator.json --paranoid`).
All sorry-free proofs live in `Solution.lean`, `PalomarSolution.lean`, and `SchurClifford.*`.
-/

namespace SchurClifford.Challenge

open SchurClifford
open SchurClifford.Pillar1
open SchurClifford.Pillar2
open SchurClifford.Pillar3
open SchurClifford.Pillar4
open SchurClifford.Pillar5

@[expose] public section

/-- **T1a**: Conditional first-block coordinate-basis Schur saturation of HGP codes over any `CField`
(assuming `H1` has no zero column and `ker H2` has full coordinate support). -/
def T1a_HGPBlock1Saturation : Prop :=
  ∀ {F : Type} [CField F] {r1 n1 r2 n2 : Nat}
    (H1 : Fin r1 → Fin n1 → F) (H2 : Fin r2 → Fin n2 → F),
    (∀ i1 : Fin n1, ∃ d1 : Fin r1, H1 d1 i1 ≠ rZero) →
    (∀ j2 : Fin n2, ∃ k : Fin n2 → F, inKer H2 k ∧ k j2 ≠ rZero) →
    ∀ (i1 : Fin n1) (j2 : Fin n2),
      InSchurProd (hgpInDual H1 H2) (hgpInDual H1 H2) (basisVec (idxBlock1 i1 j2))

/-- **T1b**: Conditional full both-block Schur saturation of HGP codes over any `CField`
(additionally assuming `H2` has full row rank). -/
def T1b_HGPFullSaturation : Prop :=
  ∀ {F : Type} [CField F] {r1 n1 r2 n2 : Nat}
    (H1 : Fin r1 → Fin n1 → F) (H2 : Fin r2 → Fin n2 → F),
    (∀ i1 : Fin n1, ∃ d1 : Fin r1, H1 d1 i1 ≠ rZero) →
    (∀ j2 : Fin n2, ∃ k : Fin n2 → F, inKer H2 k ∧ k j2 ≠ rZero) →
    (∀ t : Fin r2, ∃ y : Fin n2 → F,
      ∀ t' : Fin r2, finSum (fun c2 : Fin n2 => rMul (y c2) (H2 t' c2)) = if t' = t then rOne else rZero) →
    ∀ w : Fin (n1 * n2 + r1 * r2) → F,
      InSchurProd (hgpInDual H1 H2) (hgpInDual H1 H2) w

/-- **T1c**: Concrete HGP `[[13, 1, 3]]₅` is fully Schur-saturated. -/
def T1c_HGPRep3Saturated : Prop :=
  ∀ w : Fin (3 * 3 + 2 * 2) → Fin 5,
    InSchurProd (hgpInDual H_rep3 H_rep3) (hgpInDual H_rep3 H_rep3) w

/-- **T1d**: Sharpness — dropping any of the three hypotheses of T1b breaks saturation. -/
def T1d_HGPSharpness : Prop :=
  (¬ ∀ z : Fin (3 * 3 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_zcol H_rep3) (hgpInDual H_zcol H_rep3) z) ∧
  (¬ ∀ z : Fin (3 * 3 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_rep3 H_dup) (hgpInDual H_rep3 H_dup) z) ∧
  (¬ ∀ z : Fin (2 * 2 + 2 * 2) → Fin 5,
      InSchurProd (hgpInDual H_id2 H_id2) (hgpInDual H_id2 H_id2) z)

/-- **T2a**: Universal Schur-defect automatic strict CSS promotion for any degree `d ≥ 1`. -/
def T2a_SchurDefectAutoCSS : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    (∀ {x}, CX.mem x → D.mem x) →
    ∀ {d : Nat}, 1 ≤ d → ∀ {α : Fin n → R}, InSchurDefect CX D d α →
    StrictCSSPreserving CX D (localPowerPhase α d)

/-- **T2b**: Universal cubic Schur-defect additive-degree->2 criterion (`6 * F(r) ≠ 0 → ¬ IsDegLe2`). -/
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

/-- **T2c**: Concrete separation examples: logically trivial defect on `[[4,1,2]]₅` vs. additive-degree->2 defect on `RS [[10,1,3]]₁₁`. -/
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

/-- **T3a**: Universal `𝔽₈` Frobenius–Schur additive-degree-2 ceiling (requiring full `C_X` support and `D * D^(2) = 𝔽₈ⁿ`). -/
def T3a_GF8FrobeniusCeiling : Prop :=
  ∀ {n : Nat} {CX D : Subspace GF8 n},
    (∀ j : Fin n, ∃ c : Fin n → GF8, CX.mem c ∧ c j ≠ rZero) →
    (∀ w : Fin n → GF8, InSchurProd D.mem (frob2Img D.mem) w) →
    ∀ α : Fin n → Fin 8 → GF8,
      StrictCSSPreserving CX D (localPolyPhase8 α) →
      (∀ j : Fin n, α j ⟨7, lt_7_8⟩ = rZero) ∧
      IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α)

/-- **T3b**: Refutation #1 (`[[12,4,2]]₈`) — classical Schur saturation fails to enforce `IsDegLe2` over `𝔽₈`. -/
def T3b_GF8Refutation1 : Prop :=
  (∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem f8_12_D.mem w) ∧
  (¬ ∀ w : Fin 12 → GF8, InSchurProd f8_12_D.mem (frob2Img f8_12_D.mem) w) ∧
  StrictCSSPreserving f8_12_CX f8_12_D (localPowerPhase (fun _ => rOne) 7) ∧
  ¬ IsDegLe2 (R := GF8)
      (⟨vZero, f8_12_D.zero_mem⟩ : { x : Fin 12 → GF8 // f8_12_D.mem x })
      (fun a b => ⟨vAdd a.val b.val, f8_12_D.add_mem a.property b.property⟩)
      (fun a => localPowerPhase (fun _ => rOne) 7 a.val)

/-- **T3c**: Reverse separation on cyclic-7 over `𝔽₈` (full `C_X` support, Frobenius-saturated, classically unsaturated, `IsDegLe2`). -/
def T3c_GF8ReverseSep : Prop :=
  (¬ ∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem f8_cyc7_D.mem w) ∧
  (∀ w : Fin 7 → GF8, InSchurProd f8_cyc7_D.mem (frob2Img f8_cyc7_D.mem) w) ∧
  (∀ α : Fin 7 → Fin 8 → GF8,
    StrictCSSPreserving f8_cyc7_CX f8_cyc7_D (localPolyPhase8 α) →
    IsDegLe2 (R := GF8) vZero vAdd (localPolyPhase8 α))

/-- **T3d**: Universal `𝔽₉` disjunction additive-degree-2 ceiling (requiring full `C_X` support and `D*D = 𝔽₉ⁿ ∨ D*D^(3) = 𝔽₉ⁿ`) and two-way separation. -/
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

/-- **T4a**: Conditional 2-local cubic CSS preservation & witness-gated `¬ IsDegLe2` theorem. -/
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

/-- **T4b**: Conditional 2-local quartic CSS preservation & witness-gated `¬ IsDegLe3` theorem (`Q_unif²`). -/
def T4b_UniversalLevel4Escape : Prop :=
  ∀ {R : Type} [CRing R] {n : Nat} {CX D : Subspace R n},
    StrictCSSPreserving CX D (unifQuad (R := R)) →
    StrictCSSPreserving CX D (twoLocalQuartic (R := R)) ∧
    (∀ u, D.mem u → rNatMul 24 (twoLocalQuartic u) ≠ rZero →
      ¬ IsDegLe3 (R := R)
          (⟨vZero, D.zero_mem⟩ : { x : Fin n → R // D.mem x })
          (fun a b => ⟨vAdd a.val b.val, D.add_mem a.property b.property⟩)
          (fun a => twoLocalQuartic a.val))

/-- **T4a-Q3***: Concrete verified 56/56 linear-factor mode selection & `¬ IsDegLe2`/`¬ IsDegLe3` escape on `Q₃* = [[64,56,2]]₅`. -/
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

/-- **T4c**: Coordinatewise trilinear forms vanishing on `C_X × D × D` (under full `C_X` support + Schur-square saturation) have zero weights, and strictly preserving weighted-square phases on `Q₃* = [[64,56,2]]₅` are uniform. -/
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

/-- **T4d**: Sharp contrast — `HGP [[13,1,3]]₅` exhibits complete 2-local cubic rigidity (`dim Q₃^(2) = 0`). -/
def T4d_HGP13Rigidity : Prop :=
  ∀ (a : Fin 13 → Fin 5) (b : Fin 13 → Fin 13 → Fin 5),
    StrictCSSPreserving hgp13_CX hgp13_D (twoLocalCubic a b) →
    ∀ r : Fin 13 → Fin 5, hgp13_D.mem r → twoLocalCubic a b r = rZero

/-- **T5a**: Bijectivity of all 5 affine generators `aglGen`, direct `AglEquiv` reduction of all `32,768` encoded `(p, q)` pairs to the 21 listed representatives `pqReps21`, distinct `agl42Inv` values, and table-size checks summing to `32,768`. -/
def T5a_AGL42Collapse21 : Prop :=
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
  (((List.finRange 21).map (fun oid => (pqReps21[oid.val]!).2.2)).foldl (· + ·) 0 = 32768)

/-- **T5b**: Explicit derivative-rank-14 right-inverse checks on the 7 listed quartic representative inputs (plus table sum `16,384`). -/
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

/-- **T5c**: Formalized auxiliary arbitrary-`n` binary linear-algebra hyperplane lemma (kernel closure and involutive coordinate flip). -/
def T5c_Rank2Hyperplane : Prop :=
  ∀ {n : Nat} (u1 u2 : Fin n → Bool) (i0 : Fin n), u1 i0 ≠ u2 i0 →
    let d := xorVec u1 u2
    let phi : (Fin n → Bool) → (Fin n → Bool) := fun v => xorVec v (basisBool i0)
    (innerBool d (fun _ => false) = false) ∧
    (∀ v w, innerBool d v = false → innerBool d w = false → innerBool d (xorVec v w) = false) ∧
    (∀ v, phi (phi v) = v) ∧
    (∀ v, innerBool d (phi v) = !(innerBool d v))

/-- **T5d**: Independent `E₆` `Sp(6, 𝔽₂)` irreducibility certificate (0 of 135 Lagrangians invariant). -/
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

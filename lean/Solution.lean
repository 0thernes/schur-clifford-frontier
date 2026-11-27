module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import SchurClifford

/-!
# Sorry-Free Solution Module (`SchurClifford` v1.0.0)

Zero-`sorry`, zero-`native_decide`, zero-Mathlib Lean 4.35.0 proofs discharging all
20 headline theorems across Pillars I–V declared in `Challenge.lean`.
-/

namespace SchurClifford.Solution

open SchurClifford.Challenge

public theorem t1a_hgp_block1_saturation : T1a_HGPBlock1Saturation :=
  fun H1 H2 h1 h2 => SchurClifford.Pillar1.t1a_hgp_block1_basis_saturation H1 H2 h1 h2

public theorem t1b_hgp_full_saturation : T1b_HGPFullSaturation :=
  fun H1 H2 h1 h2 h3 => SchurClifford.Pillar1.t1b_hgp_full_schur_saturation H1 H2 h1 h2 h3

public theorem t1c_hgp_rep3_saturated : T1c_HGPRep3Saturated :=
  SchurClifford.Pillar1.t1c_hgp_rep3_13_1_3_saturated

public theorem t1d_hgp_sharpness : T1d_HGPSharpness :=
  SchurClifford.Pillar1.t1d_hgp_sharpness_obstructions

public theorem t2a_schur_defect_auto_css : T2a_SchurDefectAutoCSS := by
  intro R _ n CX D hCSS d hd α hα
  exact SchurClifford.Pillar2.t2a_schur_defect_auto_css_promotion hCSS hd hα

public theorem t2b_cubic_defect_nonclifford : T2b_CubicDefectNonClifford := by
  intro R _ n CX D hCSS α hα r hr hNT
  exact SchurClifford.Pillar2.t2b_cubic_defect_logical_nonclifford hCSS hα hr hNT

public theorem t2c_defect_separation : T2c_DefectSeparation :=
  SchurClifford.Pillar2.t2c_defect_trivial_vs_nontrivial_separation

public theorem t3a_gf8_frobenius_ceiling : T3a_GF8FrobeniusCeiling :=
  fun hSupp hFrob α hPres => SchurClifford.Pillar3.t3a_gf8_frobenius_schur_ceiling hSupp hFrob α hPres

public theorem t3b_gf8_refutation1 : T3b_GF8Refutation1 :=
  SchurClifford.Pillar3.t3b_gf8_classical_saturated_nonclifford_refutation

public theorem t3c_gf8_reverse_sep : T3c_GF8ReverseSep :=
  SchurClifford.Pillar3.t3c_gf8_reverse_separation_cyc7

public theorem t3d_gf9_disjunction_ceiling : T3d_GF9DisjunctionCeiling :=
  SchurClifford.Pillar3.t3d_gf9_disjunction_ceiling_and_separation

public theorem t4a_universal_2local_escape : T4a_Universal2LocalEscape := by
  intro R _ n CX D hQ χ hChi
  exact SchurClifford.Pillar4.t4a_universal_2local_level3_escape_and_addressability hQ hChi

public theorem t4b_universal_level4_escape : T4b_UniversalLevel4Escape :=
  fun hQ => SchurClifford.Pillar4.t4b_universal_2local_level4_escape hQ

public theorem t4a_q3_star_56_modes_escape : T4a_Q3Star56ModesEscape :=
  SchurClifford.Pillar4.t4a_q3_star_all_56_modes_escape

public theorem t4c_1local_and_3copy_nogo : T4c_1LocalAnd3CopyNoGo :=
  SchurClifford.Pillar4.t4c_1local_addressability_and_3copy_ccz_nogo

public theorem t4d_hgp13_rigidity : T4d_HGP13Rigidity :=
  fun a b hPres => SchurClifford.Pillar4.t4d_hgp13_2local_cubic_rigidity a b hPres

public theorem t5a_agl42_collapse_21 : T5a_AGL42Collapse21 :=
  SchurClifford.Pillar5.t5a_agl42_21_orbit_collapse

public theorem t5b_quartic_full_rank_14 : T5b_QuarticFullRank14 :=
  SchurClifford.Pillar5.t5b_quartic_universal_full_rank_14

public theorem t5c_rank2_hyperplane : T5c_Rank2Hyperplane :=
  fun u1 u2 i0 hNe => SchurClifford.Pillar5.t5c_rank2_stabilizer_hyperplane u1 u2 i0 hNe

public theorem t5d_e6_irreducibility : T5d_E6Irreducibility :=
  SchurClifford.Pillar5.t5d_e6_sp6_f2_irreducibility

end SchurClifford.Solution

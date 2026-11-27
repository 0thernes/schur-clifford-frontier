module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Comparator Verified Solution (`SchurClifford` v1.0.0)

Zero-`sorry`, zero-`native_decide`, zero-Mathlib implementation of every theorem declared
in `lean/PalomarChallenge.lean`.
-/

namespace SchurClifford.Palomar

open SchurClifford.Challenge

public theorem t1a_hgp_block1_saturation : T1a_HGPBlock1Saturation :=
  SchurClifford.Solution.t1a_hgp_block1_saturation

public theorem t1b_hgp_full_saturation : T1b_HGPFullSaturation :=
  SchurClifford.Solution.t1b_hgp_full_saturation

public theorem t1c_hgp_rep3_saturated : T1c_HGPRep3Saturated :=
  SchurClifford.Solution.t1c_hgp_rep3_saturated

public theorem t1d_hgp_sharpness : T1d_HGPSharpness :=
  SchurClifford.Solution.t1d_hgp_sharpness

public theorem t2a_schur_defect_auto_css : T2a_SchurDefectAutoCSS :=
  SchurClifford.Solution.t2a_schur_defect_auto_css

public theorem t2b_cubic_defect_nonclifford : T2b_CubicDefectNonClifford :=
  SchurClifford.Solution.t2b_cubic_defect_nonclifford

public theorem t2c_defect_separation : T2c_DefectSeparation :=
  SchurClifford.Solution.t2c_defect_separation

public theorem t3a_gf8_frobenius_ceiling : T3a_GF8FrobeniusCeiling :=
  SchurClifford.Solution.t3a_gf8_frobenius_ceiling

public theorem t3b_gf8_refutation1 : T3b_GF8Refutation1 :=
  SchurClifford.Solution.t3b_gf8_refutation1

public theorem t3c_gf8_reverse_sep : T3c_GF8ReverseSep :=
  SchurClifford.Solution.t3c_gf8_reverse_sep

public theorem t3d_gf9_disjunction_ceiling : T3d_GF9DisjunctionCeiling :=
  SchurClifford.Solution.t3d_gf9_disjunction_ceiling

public theorem t4a_universal_2local_escape : T4a_Universal2LocalEscape :=
  SchurClifford.Solution.t4a_universal_2local_escape

public theorem t4b_universal_level4_escape : T4b_UniversalLevel4Escape :=
  SchurClifford.Solution.t4b_universal_level4_escape

public theorem t4a_q3_star_56_modes_escape : T4a_Q3Star56ModesEscape :=
  SchurClifford.Solution.t4a_q3_star_56_modes_escape

public theorem t4c_1local_and_3copy_nogo : T4c_1LocalAnd3CopyNoGo :=
  SchurClifford.Solution.t4c_1local_and_3copy_nogo

public theorem t4d_hgp13_rigidity : T4d_HGP13Rigidity :=
  SchurClifford.Solution.t4d_hgp13_rigidity

public theorem t5a_agl42_collapse_21 : T5a_AGL42Collapse21 :=
  SchurClifford.Solution.t5a_agl42_collapse_21

public theorem t5b_quartic_full_rank_14 : T5b_QuarticFullRank14 :=
  SchurClifford.Solution.t5b_quartic_full_rank_14

public theorem t5c_rank2_hyperplane : T5c_Rank2Hyperplane :=
  SchurClifford.Solution.t5c_rank2_hyperplane

public theorem t5d_e6_irreducibility : T5d_E6Irreducibility :=
  SchurClifford.Solution.t5d_e6_irreducibility

end SchurClifford.Palomar

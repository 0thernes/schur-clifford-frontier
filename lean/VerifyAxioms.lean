module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SchurClifford
public import PalomarSolution

-- Exhaustive #print axioms audit across all 20 headline theorems + 7 non-vacuity witnesses + 6 adversarial refutations (33 audited targets).
#print axioms SchurClifford.Palomar.t1a_hgp_block1_saturation
#print axioms SchurClifford.Palomar.t1b_hgp_full_saturation
#print axioms SchurClifford.Palomar.t1c_hgp_rep3_saturated
#print axioms SchurClifford.Palomar.t1d_hgp_sharpness
#print axioms SchurClifford.Palomar.t2a_schur_defect_auto_css
#print axioms SchurClifford.Palomar.t2b_cubic_defect_nonclifford
#print axioms SchurClifford.Palomar.t2c_defect_separation
#print axioms SchurClifford.Palomar.t3a_gf8_frobenius_ceiling
#print axioms SchurClifford.Palomar.t3b_gf8_refutation1
#print axioms SchurClifford.Palomar.t3c_gf8_reverse_sep
#print axioms SchurClifford.Palomar.t3d_gf9_disjunction_ceiling
#print axioms SchurClifford.Palomar.t4a_universal_2local_escape
#print axioms SchurClifford.Palomar.t4b_universal_level4_escape
#print axioms SchurClifford.Palomar.t4a_q3_star_56_modes_escape
#print axioms SchurClifford.Palomar.t4c_1local_and_3copy_nogo
#print axioms SchurClifford.Palomar.t4d_hgp13_rigidity
#print axioms SchurClifford.Palomar.t5a_agl42_collapse_21
#print axioms SchurClifford.Palomar.t5b_quartic_full_rank_14
#print axioms SchurClifford.Palomar.t5c_rank2_hyperplane
#print axioms SchurClifford.Palomar.t5d_e6_irreducibility
#print axioms SchurClifford.NonVacuity.nv_pillar1_hgp_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar2_defect_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar3_gf8_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar3_gf9_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar4_2local_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar4_3copy_nogo_hypotheses_inhabited
#print axioms SchurClifford.NonVacuity.nv_pillar5_rank2_hypotheses_inhabited
#print axioms SchurClifford.AdversarialTests.adv_hgp_false_variant_refuted
#print axioms SchurClifford.AdversarialTests.adv_defect_false_variant_refuted
#print axioms SchurClifford.AdversarialTests.adv_gf8_naive_classical_ceiling_refuted
#print axioms SchurClifford.AdversarialTests.adv_q3_1local_addressability_refuted
#print axioms SchurClifford.AdversarialTests.adv_2local_nonorth_chi_refuted
#print axioms SchurClifford.AdversarialTests.adv_e6_lagrangian_invariance_refuted

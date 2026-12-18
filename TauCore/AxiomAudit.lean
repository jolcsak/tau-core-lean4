module

public import TauCore

/-!
# Axiom Purity Audit for Tau Core Core Formalization (`v0.4.0`)

Executing `lake env lean TauCore/AxiomAudit.lean` prints the exact axiom
dependencies of the 77 substantive Core Formalization theorems across
Pillars 1–10 (excluding elementary AM–GM, rank–nullity, quadratic, and
scalar-arithmetic helper lemmas that remain compiled as auxiliary lemmas
in the library modules). `scripts/verify_axioms_and_sorry.py` verifies zero
`sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and strict
confinement to Lean 4's standard foundational axioms
`{propext, Classical.choice, Quot.sound}`.
-/

-- Pillar 1 (6 Core theorems)
#print axioms TauCore.Pillar1.d4Roots_length
#print axioms TauCore.Pillar1.d4Roots_nodup
#print axioms TauCore.Pillar1.d4Roots_second_order_isotropy
#print axioms TauCore.Pillar1.d4Roots_fourth_order_isotropy
#print axioms TauCore.Pillar1.z4_fourth_order_anisotropic
#print axioms TauCore.Pillar1.d4_no_axis_hyperplane_crossing

-- Pillar 2 (6 Core theorems)
#print axioms TauCore.Pillar2.covariant_edge_duality_identity
#print axioms TauCore.Pillar2.covariant_edge_laplacian_upper_bound
#print axioms TauCore.Pillar2.C_nyq_at_w_star
#print axioms TauCore.Pillar2.C_nyq_eq_four_iff
#print axioms TauCore.Pillar2.C_nyq_le_four_on_Icc
#print axioms TauCore.Pillar2.octahedral_quadratic_well

-- Pillar 3 (2 Core theorems)
#print axioms TauCore.Pillar3.cuscuton_spin0_cancellation_iff
#print axioms TauCore.Pillar3.cuscuton_detuned_hadamard_instability

-- Pillar 4 (4 Core theorems)
#print axioms TauCore.Pillar4.finrank_gPS_inter_u5
#print axioms TauCore.Pillar4.finrank_gPS_inter_su5
#print axioms TauCore.Pillar4.SigmaDW_mem_gPS
#print axioms TauCore.Pillar4.dw_splits_doublets_and_triplets

-- Pillar 5 (4 Core theorems)
#print axioms TauCore.Pillar5.bmv_256_det_rhoTB_factorization
#print axioms TauCore.Pillar5.bmv_ppt_threshold_iff
#print axioms TauCore.Pillar5.bmv_w2_strictly_suboptimal
#print axioms TauCore.Pillar5.k4_luders_bloch_contraction

-- Pillar 6 (11 Core theorems)
#print axioms TauCore.Pillar6.connes_DF_hermitian
#print axioms TauCore.Pillar6.connes_KO6_J_sq
#print axioms TauCore.Pillar6.connes_KO6_JD_comm
#print axioms TauCore.Pillar6.connes_KO6_Jgamma_anticomm
#print axioms TauCore.Pillar6.connes_gamma_D_anticomm
#print axioms TauCore.Pillar6.connes_PS_comm_gamma
#print axioms TauCore.Pillar6.connes_order_zero_PS
#print axioms TauCore.Pillar6.connes_order_one_SM_holds
#print axioms TauCore.Pillar6.connes_order_one_kills_leptoquarks
#print axioms TauCore.Pillar6.connes_majorana_quadratic_elimination
#print axioms TauCore.Pillar6.connes_yukawa_nonuniqueness_no_go

-- Pillar 7 (14 Core theorems)
#print axioms TauCore.Pillar7.lorentzian_M14_invertible
#print axioms TauCore.Pillar7.lorentzian_E8_D4_U_isom_D12_U
#print axioms TauCore.Pillar7.gram_even_symmetric_invariants
#print axioms TauCore.Pillar7.gram_E8_det_one
#print axioms TauCore.Pillar7.gram_D4_det_four
#print axioms TauCore.Pillar7.gram_D12B_det_four
#print axioms TauCore.Pillar7.lorentzian_M14_det_one
#print axioms TauCore.Pillar7.binary_tetrahedral_card
#print axioms TauCore.Pillar7.binary_tetrahedral_closure_and_unit_norm
#print axioms TauCore.Pillar7.binary_tetrahedral_associative
#print axioms TauCore.Pillar7.binary_tetrahedral_center_card_two
#print axioms TauCore.Pillar7.binary_tetrahedral_order_histogram
#print axioms TauCore.Pillar7.d4_incident_triangles_96
#print axioms TauCore.Pillar7.d4_y_junction_120deg_32

-- Pillar 8 (10 Core theorems)
#print axioms TauCore.Pillar8.cell16_cochain_nilpotency
#print axioms TauCore.Pillar8.cell16_h1_trivial
#print axioms TauCore.Pillar8.cell16_q4_kernel_eq_im
#print axioms TauCore.Pillar8.cell16_q4_sum_over_kernel
#print axioms TauCore.Pillar8.z2_character_orthogonality
#print axioms TauCore.Pillar8.macwilliams_z2_high_temp_expansion
#print axioms TauCore.Pillar8.cell16_q4_exact_partition_duality
#print axioms TauCore.Pillar8.cell16_q4_ising_duality
#print axioms TauCore.Pillar8.cell16_dirac_string_path_invariance
#print axioms TauCore.Pillar8.kramers_wannier_hyperbolic_duality

-- Pillar 9 (11 Core theorems)
#print axioms TauCore.Pillar9.su2_killing_covariant_deriv_from_rodrigues
#print axioms TauCore.Pillar9.bochner_symmetric_hessian_block_decomposition
#print axioms TauCore.Pillar9.bochner_oneill_ricBE_eq_and_ge_ricBE_lower
#print axioms TauCore.Pillar9.per_edge_C_transpose_norm_sq
#print axioms TauCore.Pillar9.based_gauge_laplacian_le_4d
#print axioms TauCore.Pillar9.fixed_root_orbit_space_RicBE_lower_bound
#print axioms TauCore.Pillar9.root_averaged_orbit_space_Gamma2_lower_bound
#print axioms TauCore.Pillar9.single_plaquette_exact_RicBE_eq_8
#print axioms TauCore.Pillar9.torus_2d_L2_flat_exact_RicBE_spectrum
#print axioms TauCore.Pillar9.bloch_nyquist_gauge_covariance
#print axioms TauCore.Pillar9.bloch_nyquist_transverse_gram

-- Pillar 10 (9 Core theorems)
#print axioms TauCore.Pillar10.so10_orbifold_basis_membership_and_involution
#print axioms TauCore.Pillar10.so10_orbifold_45_splits_21_plus_24
#print axioms TauCore.Pillar10.so10_orbifold_45_basis_finrank
#print axioms TauCore.Pillar10.so10_orbifold_even_lie_subalgebra
#print axioms TauCore.Pillar10.so10_orbifold_10H_doublet_triplet_splitting
#print axioms TauCore.Pillar10.z4r_complete_12_operator_selection
#print axioms TauCore.Pillar10.z4r_hidden_d4_nv1_unique_selection
#print axioms TauCore.Pillar10.hmy_beta_function_and_cutoff_cancellation
#print axioms TauCore.Pillar10.k5_bipartition_32_dominates_41_and_kirchhoff

module

public import TauCore

/-!
# Axiom Purity Audit for All Tau Core Formal Theorems

Executing `lake env lean TauCore/AxiomAudit.lean` prints the exact axiom
dependencies of every public theorem across Pillars 1–10.
`scripts/verify_axioms_and_sorry.py` verifies zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and strict confinement to Lean 4's
standard foundational axioms `{propext, Classical.choice, Quot.sound}`.
-/

-- Pillar 1
#print axioms TauCore.Pillar1.k4_admissible_f_relations
#print axioms TauCore.Pillar1.k4_euler_pareto_lower_bound
#print axioms TauCore.Pillar1.k4_strict_pareto_uniqueness
#print axioms TauCore.Pillar1.k4_chung_eq_four_thirds_proj
#print axioms TauCore.Pillar1.k4_chung_idempotent_scaled
#print axioms TauCore.Pillar1.k4_chung_kernel_ones
#print axioms TauCore.Pillar1.k4_chung_trace
#print axioms TauCore.Pillar1.k4_chung_perm_invariant
#print axioms TauCore.Pillar1.stage0_Hb_pos_def
#print axioms TauCore.Pillar1.stage0_seed_symmetry_breaking_base
#print axioms TauCore.Pillar1.stage0_seed_symmetry_breaking
#print axioms TauCore.Pillar1.stage0_Hb_quarter_exact
#print axioms TauCore.Pillar1.d4Roots_length
#print axioms TauCore.Pillar1.d4Roots_nodup
#print axioms TauCore.Pillar1.d4Roots_norm_sq
#print axioms TauCore.Pillar1.d4Roots_second_order_isotropy
#print axioms TauCore.Pillar1.d4Roots_fourth_order_isotropy
#print axioms TauCore.Pillar1.z4_fourth_order_anisotropic
#print axioms TauCore.Pillar1.d4Roots_coord_abs_le_one
#print axioms TauCore.Pillar1.d4_no_axis_hyperplane_crossing

-- Pillar 2
#print axioms TauCore.Pillar2.covariant_edge_duality_identity
#print axioms TauCore.Pillar2.covariant_edge_laplacian_upper_bound
#print axioms TauCore.Pillar2.root_averaging_coeff
#print axioms TauCore.Pillar2.orbit_space_gamma2_bound_range
#print axioms TauCore.Pillar2.orbit_space_gamma2_bound_strictMono
#print axioms TauCore.Pillar2.orbit_space_gamma2_exact_benchmarks
#print axioms TauCore.Pillar2.w_star_in_unit_quarter
#print axioms TauCore.Pillar2.C_nyq_at_w_star
#print axioms TauCore.Pillar2.C_nyq_at_quarter
#print axioms TauCore.Pillar2.C_nyq_eq_four_iff
#print axioms TauCore.Pillar2.C_nyq_le_four_on_Icc
#print axioms TauCore.Pillar2.octahedral_wilson_staple_identically_zero
#print axioms TauCore.Pillar2.octahedral_quadratic_well
#print axioms TauCore.Pillar2.octahedral_poles_min_iff
#print axioms TauCore.Pillar2.fp_4clique_polynomial_identity
#print axioms TauCore.Pillar2.delta20_dobrushin_lt_shearer

-- Pillar 3
#print axioms TauCore.Pillar3.signature_reflection_iff
#print axioms TauCore.Pillar3.gBetaDiag_two_lorentzian
#print axioms TauCore.Pillar3.cov_dir_ghost_free_iff
#print axioms TauCore.Pillar3.cov_dir_ghost_above_two
#print axioms TauCore.Pillar3.paper10_no_phantom_crossing
#print axioms TauCore.Pillar3.paper10_strictly_phantom_for_pos_q
#print axioms TauCore.Pillar3.en10_erratum_identity
#print axioms TauCore.Pillar3.pre_en10_misprint_off_by_one
#print axioms TauCore.Pillar3.d2_inflection_coincidence
#print axioms TauCore.Pillar3.cuscuton_square_completion
#print axioms TauCore.Pillar3.cuscuton_spin0_cancellation_iff
#print axioms TauCore.Pillar3.cuscuton_detuned_hadamard_instability
#print axioms TauCore.Pillar3.ppn_gr_limit
#print axioms TauCore.Pillar3.ppn_ratio
#print axioms TauCore.Pillar3.ppn_gamma_one_iff
#print axioms TauCore.Pillar3.lqc_bounce_max
#print axioms TauCore.Pillar3.nariai_extremal_iff
#print axioms TauCore.Pillar3.nariai_area_ratio

-- Pillar 4
#print axioms TauCore.Pillar4.J10_sq_eq_neg_one
#print axioms TauCore.Pillar4.J10_skew
#print axioms TauCore.Pillar4.finrank_gPS_inter_u5
#print axioms TauCore.Pillar4.finrank_gPS_inter_su5
#print axioms TauCore.Pillar4.SigmaDW_mem_gPS
#print axioms TauCore.Pillar4.dw_splits_doublets_and_triplets
#print axioms TauCore.Pillar4.spin10_16_count
#print axioms TauCore.Pillar4.spin10_grav_anomaly_zero
#print axioms TauCore.Pillar4.spin10_u1_cubed_anomaly_zero
#print axioms TauCore.Pillar4.spin10_su2_sq_u1_anomaly_zero
#print axioms TauCore.Pillar4.spin10_su3_sq_u1_anomaly_zero
#print axioms TauCore.Pillar4.spin10_gut_weinberg_angle
#print axioms TauCore.Pillar4.z4r_selection_rules
#print axioms TauCore.Pillar4.z4r_anomaly_universality
#print axioms TauCore.Pillar4.z4r_hidden_d4_gs_selects_odd_Nv
#print axioms TauCore.Pillar4.qsqrt3_omega_ratio_and_seesaw_bridge
#print axioms TauCore.Pillar4.c37_2_bare_susy_dof_mismatch

-- Pillar 5
#print axioms TauCore.Pillar5.osterwalder_schrader_pos_and_le_one
#print axioms TauCore.Pillar5.osterwalder_schrader_eq_one_iff
#print axioms TauCore.Pillar5.bmv_256_det_rhoTB_factorization
#print axioms TauCore.Pillar5.bmv_ppt_threshold_iff
#print axioms TauCore.Pillar5.bmv_special_thresholds
#print axioms TauCore.Pillar5.bmv_w2_strictly_suboptimal
#print axioms TauCore.Pillar5.non_isometric_dim_drop_kernel_lower_bound
#print axioms TauCore.Pillar5.c132_64_to_8_unitarity_no_go
#print axioms TauCore.Pillar5.mixture_cauchy_schwarz_gap
#print axioms TauCore.Pillar5.mixture_cauchy_schwarz_nonneg
#print axioms TauCore.Pillar5.k4_sic_povm_tetrahedral_geometry
#print axioms TauCore.Pillar5.k4_luders_bloch_contraction

-- Pillar 6
#print axioms TauCore.Pillar6.connes_hidx_card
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

-- Pillar 7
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
#print axioms TauCore.Pillar7.d4_roots24_valid
#print axioms TauCore.Pillar7.d4_incident_triangles_96
#print axioms TauCore.Pillar7.d4_y_junction_120deg_32

-- Pillar 8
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

-- Pillar 9
#print axioms TauCore.Pillar9.symm_psd_cauchy_schwarz
#print axioms TauCore.Pillar9.loewner_inverse_lower_bound
#print axioms TauCore.Pillar9.cross_norm_sq_eq_triple_basis_sum
#print axioms TauCore.Pillar9.per_edge_C_transpose_norm_sq
#print axioms TauCore.Pillar9.based_gauge_laplacian_le_4d
#print axioms TauCore.Pillar9.fixed_root_orbit_space_RicBE_lower_bound
#print axioms TauCore.Pillar9.root_averaged_orbit_space_Gamma2_lower_bound
#print axioms TauCore.Pillar9.single_plaquette_exact_RicBE_eq_8
#print axioms TauCore.Pillar9.torus_2d_L2_flat_exact_RicBE_spectrum
#print axioms TauCore.Pillar9.bloch_nyquist_gauge_covariance
#print axioms TauCore.Pillar9.bloch_nyquist_transverse_gram

-- Pillar 10
#print axioms TauCore.Pillar10.so10_orbifold_basis_membership_and_involution
#print axioms TauCore.Pillar10.so10_orbifold_45_splits_21_plus_24
#print axioms TauCore.Pillar10.so10_orbifold_45_basis_finrank
#print axioms TauCore.Pillar10.so10_orbifold_even_lie_subalgebra
#print axioms TauCore.Pillar10.so10_orbifold_10H_doublet_triplet_splitting
#print axioms TauCore.Pillar10.z4r_complete_12_operator_selection
#print axioms TauCore.Pillar10.z4r_hidden_d4_nv1_unique_selection
#print axioms TauCore.Pillar10.hmy_beta_function_and_cutoff_cancellation
#print axioms TauCore.Pillar10.k5_bipartition_32_dominates_41_and_kirchhoff

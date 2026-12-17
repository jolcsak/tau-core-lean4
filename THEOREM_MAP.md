# Theorem Map (`TauCore` ↔ Claim Registry `C01–C133`)

Every row below corresponds to a compiler-checked Lean 4 declaration audited in [`TauCore/AxiomAudit.lean`](TauCore/AxiomAudit.lean) (`0 sorry`, `0 native_decide`, `0` custom axioms).

| # | Lean 4 Theorem | Module | Claim ID | Mathematical Statement |
|---:|---|---|---|---|
| 1 | `TauCore.Pillar1.k4_admissible_f_relations` | `Pillar1_Stage0_CarrierAndD4.lean` | `C01` | `E = 3V - 6 + 6g` and `F = 2V - 4 + 4g` on closed orientable triangulations |
| 2 | `TauCore.Pillar1.k4_euler_pareto_lower_bound` | `Pillar1_Stage0_CarrierAndD4.lean` | `C01` | Strict Pareto lower bound `V ≥ 4, E ≥ 6, F ≥ 4` for `F ≥ 4`, simple 1-skeleton |
| 3 | `TauCore.Pillar1.k4_strict_pareto_uniqueness` | `Pillar1_Stage0_CarrierAndD4.lean` | `C01` | Every non-`K_4` triangulation satisfies `V ≥ 5, E ≥ 9, F ≥ 6` |
| 4 | `TauCore.Pillar1.k4_chung_eq_four_thirds_proj` | `Pillar1_Stage0_CarrierAndD4.lean` | `C25` | Normalized `K_4` Laplacian equals `(4/3) (I_4 - J_4/4)` |
| 5 | `TauCore.Pillar1.k4_chung_idempotent_scaled` | `Pillar1_Stage0_CarrierAndD4.lean` | `C25` | `L_chung^2 = (4/3) L_chung` |
| 6 | `TauCore.Pillar1.k4_chung_kernel_ones` | `Pillar1_Stage0_CarrierAndD4.lean` | `C25` | Constant vector `1` lies in `ker L_chung` |
| 7 | `TauCore.Pillar1.k4_chung_trace` | `Pillar1_Stage0_CarrierAndD4.lean` | `C25` | `Tr(L_chung) = 4` |
| 8 | `TauCore.Pillar1.k4_chung_perm_invariant` | `Pillar1_Stage0_CarrierAndD4.lean` | `C25` | Full `S_4` permutation invariance `L(σ i, σ j) = L(i, j)` |
| 9 | `TauCore.Pillar1.stage0_Hb_pos_def` | `Pillar1_Stage0_CarrierAndD4.lean` | `Stage(0)` | `H_b(u)` eigenvalues strictly positive for all `u > 0` |
| 10 | `TauCore.Pillar1.stage0_seed_symmetry_breaking_base` | `Pillar1_Stage0_CarrierAndD4.lean` | `Stage(-1)` | Undifferentiated `u = 0` spectrum `(1, 1, 1, 1)` |
| 11 | `TauCore.Pillar1.stage0_seed_symmetry_breaking` | `Pillar1_Stage0_CarrierAndD4.lean` | `Stage(0)` | `S_4 → S_3` split `(1+u) < (1+4u) = (1+4u) < (1+5u)` for `u > 0` |
| 12 | `TauCore.Pillar1.stage0_Hb_quarter_exact` | `Pillar1_Stage0_CarrierAndD4.lean` | `C76-A` | At `u = 1/4`: `(5/4, 9/4, 2, 2)` and `∀ a b, 13 ∤ 2^a · 3^b` |
| 13 | `TauCore.Pillar1.d4Roots_length` | `Pillar1_Stage0_CarrierAndD4.lean` | `C21, C93` | Explicit `D_4` root list has 24 vectors |
| 14 | `TauCore.Pillar1.d4Roots_nodup` | `Pillar1_Stage0_CarrierAndD4.lean` | `C21, C93` | All 24 `D_4` roots are distinct |
| 15 | `TauCore.Pillar1.d4Roots_norm_sq` | `Pillar1_Stage0_CarrierAndD4.lean` | `C21, C93` | Every `D_4` root has Euclidean norm squared `2` |
| 16 | `TauCore.Pillar1.d4Roots_second_order_isotropy` | `Pillar1_Stage0_CarrierAndD4.lean` | `C63-C` | `∑ r_μ r_ν = 12 δ_{μν}` |
| 17 | `TauCore.Pillar1.d4Roots_fourth_order_isotropy` | `Pillar1_Stage0_CarrierAndD4.lean` | `C63-C` | Exact 4th-order isotropy `4(δ_{μν}δ_{ρσ} + δ_{μρ}δ_{νσ} + δ_{μσ}δ_{νρ})` |
| 18 | `TauCore.Pillar1.z4_fourth_order_anisotropic` | `Pillar1_Stage0_CarrierAndD4.lean` | `C63-C` | `Z^4` fails 4th-order isotropy (`2` vs `0`) |
| 19 | `TauCore.Pillar1.d4Roots_coord_abs_le_one` | `Pillar1_Stage0_CarrierAndD4.lean` | `C93` | Every root coordinate satisfies `|r_μ| ≤ 1` |
| 20 | `TauCore.Pillar1.d4_no_axis_hyperplane_crossing` | `Pillar1_Stage0_CarrierAndD4.lean` | `C93` | No `D_4` link jumps strictly across `x_μ = 0` |
| 21 | `TauCore.Pillar2.covariant_edge_duality_identity` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `‖D_R φ‖² + ‖C_R φ‖² = 2 ∑_x deg(x) ‖φ_x‖²` for all graphs & `R : E → SO(3)` |
| 22 | `TauCore.Pillar2.covariant_edge_laplacian_upper_bound` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Uniform bound `‖D_R φ‖² ≤ 4d ‖φ‖²` on `2d`-regular tori |
| 23 | `TauCore.Pillar2.root_averaging_coeff` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `(1 - 2/N)(1/d) + (2/N)(1/(2d)) = (1/d)(1 - 1/N)` |
| 24 | `TauCore.Pillar2.orbit_space_gamma2_bound_range` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `2 + 1/(2d) ≤ bound(d, N) < 2 + 1/d` for `N ≥ 2` |
| 25 | `TauCore.Pillar2.orbit_space_gamma2_bound_strictMono` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Strict monotonicity of `2 + (1/d)(1 - 1/N)` in `N` |
| 26 | `TauCore.Pillar2.orbit_space_gamma2_exact_benchmarks` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Exact `ε-N` limit `orbitSpaceGamma2Bound 4 N → 9/4` (`N → ∞`) & `d=2, L=2` value `19/8` |
| 27 | `TauCore.Pillar2.w_star_in_unit_quarter` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `0 < w_* = (8√2 - 11)/2 < 1/4` |
| 28 | `TauCore.Pillar2.C_nyq_at_w_star` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `C_Nyq(w_*) = 4` |
| 29 | `TauCore.Pillar2.C_nyq_at_quarter` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `C_Nyq(1/4) = 25/2` (`12.5` Nyquist spike) |
| 30 | `TauCore.Pillar2.C_nyq_eq_four_iff` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Uniqueness of `w_*` on `(0, 1/2)` |
| 31 | `TauCore.Pillar2.C_nyq_le_four_on_Icc` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `C_Nyq(w) ≤ 4` for all `w ∈ [0, w_*]` |
| 32 | `TauCore.Pillar2.octahedral_wilson_staple_identically_zero` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Octahedral staple sum `{±i, ±j, ±k}` identically flat in Wilson action |
| 33 | `TauCore.Pillar2.octahedral_quadratic_well` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Quadratic heat-kernel sum equals `2(1 - u_0^2)` on `S^3` |
| 34 | `TauCore.Pillar2.octahedral_poles_min_iff` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Double-well zeros on `S^3` occur iff `u_0 = ±1` (`U = ±I`) |
| 35 | `TauCore.Pillar2.fp_4clique_polynomial_identity` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | Exact 4-clique FP polynomial `(1 + 5T)^4 + T` |
| 36 | `TauCore.Pillar2.delta20_dobrushin_lt_shearer` | `Pillar2_YangMillsOrbitSpace.lean` | `C72` | `20^20 / 21^21 < 19^19 / 20^20` for `Δ = 20` |
| 37 | `TauCore.Pillar3.signature_reflection_iff` | `Pillar3_GravityCuscutonCosmology.lean` | `C03` | `(diag(1-β,1,1,1))^2 = I_4 ↔ β ∈ {0, 2}` |
| 38 | `TauCore.Pillar3.gBetaDiag_two_lorentzian` | `Pillar3_GravityCuscutonCosmology.lean` | `C03` | `(1, 3)` diagonal signature at `β = 2` |
| 39 | `TauCore.Pillar3.cov_dir_ghost_free_iff` | `Pillar3_GravityCuscutonCosmology.lean` | `TD-III` | `0 < 2 K_B / (2 - K_B) ↔ 0 < K_B < 2` |
| 40 | `TauCore.Pillar3.cov_dir_ghost_above_two` | `Pillar3_GravityCuscutonCosmology.lean` | `TD-III` | Ghost sign for `K_B > 2` |
| 41 | `TauCore.Pillar3.paper10_no_phantom_crossing` | `Pillar3_GravityCuscutonCosmology.lean` | `Paper 10` | `w_eff(q, u) ≠ -1` for `q ≠ 0, u > 0` |
| 42 | `TauCore.Pillar3.paper10_strictly_phantom_for_pos_q` | `Pillar3_GravityCuscutonCosmology.lean` | `Paper 10` | Strictly phantom branch `w_eff < -1` for `q > 0` |
| 43 | `TauCore.Pillar3.en10_erratum_identity` | `Pillar3_GravityCuscutonCosmology.lean` | `EN10` | Exact `1 - (3/4)Ω_m = (1/2)(1 - q)` identity |
| 44 | `TauCore.Pillar3.pre_en10_misprint_off_by_one` | `Pillar3_GravityCuscutonCosmology.lean` | `EN10` | Pre-erratum misprint off by `+1` |
| 45 | `TauCore.Pillar3.d2_inflection_coincidence` | `Pillar3_GravityCuscutonCosmology.lean` | `C09` | Flat `ΛCDM` inflection equivalence `q = 0 ↔ u = 2L` |
| 46 | `TauCore.Pillar3.cuscuton_square_completion` | `Pillar3_GravityCuscutonCosmology.lean` | `C43, C46` | Exact square completion `-3(∂Φ - ∂ψ)^2 + ((K_ψ + 6)/2)(∂ψ)^2` |
| 47 | `TauCore.Pillar3.cuscuton_spin0_cancellation_iff` | `Pillar3_GravityCuscutonCosmology.lean` | `C43, C46` | Diagonal cancellation AND `2×2` kinetic matrix `det = 0 ↔ K_ψ = -6` |
| 48 | `TauCore.Pillar3.cuscuton_detuned_hadamard_instability` | `Pillar3_GravityCuscutonCosmology.lean` | `C46` | Any `δ = K_ψ + 6 ≠ 0` induces Hadamard sign flip across `μ_b = 1` |
| 49 | `TauCore.Pillar3.ppn_gr_limit` | `Pillar3_GravityCuscutonCosmology.lean` | `C45` | `α_1^PPN(1) = α_2^PPN(1) = 0` |
| 50 | `TauCore.Pillar3.ppn_ratio` | `Pillar3_GravityCuscutonCosmology.lean` | `C45` | `α_1^PPN = 8 α_2^PPN` for `μ_b ≠ 0` |
| 51 | `TauCore.Pillar3.ppn_gamma_one_iff` | `Pillar3_GravityCuscutonCosmology.lean` | `C45` | Linearized slip-freedom `(∀ Φ Ψ, 2 a_u Φ = K_u Ψ → Φ = Ψ) ↔ 2 a_u = K_u` |
| 52 | `TauCore.Pillar3.lqc_bounce_max` | `Pillar3_GravityCuscutonCosmology.lean` | `C131-3` | `H^2 ≤ H_crit^2 / 4` (`H_max = H_crit / 2` iff `ρ = ρ_c / 2`) |
| 53 | `TauCore.Pillar3.nariai_extremal_iff` | `Pillar3_GravityCuscutonCosmology.lean` | `C133` | Exact SdS Nariai horizon `r = ℓ/√3, M = ℓ/(3√3)` |
| 54 | `TauCore.Pillar3.nariai_area_ratio` | `Pillar3_GravityCuscutonCosmology.lean` | `C133` | Exact horizon area ratio `A_N / A_dS = 1/3` |
| 55 | `TauCore.Pillar4.J10_sq_eq_neg_one` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73` | `J_10^2 = -I_10` on `ℚ^10` |
| 56 | `TauCore.Pillar4.J10_skew` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73` | `J_10^T = -J_10` |
| 57 | `TauCore.Pillar4.finrank_gPS_inter_u5` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73` | `dim_ℚ(g_PS ∩ u(5)) = 13` (`u(3) ⊕ u(2)`) |
| 58 | `TauCore.Pillar4.finrank_gPS_inter_su5` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73` | `dim_ℚ(g_PS ∩ su(5)) = 12` (Standard Model gauge Lie algebra) |
| 59 | `TauCore.Pillar4.SigmaDW_mem_gPS` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C79` | Dimopoulos–Wilczek `Σ_DW(a)` lies in `g_PS` |
| 60 | `TauCore.Pillar4.dw_splits_doublets_and_triplets` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C79` | `ker(Σ_DW(a))` (`a ≠ 0`) has dim `4`, supported on weak indices `6..9` |
| 61 | `TauCore.Pillar4.spin10_16_count` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `16_+` Weyl spinor has 16 states |
| 62 | `TauCore.Pillar4.spin10_grav_anomaly_zero` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `∑ Y = 0` |
| 63 | `TauCore.Pillar4.spin10_u1_cubed_anomaly_zero` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `∑ Y^3 = 0` |
| 64 | `TauCore.Pillar4.spin10_su2_sq_u1_anomaly_zero` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `∑ T_3^2 Y = 0` |
| 65 | `TauCore.Pillar4.spin10_su3_sq_u1_anomaly_zero` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `∑ T_SU3 Y = 0` |
| 66 | `TauCore.Pillar4.spin10_gut_weinberg_angle` | `Pillar4_Spin10AndGaugeUnification.lean` | `C73, C74` | `sin^2 θ_W = ∑ T_3^2 / ∑ Q^2 = 3/8` |
| 67 | `TauCore.Pillar4.z4r_selection_rules` | `Pillar4_Spin10AndGaugeUnification.lean` | `C79` | `Z_4^R` allows Yukawa & Weinberg, forbids bare `μ`, `d=4` RPV, `d=5` |
| 68 | `TauCore.Pillar4.z4r_anomaly_universality` | `Pillar4_Spin10AndGaugeUnification.lean` | `C79` | For any even `q_H`, `(A_SU3, A_SU2, A_U1_GUT)` are all odd (`≡ 1 mod 2`) |
| 69 | `TauCore.Pillar4.z4r_hidden_d4_gs_selects_odd_Nv` | `Pillar4_Spin10AndGaugeUnification.lean` | `C79` | `(6 - N_v) mod 2 = 1 ↔ N_v mod 2 = 1` (excludes `N_v = 0`) |
| 70 | `TauCore.Pillar4.qsqrt3_omega_ratio_and_seesaw_bridge` | `Pillar4_Spin10AndGaugeUnification.lean` | `C10, TD-I` | Exact `ℚ(√3)` arithmetic for `(-20 + 213√3)/65` and `(91 - 48√3)/256` |
| 71 | `TauCore.Pillar4.c37_2_bare_susy_dof_mismatch` | `Pillar4_Spin10AndGaugeUnification.lean` | `C37-2` | `dim so(10) = 45` (`so10PairCount`) vs. `3 × |16_+| = 48` gives `90 ≠ 96` |
| 72 | `TauCore.Pillar5.osterwalder_schrader_pos_and_le_one` | `Pillar5_TerminalReadoutAndQuantum.lean` | `Stage(1)` | `0 < 4x/(x+1)^2 ≤ 1` for all `x > 0` |
| 73 | `TauCore.Pillar5.osterwalder_schrader_eq_one_iff` | `Pillar5_TerminalReadoutAndQuantum.lean` | `Stage(1)` | Unconditional `4x/(x+1)^2 = 1 ↔ x = 1` for all `x : ℝ` |
| 74 | `TauCore.Pillar5.bmv_256_det_rhoTB_factorization` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C51, C132` | Exact 4×4 `256 det(ρ^{T_B})` factorization over `ℂ` |
| 75 | `TauCore.Pillar5.bmv_ppt_threshold_iff` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C51, C132` | Exact PPT negativity threshold `V > √(1 + s^2) - s` |
| 76 | `TauCore.Pillar5.bmv_special_thresholds` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C51, C132` | Special phases `Δφ = π → √2 - 1`, `Δφ = π/2 → (√6 - √2)/2` |
| 77 | `TauCore.Pillar5.bmv_w2_strictly_suboptimal` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C132` | Strict `W_2` witness gap `V_PPT < V_{W_2}` for all `s > 0` |
| 78 | `TauCore.Pillar5.non_isometric_dim_drop_kernel_lower_bound` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C132` | Rank–nullity lower bound `dim E - dim F ≤ dim ker V` & non-injectivity |
| 79 | `TauCore.Pillar5.c132_64_to_8_unitarity_no_go` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C132` | `64 → 8` terminal readout has `dim ker ≥ 56` (`PROVEN NO-GO`) |
| 80 | `TauCore.Pillar5.mixture_cauchy_schwarz_gap` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C51` | Exact identity `4 D_2 D_0 - D_1^2 = 4 w_1 w_2 s_1 s_2 (c_1 - c_2)^2` |
| 81 | `TauCore.Pillar5.mixture_cauchy_schwarz_nonneg` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C51` | Inequality `D_1^2 ≤ 4 D_2 D_0` for nonnegative weights |
| 82 | `TauCore.Pillar5.k4_sic_povm_tetrahedral_geometry` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C38` | `K_4` unit Bloch vectors satisfy `⟨v_i, v_i⟩ = 1` and `⟨v_i, v_j⟩ = -1/3` |
| 83 | `TauCore.Pillar5.k4_luders_bloch_contraction` | `Pillar5_TerminalReadoutAndQuantum.lean` | `C38` | Exact `1/3` Bloch contraction for unselective `K_4` Lüders channel |

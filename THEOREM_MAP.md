# Theorem Map (`TauCore` ↔ Claim Registry `C01–C133`)

Every row below (`140` theorems across `10` pillars) corresponds to a compiler-checked Lean 4 declaration audited in [`TauCore/AxiomAudit.lean`](TauCore/AxiomAudit.lean) (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms).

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
| 84 | `TauCore.Pillar6.connes_hidx_card` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Finite Hilbert space `HIdx = Bool × (Fin 4 × Fin 4)` has dimension `32` |
| 85 | `TauCore.Pillar6.connes_DF_hermitian` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Full symbolic `32 × 32` Dirac operator `D_F(y_ν, y_e, y_u, y_d, M_R)` is Hermitian |
| 86 | `TauCore.Pillar6.connes_KO6_J_sq` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | KO-dim 6 real structure swap satisfies `C_J C_J^* = +I_{32}` (`ε = +1`) |
| 87 | `TauCore.Pillar6.connes_KO6_JD_comm` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Real structure commutes with `D_F`: `C_J D_F^* = D_F C_J` (`ε' = +1`) |
| 88 | `TauCore.Pillar6.connes_KO6_Jgamma_anticomm` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Real structure anticommutes with grading: `C_J γ_F^* = -γ_F C_J` (`ε'' = -1`) |
| 89 | `TauCore.Pillar6.connes_gamma_D_anticomm` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Grading anticommutes with `D_F`: `{γ_F, D_F} = 0` |
| 90 | `TauCore.Pillar6.connes_PS_comm_gamma` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Entire 40D Pati–Salam algebra `A_PS` commutes with `γ_F` |
| 91 | `TauCore.Pillar6.connes_order_zero_PS` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Connes order-zero `[π(a), π(b)^o] = 0` holds across all `a, b ∈ A_PS` |
| 92 | `TauCore.Pillar6.connes_order_one_SM_holds` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Maximal order-one subalgebra `A_SM = ℂ ⊕ ℍ_L ⊕ M_3(ℂ)` satisfies `[[D_F, a], b^o] = 0` for all Yukawas |
| 93 | `TauCore.Pillar6.connes_order_one_kills_leptoquarks` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Order-one vs. `ℂ_locked` (`y_ν ≠ y_u`) kills all 12 leptoquark entries `m_{0,j} = m_{j,0} = 0` |
| 94 | `TauCore.Pillar6.connes_majorana_quadratic_elimination` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Self-consistency `[[D_F, X], X^o] = 0` (`M_R ≠ 0`) forces `c_1 = c_2 = c_3 = c_4 = 0` |
| 95 | `TauCore.Pillar6.connes_yukawa_nonuniqueness_no_go` | `Pillar6_ConnesSpectralTriple.lean` | `C74` | Any two distinct Yukawa tuples satisfy all KO-6, order-0, and order-1 axioms (`PROVEN NO-GO`) |
| 96 | `TauCore.Pillar7.lorentzian_M14_invertible` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Explicit `14 × 14` integer matrix `M_{14}` has exact integer two-sided inverse `M_{14}^{-1}` |
| 97 | `TauCore.Pillar7.lorentzian_E8_D4_U_isom_D12_U` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Explicit unimodular congruence `M_{14} (G_{E_8} ⊕ G_{D_4} ⊕ U) M_{14}^T = G_{12B} ⊕ U` (`D_{12}` Gram matrix) |
| 98 | `TauCore.Pillar7.gram_even_symmetric_invariants` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Gram matrices `G_{E_8}, G_{D_4}, G_{12B}` are symmetric with diagonal `2` |
| 99 | `TauCore.Pillar7.gram_E8_det_one` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Integer LU certificate for `det(G_{E_8}) = 1` |
| 100 | `TauCore.Pillar7.gram_D4_det_four` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Integer LU certificate for `det(G_{D_4}) = 4` |
| 101 | `TauCore.Pillar7.gram_D12B_det_four` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Integer LU certificate for `det(G_{12B}) = 4` |
| 102 | `TauCore.Pillar7.lorentzian_M14_det_one` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C75-B` | Permuted integer LU certificate for `det(M_{14}) = +1` (`M_{14} ∈ SL(14, ℤ)`) |
| 103 | `TauCore.Pillar7.binary_tetrahedral_card` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C77-A` | Explicit Hurwitz unit quaternion list `hurwitz24` has 24 distinct elements |
| 104 | `TauCore.Pillar7.binary_tetrahedral_closure_and_unit_norm` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C77-A` | Exact unit norm `|q|^2 = 4` (`×2` scale), parity divisibility, closure, identity, conjugate inverses |
| 105 | `TauCore.Pillar7.binary_tetrahedral_associative` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C77-A` | Associativity of normalized `2T` Hamilton multiplication on all triples |
| 106 | `TauCore.Pillar7.binary_tetrahedral_center_card_two` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C77-B` | Center of `2T` has order `2` and equals `{±1}` |
| 107 | `TauCore.Pillar7.binary_tetrahedral_order_histogram` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C77-B` | Exact element-order distribution `(1:1, 2:1, 3:8, 4:6, 6:8)` in `2T = SL(2, 3)` |
| 108 | `TauCore.Pillar7.d4_roots24_valid` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C21, C97` | 24 distinct `D_4` roots with Euclidean norm^2 `2` |
| 109 | `TauCore.Pillar7.d4_incident_triangles_96` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C97` | Exactly `96` equilateral triangles incident to the origin on `D_4` |
| 110 | `TauCore.Pillar7.d4_y_junction_120deg_32` | `Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean` | `C97` | Exactly `32` `120°` Y-junction root triples `r_1 + r_2 + r_3 = 0` on `D_4` |
| 111 | `TauCore.Pillar8.cell16_cochain_nilpotency` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Exact `𝔽_2` cochain/homology identities `d_2 d_1 = 0` and `d_3 d_2 = 0` on `16-cell` |
| 112 | `TauCore.Pillar8.cell16_h1_trivial` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Vanishing cohomology `H^1(16-cell; 𝔽_2) = 0`: `d_2 u = 0 ↔ ∃ v, d_1 v = u` |
| 113 | `TauCore.Pillar8.cell16_q4_kernel_eq_im` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Exact dual-lattice identity `ker(d_2^T) = im(d_{Q_4})` via sparse cycle-filling homotopy |
| 114 | `TauCore.Pillar8.cell16_q4_sum_over_kernel` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Constructive 2-to-1 sum identity `∑_{σ ∈ 𝔽_2^{16}} f(d_{Q_4} σ) = 2 ∑_{w ∈ ker(d_2^T)} f(w)` |
| 115 | `TauCore.Pillar8.z2_character_orthogonality` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Exact `𝔽_2^k` character orthogonality `∑_x (-1)^{u·x} = 2^k δ_{u,0}` |
| 116 | `TauCore.Pillar8.macwilliams_z2_high_temp_expansion` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | General `𝔽_2^m` MacWilliams high-temperature partition expansion for all `G` and `K : ℝ` |
| 117 | `TauCore.Pillar8.cell16_q4_exact_partition_duality` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Exact `16-cell` `Z_2` gauge ↔ `Q_4` Ising `tanh K` partition duality for all `K : ℝ` |
| 118 | `TauCore.Pillar8.cell16_q4_ising_duality` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97, C101` | Exact `Z_2` Boltzmann partition duality `Z_{16-cell}(K) ∝ Z_{Q_4}(K^*)` for `e^{-2K^*} = \tanh K` |
| 119 | `TauCore.Pillar8.cell16_dirac_string_path_invariance` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97` | Antipodal `Q_4` Dirac paths `pathA, pathB` share boundary, differ by `d_2 δu`, and preserve defect sums |
| 120 | `TauCore.Pillar8.kramers_wannier_hyperbolic_duality` | `Pillar8_16CellQ4DualityAndHodge.lean` | `C97` | Hyperbolic duality `sinh(2K) sinh(2K^*) = 1` and `tanh K^* = exp(-2K)` for all `K > 0` |
| 121 | `TauCore.Pillar9.symm_psd_cauchy_schwarz` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Generalized Cauchy–Schwarz `(xᵀ M y)^2 ≤ (xᵀ M x)(yᵀ M y)` for finite symmetric PSD matrices |
| 122 | `TauCore.Pillar9.loewner_inverse_lower_bound` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Elementary Loewner inverse bound `0 ⪯ M ⪯ c I`, `M Minv = I` implies `yᵀ Minv y ≥ (1/c) ‖y‖^2` |
| 123 | `TauCore.Pillar9.cross_norm_sq_eq_triple_basis_sum` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Exact `ℝ^3` identities `‖X × w‖^2 = ∑_k ⟨e_k × X, w⟩^2` and `∑_k ‖e_k × X‖^2 = 2 ‖X‖^2` |
| 124 | `TauCore.Pillar9.per_edge_C_transpose_norm_sq` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Exact per-edge norm `‖C_{U,x_0}ᵀ(n ⊗ δ_e)‖^2 = (if src e ≠ x_0 ∧ tgt e ≠ x_0 then 2 else 1) ‖n‖^2` |
| 125 | `TauCore.Pillar9.based_gauge_laplacian_le_4d` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Operator-level uniform bound `0 ⪯ M_{U,x_0} ⪯ 4d I` for any `2d`-regular finite graph & `R_e ∈ O(3)` |
| 126 | `TauCore.Pillar9.fixed_root_orbit_space_RicBE_lower_bound` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Fixed-root `Ric_BE ≥ ∑_e (2 + c(e; x_0)) ‖X_e‖^2 ≥ (2 + 1/(2d)) ‖X‖^2` on `2d`-regular loopless graphs |
| 127 | `TauCore.Pillar9.root_averaged_orbit_space_Gamma2_lower_bound` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Root-averaged operator curvature `(2 + (1/d)(1 - 1/N)) ‖X‖^2 ≤ (1/N) ∑_{x_0} ricBE_lower` |
| 128 | `TauCore.Pillar9.single_plaquette_exact_RicBE_eq_8` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Single 2D plaquette (`SU(2)^4 / G_* ≅ S^3_{r=1/2}`): exact `‖A‖^2 = 5/2`, `‖T‖^2 = 1`, `Ric_BE = 8` |
| 129 | `TauCore.Pillar9.torus_2d_L2_flat_exact_RicBE_spectrum` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Flat 2D `L = 2` periodic torus horizontal spectrum `{7/2, 7/2, 5, 15/2, 15/2}` and global `≥ 7/2 > 19/8` |
| 130 | `TauCore.Pillar9.bloch_nyquist_gauge_covariance` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Exact `4×64` Bloch–Nyquist gauge covariance `J_K(w) D_f = (-1/2) 1_{4×16}` for all `w : ℝ` (`1 + 6w ≠ 0`) |
| 131 | `TauCore.Pillar9.bloch_nyquist_transverse_gram` | `Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean` | `C72` | Exact Nyquist transverse Gram `P_c J_K(w) J_K(w)† P_c = [2(1 - 2w)^2 / (1 + 6w)^2] P_c` |
| 132 | `TauCore.Pillar10.so10_orbifold_basis_membership_and_involution` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Explicit 45-basis `so(10)` membership in `5+5bar` metric `S`, `P_ps` involution, `[P_ps, S] = 0` |
| 133 | `TauCore.Pillar10.so10_orbifold_45_splits_21_plus_24` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Exact orbifold `45 = 21_{PS} + 24_{coset}` parity split (`21` `+1`, `24` `-1`) |
| 134 | `TauCore.Pillar10.so10_orbifold_45_basis_finrank` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Exact `ℚ`-vector-space linear independence (`dim = 45` total, `dim = 21` even subalgebra) |
| 135 | `TauCore.Pillar10.so10_orbifold_even_lie_subalgebra` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Exact Lie bracket closure of the `21`-dimensional parity-even `so(6) ⊕ so(4)` subspace |
| 136 | `TauCore.Pillar10.so10_orbifold_10H_doublet_triplet_splitting` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Exact `10_H` doublet–triplet splitting (`4` doublet `+1` zero modes vs `6` triplet `-1` modes) |
| 137 | `TauCore.Pillar10.z4r_complete_12_operator_selection` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Complete 12-operator `Z_4^R` superpotential selection table (forbids `μ`, RPV, `d=5`, diag triplet) |
| 138 | `TauCore.Pillar10.z4r_hidden_d4_nv1_unique_selection` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Hidden `D_4` `N_v = 1` GS uniqueness (`A_{D_4} = 5 ≡ 1 mod 2`, `c_{2,eff} = 17/3`) among `N_v ∈ {0,1}` |
| 139 | `TauCore.Pillar10.hmy_beta_function_and_cutoff_cancellation` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C79` | Exact 1-loop `SU(5)` beta universality `(-3,-3,-3)` & HMY `(-1,3,-2)` cutoff `t_L` cancellation |
| 140 | `TauCore.Pillar10.k5_bipartition_32_dominates_41_and_kirchhoff` | `Pillar10_SO10OrbifoldAndProtonDecayClosure.lean` | `C78` | Exhaustive 32-bipartition `(3,2)` vs `(4,1)` dominance (`20:10`, cut `6:4`, Kirchhoff `12:1`, Fiedler `2:1`) |

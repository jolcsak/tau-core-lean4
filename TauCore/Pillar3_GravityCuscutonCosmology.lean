module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 3: Minimal 4D Master Action, Extended-Cuscuton & Gravity/Cosmology

This module formalizes the core analytical and structural theorems of Tau Core's
4D gravitational, cosmological, and black-hole/de Sitter sectors
(`C03`, `C09`, `C13`, `C43`, `C45`, `C46`, `C131-3`, `C133`):

1. **Signature-Reflection Involution (`C03`)**:
   `(diag(1 - β, 1, 1, 1))^2 = I_4 ↔ β ∈ {0, 2}`, isolating Lorentzian `(1, 3)`
   at `β = 2`.
2. **`COV-DIR` Ghost-Free Window (`C03` / `TD-III`)**:
   `0 < 2 K_B / (2 - K_B) ↔ 0 < K_B < 2`, with ghost sign for `K_B > 2`.
3. **Late-Activation No-Phantom-Crossing & Inflection Coincidence (`C09`, `EN10`)**:
   Strict phantom branch `w_eff < -1` for `q > 0`, `EN10` erratum identity, and
   flat `ΛCDM` inflection equivalence `q(Ω_m) = 0 ↔ u = 2L`.
4. **Extended-Cuscuton Kinetic Cancellation & Hadamard Instability (`C43`, `C46`)**:
   Exact square completion of `6 ∂Φ ∂ψ - 3 (∂Φ)^2 + (K_ψ / 2)(∂ψ)^2`, proving
   spin-0 cancellation `↔ K_ψ = -6` and Hadamard sign-flip for every `δ ≠ 0`.
5. **Minimal Master Action PPN Identities (`C45`)**:
   `α_1(1) = α_2(1) = 0`, `α_1 = 8 α_2`, and `γ_PPN = 1 ↔ 2 a_u = K_u`.
6. **Polymer LQC Bounce Maximum (`C131-3`) & SdS Nariai Limit (`C133`)**:
   Exact bounce bound `H^2 ≤ H_crit^2 / 4` (`H_max / H_crit = 1/2`) and exact
   Schwarzschild–de Sitter Nariai horizon radius `r_N = ℓ / √3`, `M_N = ℓ / (3√3)`.
-/

namespace TauCore.Pillar3

public section

/-! ## 1. Signature-Reflection Involution (`C03`) -/

/-- Diagonal metric deformation `g(β) = diag(1 - β, 1, 1, 1)`. -/
noncomputable def gBetaDiag (β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 - β, 1, 1, 1]

theorem signature_reflection_iff (β : ℝ) :
    gBetaDiag β * gBetaDiag β = 1 ↔ (β = 0 ∨ β = 2) := by
  unfold gBetaDiag
  rw [Matrix.diagonal_mul_diagonal]
  constructor
  · intro h
    have h00 : (1 - β) * (1 - β) = 1 := by
      have := congrArg (fun M => M 0 0) h
      simpa using this
    have hfac : β * (β - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · left; exact h0
    · right; linarith
  · rintro (rfl | rfl)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
      norm_num

theorem gBetaDiag_two_lorentzian :
    gBetaDiag 2 0 0 = -1 ∧ ∀ i : Fin 4, i ≠ 0 → gBetaDiag 2 i i = 1 := by
  unfold gBetaDiag
  refine ⟨by norm_num, ?_⟩
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · norm_num
  · norm_num
  · norm_num

/-! ## 2. `COV-DIR` Ghost-Free Kinetic Window `K_B ∈ (0, 2)` -/

theorem cov_dir_ghost_free_iff (K_B : ℝ) (h_neq2 : K_B ≠ 2) :
    (0 < K_B ∧ K_B < 2) ↔ 0 < (2 * K_B) / (2 - K_B) := by
  constructor
  · rintro ⟨hpos, hlt2⟩
    exact div_pos (by linarith) (by linarith)
  · intro hfrac
    have hprod : 0 < (2 * K_B) * (2 - K_B) := by
      have hden_ne : 2 - K_B ≠ 0 := sub_ne_zero.mpr h_neq2.symm
      have hsq : 0 < (2 - K_B) ^ 2 := sq_pos_of_ne_zero hden_ne
      have hmul : 0 < (2 * K_B / (2 - K_B)) * (2 - K_B) ^ 2 := mul_pos hfrac hsq
      have heq : (2 * K_B / (2 - K_B)) * (2 - K_B) ^ 2 = (2 * K_B) * (2 - K_B) := by
        field_simp [hden_ne]
      rwa [heq] at hmul
    constructor <;> nlinarith

theorem cov_dir_ghost_above_two (K_B : ℝ) (h_gt2 : 2 < K_B) :
    (2 * K_B) / (2 - K_B) < 0 := by
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)

/-! ## 3. Paper 10 No-Phantom-Crossing & `EN10` / `C09` Inflection Coincidence -/

noncomputable def wEffPaper10 (q u : ℝ) : ℝ :=
  -1 - (q / 3) * (u / (1 + u))

theorem paper10_no_phantom_crossing (q u : ℝ) (hu : 0 < u) (hq : q ≠ 0) :
    wEffPaper10 q u ≠ -1 := by
  unfold wEffPaper10
  intro h
  have h0 : (q / 3) * (u / (1 + u)) = 0 := by linarith
  have hu_pos : 0 < u / (1 + u) := div_pos hu (by linarith)
  rcases mul_eq_zero.mp h0 with hq0 | hu0
  · apply hq; linarith
  · linarith

theorem paper10_strictly_phantom_for_pos_q (q u : ℝ) (hu : 0 < u) (hq : 0 < q) :
    wEffPaper10 q u < -1 := by
  unfold wEffPaper10
  have hfac : 0 < (q / 3) * (u / (1 + u)) :=
    mul_pos (by linarith) (div_pos hu (by linarith))
  linarith

noncomputable def qDecelerationLCDM (Ωm : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Ωm - 1

theorem en10_erratum_identity (Ωm : ℝ) :
    1 - (3 / 4 : ℝ) * Ωm = (1 / 2 : ℝ) * (1 - qDecelerationLCDM Ωm) := by
  unfold qDecelerationLCDM
  ring

theorem pre_en10_misprint_off_by_one (Ωm : ℝ) :
    (1 / 2 : ℝ) * (3 - qDecelerationLCDM Ωm) - (1 - (3 / 4 : ℝ) * Ωm) = 1 := by
  unfold qDecelerationLCDM
  ring

theorem d2_inflection_coincidence (u L : ℝ) (hu : 0 < u) (hL : 0 < L) :
    (qDecelerationLCDM (u / (u + L)) = 0 ↔ u = 2 * L) ∧
    ((u - 2 * L) / (8 * (u + L) ^ 2) = 0 ↔ u = 2 * L) := by
  have huL_pos : 0 < u + L := by linarith
  have huL_ne : u + L ≠ 0 := ne_of_gt huL_pos
  have hden_ne : 8 * (u + L) ^ 2 ≠ 0 := by positivity
  constructor
  · unfold qDecelerationLCDM
    constructor
    · intro hq
      have hmul : ((3 / 2 : ℝ) * (u / (u + L)) - 1) * (2 * (u + L)) = 0 := by
        rw [hq, zero_mul]
      have hexp : ((3 / 2 : ℝ) * (u / (u + L)) - 1) * (2 * (u + L)) = u - 2 * L := by
        field_simp [huL_ne]
        ring
      linarith
    · rintro rfl
      field_simp [huL_ne]
      ring
  · rw [div_eq_zero_iff]
    constructor
    · rintro (hnum | hden)
      · linarith
      · exact absurd hden hden_ne
    · intro hu2L
      left
      linarith

/-! ## 4. Extended-Cuscuton Exact Kinetic Cancellation (`K_ψ = -6`, `C43`, `C46`) -/

/-- Spin-0 gravitational kinetic quadratic form `6 ∂Φ ∂ψ - 3 (∂Φ)^2 + (K_ψ/2)(∂ψ)^2`. -/
noncomputable def cuscutonSpin0Kinetic (K_psi dPhi dPsi : ℝ) : ℝ :=
  6 * dPhi * dPsi - 3 * dPhi ^ 2 + (K_psi / 2) * dPsi ^ 2

theorem cuscuton_square_completion (K_psi dPhi dPsi : ℝ) :
    cuscutonSpin0Kinetic K_psi dPhi dPsi =
      -3 * (dPhi - dPsi) ^ 2 + ((K_psi + 6) / 2) * dPsi ^ 2 := by
  unfold cuscutonSpin0Kinetic
  ring

/-- `2×2` `(Φ, Ψ)` gravitational spin-0 kinetic matrix `![![-3, 3], ![3, K_ψ / 2]]`. -/
noncomputable def cuscutonKineticMat (K_psi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-3, 3; 3, K_psi / 2]

theorem cuscuton_spin0_cancellation_iff (K_psi : ℝ) :
    ((∀ dPsi : ℝ, cuscutonSpin0Kinetic K_psi dPsi dPsi = 0) ↔ K_psi = -6) ∧
    (Matrix.det (cuscutonKineticMat K_psi) = 0 ↔ K_psi = -6) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h1 := h 1
      unfold cuscutonSpin0Kinetic at h1
      linarith
    · intro hK dPsi
      subst hK
      unfold cuscutonSpin0Kinetic
      ring
  · unfold cuscutonKineticMat
    rw [Matrix.det_fin_two_of]
    constructor <;> intro h <;> linarith

/-- Detuned effective sound speed squared `c_s^2 = 2 / (δ (μ_b - 1))` (`C46`). -/
noncomputable def detunedCuscutonCSq (δ μ_b : ℝ) : ℝ :=
  2 / (δ * (μ_b - 1))

theorem cuscuton_detuned_hadamard_instability (δ : ℝ) (hδ : δ ≠ 0) :
    ∃ μ₁ μ₂ : ℝ, 1 < μ₁ ∧ μ₂ < 1 ∧
      detunedCuscutonCSq δ μ₁ * detunedCuscutonCSq δ μ₂ < 0 := by
  refine ⟨2, 0, by norm_num, by norm_num, ?_⟩
  unfold detunedCuscutonCSq
  have hden1 : (2 : ℝ) - 1 = 1 := by norm_num
  have hden2 : (0 : ℝ) - 1 = -1 := by norm_num
  rw [hden1, hden2]
  have hsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have heq : (2 / (δ * 1)) * (2 / (δ * -1)) = -(4 / δ ^ 2) := by
    field_simp
    ring
  rw [heq]
  have hpos : 0 < 4 / δ ^ 2 := div_pos (by norm_num) hsq
  linarith

/-! ## 5. Minimal Single-Vector Master Action PPN Identities (`C45`) -/

noncomputable def alpha1_PPN (μ_b : ℝ) : ℝ := -8 + 8 / μ_b
noncomputable def alpha2_PPN (μ_b : ℝ) : ℝ := (1 - μ_b) / μ_b

theorem ppn_gr_limit : alpha1_PPN 1 = 0 ∧ alpha2_PPN 1 = 0 := by
  unfold alpha1_PPN alpha2_PPN
  constructor <;> norm_num

theorem ppn_ratio (μ_b : ℝ) (hμ : μ_b ≠ 0) :
    alpha1_PPN μ_b = 8 * alpha2_PPN μ_b := by
  unfold alpha1_PPN alpha2_PPN
  field_simp
  ring

/-- Linearized gravitational slip-freedom `(Φ = Ψ)` from `2 a_u Φ = K_u Ψ` holds iff `2 a_u = K_u`. -/
theorem ppn_gamma_one_iff (a_u K_u : ℝ) (ha : a_u ≠ 0) :
    (∀ Φ Ψ : ℝ, 2 * a_u * Φ = K_u * Ψ → Φ = Ψ) ↔ 2 * a_u = K_u := by
  constructor
  · intro h
    exact (h K_u (2 * a_u) (by ring)).symm
  · intro heq Φ Ψ hrel
    rw [← heq] at hrel
    have h2a : 2 * a_u ≠ 0 := mul_ne_zero two_ne_zero ha
    exact mul_left_cancel₀ h2a hrel

/-! ## 6. Polymer LQC Bounce Maximum (`C131-3`) & SdS Nariai Limit (`C133`) -/

noncomputable def lqcBounceHSq (H_crit_sq ρ ρ_c : ℝ) : ℝ :=
  H_crit_sq * (ρ / ρ_c) * (1 - ρ / ρ_c)

theorem lqc_bounce_max (H_crit_sq ρ ρ_c : ℝ)
    (hH : 0 < H_crit_sq) (hρc : 0 < ρ_c) :
    lqcBounceHSq H_crit_sq ρ ρ_c ≤ H_crit_sq / 4 ∧
    (lqcBounceHSq H_crit_sq ρ ρ_c = H_crit_sq / 4 ↔ ρ = ρ_c / 2) ∧
    lqcBounceHSq H_crit_sq 0 ρ_c = 0 ∧
    lqcBounceHSq H_crit_sq ρ_c ρ_c = 0 := by
  have hρc_ne : ρ_c ≠ 0 := ne_of_gt hρc
  have hH_ne : H_crit_sq ≠ 0 := ne_of_gt hH
  have hid : H_crit_sq / 4 - lqcBounceHSq H_crit_sq ρ ρ_c =
      H_crit_sq * (ρ / ρ_c - 1 / 2) ^ 2 := by
    unfold lqcBounceHSq
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ H_crit_sq * (ρ / ρ_c - 1 / 2) ^ 2 := by positivity
    linarith
  · constructor
    · intro h
      have h0 : H_crit_sq * (ρ / ρ_c - 1 / 2) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hHb | hsq
      · exact absurd hHb hH_ne
      · have hr : ρ / ρ_c - 1 / 2 = 0 := sq_eq_zero_iff.mp hsq
        have : ρ / ρ_c = 1 / 2 := by linarith
        rw [div_eq_iff hρc_ne] at this
        linarith
    · intro h
      subst h
      unfold lqcBounceHSq
      have hhalf : (ρ_c / 2) / ρ_c = 1 / 2 := by
        field_simp
      rw [hhalf]
      ring
  · unfold lqcBounceHSq
    simp
  · unfold lqcBounceHSq
    simp [div_self hρc_ne]

/-- Schwarzschild–de Sitter metric lapse `f(r) = 1 - 2M/r - r^2/ℓ^2`. -/
noncomputable def f_SdS (M ℓ r : ℝ) : ℝ :=
  1 - 2 * M / r - r ^ 2 / ℓ ^ 2

/-- Radial derivative `f'(r) = 2M/r^2 - 2r/ℓ^2`. -/
noncomputable def f'_SdS (M ℓ r : ℝ) : ℝ :=
  2 * M / r ^ 2 - 2 * r / ℓ ^ 2

theorem nariai_extremal_iff (M ℓ r : ℝ) (hℓ : 0 < ℓ) (hr : 0 < r) :
    (f_SdS M ℓ r = 0 ∧ f'_SdS M ℓ r = 0) ↔
      (r = ℓ / Real.sqrt 3 ∧ M = ℓ / (3 * Real.sqrt 3)) := by
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hf, hfp⟩
    unfold f_SdS at hf
    unfold f'_SdS at hfp
    have hM_eq : M = r ^ 3 / ℓ ^ 2 := by
      have h1 : 2 * M / r ^ 2 = 2 * r / ℓ ^ 2 := by linarith
      field_simp at h1 ⊢
      linarith
    have hr_sq : 3 * r ^ 2 = ℓ ^ 2 := by
      rw [hM_eq] at hf
      field_simp at hf
      linarith
    have hsr : (Real.sqrt 3 * r) ^ 2 = ℓ ^ 2 := by
      nlinarith
    have hsr_pos : 0 ≤ Real.sqrt 3 * r := by positivity
    have hℓ_nonneg : 0 ≤ ℓ := le_of_lt hℓ
    have hsr_eq : Real.sqrt 3 * r = ℓ := by
      have := congrArg Real.sqrt hsr
      rwa [Real.sqrt_sq hsr_pos, Real.sqrt_sq hℓ_nonneg] at this
    have hr_val : r = ℓ / Real.sqrt 3 := by
      rw [eq_div_iff hs3_ne]
      linarith
    have hM_val : M = ℓ / (3 * Real.sqrt 3) := by
      rw [hM_eq, hr_val]
      field_simp
      rw [hs3_sq]
    exact ⟨hr_val, hM_val⟩
  · rintro ⟨rfl, rfl⟩
    unfold f_SdS f'_SdS
    constructor
    · field_simp
      rw [hs3_sq]
      ring
    · field_simp
      rw [hs3_sq]
      ring

theorem nariai_area_ratio (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (ℓ / Real.sqrt 3) ^ 2 / ℓ ^ 2 = 1 / 3 := by
  have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs3_sq]

end

end TauCore.Pillar3

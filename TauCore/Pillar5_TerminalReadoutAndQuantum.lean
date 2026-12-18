module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 5: Stage (1) Terminal Lossy Readout, BMV Entanglement & Quantum Information

This module formalizes the terminal-readout, quantum-entanglement, and
non-isometric holographic code theorems of Tau Core
(`C38`, `C39`, `C51`, `C132`, `non-isometric-holographic-observer-benchmarks`):

1. **Auxiliary AM–GM Envelope Lemma (`Osterwalder–Schrader Two-Point Capacity`)**:
   Elementary AM–GM inequality `0 < 4x / (x + 1)^2 ≤ 1` for `x > 0`, with unit maximum iff `x = 1`.
2. **Exact BMV Partial-Transpose Determinant Factorization & PPT Threshold (`C51`, `C132`)**:
   On the locally dephased two-qubit BMV state `ρ(Δφ, V)` with `u = e^{i Δφ}`
   (`u ū = 1`, `u + ū = 2(1 - 2s^2)`),
   `256 det(ρ^{T_B}) = -(1 + 2Vs - V^2)(V^2 + 2Vs - 1)((1 - V^2)^2 + 4 V^2 s^2)`,
   proving the exact PPT entanglement threshold `V > √(1 + s^2) - s`, exact
   special values (`Δφ = π → √2 - 1`, `Δφ = π/2 → (√6 - √2)/2`), and strict
   suboptimality of the `W_2` witness (`V_PPT < V_{W_2}` for all `s > 0`).
3. **Auxiliary Rank–Nullity Dimension-Drop Lemma (`C132`)**:
   Elementary linear-algebra consequence of rank–nullity: any linear readout `V : E →ₗ[K] F`
   with `dim F < dim E` has `dim E - dim F ≤ dim(ker V)` (`64 → 8` gives `dim ker ≥ 56`).
4. **Mixture Convexity (`4 D_2 D_0 ≥ D_1^2`, `C51`) & `K_4` Lüders Contraction (`1/3`, `C38`)**:
   Exact gap identity `4 D_2 D_0 - D_1^2 = 4 w_1 w_2 s_1 s_2 (c_1 - c_2)^2 ≥ 0`
   and exact `1/3` Bloch contraction for the regular tetrahedral `K_4` POVM.
-/

namespace TauCore.Pillar5

public section

/-! ## 1. Auxiliary AM–GM Envelope Lemma (`Osterwalder–Schrader Two-Point Capacity`) -/

theorem osterwalder_schrader_pos_and_le_one (x : ℝ) (hx : 0 < x) :
    0 < (4 * x) / (x + 1) ^ 2 ∧ (4 * x) / (x + 1) ^ 2 ≤ 1 := by
  have hxp1 : 0 < x + 1 := by linarith
  have hsq_pos : 0 < (x + 1) ^ 2 := sq_pos_of_pos hxp1
  constructor
  · exact div_pos (by linarith) hsq_pos
  · rw [div_le_one hsq_pos]
    have hsos : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    linarith

theorem osterwalder_schrader_eq_one_iff (x : ℝ) :
    (4 * x) / (x + 1) ^ 2 = 1 ↔ x = 1 := by
  by_cases hxp1_ne : (x + 1) ^ 2 = 0
  · have hx_neg1 : x = -1 := by
      have : x + 1 = 0 := sq_eq_zero_iff.mp hxp1_ne
      linarith
    subst hx_neg1
    norm_num
  · rw [div_eq_one_iff_eq hxp1_ne]
    constructor
    · intro h
      have hsos : (x - 1) ^ 2 = 0 := by linarith
      have hx1 : x - 1 = 0 := sq_eq_zero_iff.mp hsos
      linarith
    · rintro rfl
      norm_num

/-! ## 2. Exact BMV Partial-Transpose Determinant & PPT Entanglement Threshold (`C51`, `C132`) -/

/-- Asymmetric-gauge pure BMV vector `(1, u, 1, 1)` (unnormalized by `1/2`). -/
def bmvPsiRaw (u : ℂ) : Fin 4 → ℂ := ![1, u, 1, 1]

/-- Conjugate row vector `(1, ū, 1, 1)`. -/
def bmvPsiDagRaw (ubar : ℂ) : Fin 4 → ℂ := ![1, ubar, 1, 1]

/-- Exact locally dephased two-qubit BMV partial-transpose matrix `ρ^{T_B}(V, Δφ)`
with `u = e^{i Δφ}`, matching `verify_bmv_ppt_threshold_and_petz.py`. -/
noncomputable def bmvRhoTB (V u ubar : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    let a : ℕ := r.val / 2
    let d : ℕ := r.val % 2
    let cb : ℕ := c.val / 2
    let b : ℕ := c.val % 2
    let i : Fin 4 := ⟨2 * a + b, by omega⟩
    let j : Fin 4 := ⟨2 * cb + d, by omega⟩
    let deg : ℕ := (if a ≠ cb then 1 else 0) + (if b ≠ d then 1 else 0)
    (bmvPsiRaw u i * bmvPsiDagRaw ubar j * V ^ deg) / 4

private lemma bmvRhoTB_explicit (V u ubar : ℂ) (hu1 : u * ubar = 1) :
    bmvRhoTB V u ubar =
      !![1 / 4, V * u / 4, V / 4, V ^ 2 * u / 4;
         V * ubar / 4, 1 / 4, V ^ 2 / 4, V * u / 4;
         V / 4, V ^ 2 / 4, 1 / 4, V / 4;
         V ^ 2 * ubar / 4, V * ubar / 4, V / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bmvRhoTB, bmvPsiRaw, bmvPsiDagRaw]
  all_goals first | ring1 | (rw [hu1]; ring1)

theorem bmv_256_det_rhoTB_factorization (V s u ubar : ℂ)
    (hu1 : u * ubar = 1) (hu2 : u + ubar = 2 * (1 - 2 * s ^ 2)) :
    256 * Matrix.det (bmvRhoTB V u ubar) =
      -(1 + 2 * V * s - V ^ 2) * (V ^ 2 + 2 * V * s - 1) *
        ((1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2) := by
  have hu_poly : u ^ 2 - 2 * (1 - 2 * s ^ 2) * u + 1 = 0 := by
    have h := congrArg (fun z : ℂ => u * z) hu2
    linear_combination h - hu1
  rw [bmvRhoTB_explicit V u ubar hu1, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  have hub : ubar = 2 * (1 - 2 * s ^ 2) - u := eq_sub_of_add_eq' hu2
  rw [hub]
  linear_combination (-V ^ 8 + 4 * V ^ 6 + 4 * V ^ 4 * s ^ 2 - 5 * V ^ 4 + 2 * V ^ 2) * hu_poly

/-- Polynomial determinant indicator over `ℝ` (`256 * det(ρ^{T_B})`). -/
noncomputable def bmvDetPoly (V s : ℝ) : ℝ :=
  -(1 + 2 * V * s - V ^ 2) * (V ^ 2 + 2 * V * s - 1) * ((1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2)

/-- Exact PPT entanglement visibility threshold `V_crit^PPT(s) = √(1 + s^2) - s`. -/
noncomputable def vCritPPT (s : ℝ) : ℝ :=
  Real.sqrt (1 + s ^ 2) - s

/-- Suboptimal two-correlator Pauli witness `W_2` threshold `V_crit^{W_2}(s) = (√(4 + s^2) - s) / 2`. -/
noncomputable def vCritW2 (s : ℝ) : ℝ :=
  (Real.sqrt (4 + s ^ 2) - s) / 2

theorem bmv_ppt_threshold_iff (V s : ℝ) (hs0 : 0 < s) (hV0 : 0 < V) (hV1 : V ≤ 1) :
    bmvDetPoly V s < 0 ↔ vCritPPT s < V := by
  unfold bmvDetPoly vCritPPT
  have h1 : 0 < 1 + 2 * V * s - V ^ 2 := by
    have hVs : 0 < 2 * V * s := by positivity
    have hVsq : V ^ 2 ≤ 1 := by nlinarith
    linarith
  have h3 : 0 < (1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2 := by positivity
  have hfac_eq :
      V ^ 2 + 2 * V * s - 1 =
        (V - (Real.sqrt (1 + s ^ 2) - s)) * (V + (Real.sqrt (1 + s ^ 2) + s)) := by
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hroot_pos : 0 < V + (Real.sqrt (1 + s ^ 2) + s) := by
    have : 0 ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_nonneg _
    linarith
  constructor
  · intro hneg
    have hprod_pos : 0 < (1 + 2 * V * s - V ^ 2) * (V ^ 2 + 2 * V * s - 1) *
        ((1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2) := by linarith
    have h2 : 0 < V ^ 2 + 2 * V * s - 1 := by
      by_contra hle
      push Not at hle
      have hbad : (1 + 2 * V * s - V ^ 2) * (V ^ 2 + 2 * V * s - 1) *
          ((1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) hle) (le_of_lt h3)
      linarith
    rw [hfac_eq] at h2
    nlinarith
  · intro hgt
    have hdiff : 0 < V - (Real.sqrt (1 + s ^ 2) - s) := by linarith
    have h2 : 0 < V ^ 2 + 2 * V * s - 1 := by
      rw [hfac_eq]
      exact mul_pos hdiff hroot_pos
    have hprod : 0 < (1 + 2 * V * s - V ^ 2) * (V ^ 2 + 2 * V * s - 1) *
        ((1 - V ^ 2) ^ 2 + 4 * V ^ 2 * s ^ 2) :=
      mul_pos (mul_pos h1 h2) h3
    linarith

theorem bmv_special_thresholds :
    vCritPPT 1 = Real.sqrt 2 - 1 ∧
    vCritPPT (Real.sqrt 2 / 2) = (Real.sqrt 6 - Real.sqrt 2) / 2 := by
  unfold vCritPPT
  constructor
  · norm_num
  · have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : 1 + (Real.sqrt 2 / 2) ^ 2 = 3 / 2 := by nlinarith
    have h3 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
      have hpos : (0 : ℝ) ≤ Real.sqrt 6 / 2 := by positivity
      have hsq : (Real.sqrt 6 / 2) ^ 2 = 3 / 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
        nlinarith
      rw [← hsq, Real.sqrt_sq hpos]
    rw [h1, h3]
    ring

theorem bmv_w2_strictly_suboptimal (s : ℝ) (hs : 0 < s) :
    vCritPPT s < vCritW2 s := by
  unfold vCritPPT vCritW2
  have h1pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h4pos : 0 < Real.sqrt (4 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hppt_pos : 0 < Real.sqrt (1 + s ^ 2) - s := by
    have : s < Real.sqrt (1 + s ^ 2) := by
      rw [Real.lt_sqrt (le_of_lt hs)]
      linarith
    linarith
  have hppt_sq : (Real.sqrt (1 + s ^ 2) - s) ^ 2 + 2 * s * (Real.sqrt (1 + s ^ 2) - s) = 1 := by
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)
    nlinarith
  have hw2_sq : ((Real.sqrt (4 + s ^ 2) - s) / 2) ^ 2 + s * ((Real.sqrt (4 + s ^ 2) - s) / 2) = 1 := by
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 + s ^ 2)
    nlinarith
  have hw2_pos : 0 < (Real.sqrt (4 + s ^ 2) - s) / 2 := by
    have : s < Real.sqrt (4 + s ^ 2) := by
      rw [Real.lt_sqrt (le_of_lt hs)]
      linarith
    linarith
  nlinarith

/-! ## 3. Auxiliary Rank–Nullity Dimension-Drop Lemma (`C132`) -/

theorem non_isometric_dim_drop_kernel_lower_bound
    (K : Type*) [Field K]
    (E : Type*) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (F : Type*) [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (V : E →ₗ[K] F) (hdrop : Module.finrank K F < Module.finrank K E) :
    Module.finrank K E - Module.finrank K F ≤ Module.finrank K (LinearMap.ker V) ∧
    0 < Module.finrank K (LinearMap.ker V) ∧
    ¬ Function.Injective V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker V
  have hle : Module.finrank K (LinearMap.range V) ≤ Module.finrank K F :=
    Submodule.finrank_le (LinearMap.range V)
  have hker_lb : Module.finrank K E - Module.finrank K F ≤ Module.finrank K (LinearMap.ker V) := by
    omega
  have hker_pos : 0 < Module.finrank K (LinearMap.ker V) := by
    omega
  have hninj : ¬ Function.Injective V := by
    intro hinj
    have hker0 : Module.finrank K (LinearMap.ker V) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    omega
  exact ⟨hker_lb, hker_pos, hninj⟩

theorem c132_64_to_8_unitarity_no_go (V : (Fin 64 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ)) :
    56 ≤ Module.finrank ℂ (LinearMap.ker V) ∧ ¬ Function.Injective V := by
  have h := non_isometric_dim_drop_kernel_lower_bound ℂ (Fin 64 → ℂ) (Fin 8 → ℂ) V (by simp)
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  exact ⟨by omega, h.2.2⟩

/-! ## 4. Mixture Convexity (`4 D_2 D_0 ≥ D_1^2`, `C51`) & `K_4` Lüders Contraction (`1/3`, `C38`) -/

theorem mixture_cauchy_schwarz_gap (w₁ w₂ s₁ s₂ c₁ c₂ : ℝ) :
    4 * (w₁ * s₁ * c₁ ^ 2 + w₂ * s₂ * c₂ ^ 2) * (w₁ * s₁ + w₂ * s₂) -
      (2 * (w₁ * s₁ * c₁ + w₂ * s₂ * c₂)) ^ 2 =
      4 * w₁ * w₂ * s₁ * s₂ * (c₁ - c₂) ^ 2 := by
  ring

theorem mixture_cauchy_schwarz_nonneg (w₁ w₂ s₁ s₂ c₁ c₂ : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    (2 * (w₁ * s₁ * c₁ + w₂ * s₂ * c₂)) ^ 2 ≤
      4 * (w₁ * s₁ * c₁ ^ 2 + w₂ * s₂ * c₂ ^ 2) * (w₁ * s₁ + w₂ * s₂) := by
  have h := mixture_cauchy_schwarz_gap w₁ w₂ s₁ s₂ c₁ c₂
  have hnonneg : 0 ≤ 4 * w₁ * w₂ * s₁ * s₂ * (c₁ - c₂) ^ 2 := by positivity
  linarith

/-- Regular tetrahedral unit Bloch vectors of the `K_4` SIC-POVM (`1/√3 · (±1, ±1, ±1)`). -/
noncomputable def tetVec : Fin 4 → Fin 3 → ℝ
  | 0 => fun k => match k with | 0 => 1 / Real.sqrt 3 | 1 => 1 / Real.sqrt 3 | 2 => 1 / Real.sqrt 3
  | 1 => fun k => match k with | 0 => 1 / Real.sqrt 3 | 1 => -1 / Real.sqrt 3 | 2 => -1 / Real.sqrt 3
  | 2 => fun k => match k with | 0 => -1 / Real.sqrt 3 | 1 => 1 / Real.sqrt 3 | 2 => -1 / Real.sqrt 3
  | 3 => fun k => match k with | 0 => -1 / Real.sqrt 3 | 1 => -1 / Real.sqrt 3 | 2 => 1 / Real.sqrt 3

theorem k4_sic_povm_tetrahedral_geometry :
    (∀ i : Fin 4, dotProduct (tetVec i) (tetVec i) = 1) ∧
    (∀ i j : Fin 4, i ≠ j → dotProduct (tetVec i) (tetVec j) = -(1 / 3 : ℝ)) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro i
    fin_cases i <;>
      · simp [dotProduct, tetVec, Fin.sum_univ_three]
        field_simp
        nlinarith [hs3]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      try exact absurd rfl hij
    all_goals
      simp [dotProduct, tetVec, Fin.sum_univ_three]
      field_simp
      nlinarith [hs3]

/-- Exact `1/3` Bloch contraction of the unselective `K_4` Lüders channel. -/
theorem k4_luders_bloch_contraction (r : Fin 3 → ℝ) :
    (1 / 4 : ℝ) • ∑ i : Fin 4, (dotProduct (tetVec i) r) • (tetVec i) = (1 / 3 : ℝ) • r := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    · simp [Fin.sum_univ_four, dotProduct, Fin.sum_univ_three, tetVec]
      field_simp
      rw [hs3]
      ring

end

end TauCore.Pillar5

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 2: 4D Yang–Mills & Lattice Gauge Orbit-Space Geometry

This module formalizes the core structural and curvature theorems underlying
the `SU(2)` 4D lattice gauge orbit-space and block-RG analyses (`C72`, `C73`,
`su2-4d-heat-kernel-block-rg`):

1. **Global Covariant Edge-Operator Identity (`D_Uᵀ D_U + C_Uᵀ C_U = 4d·I`)**:
   On ANY finite directed graph `(V, E)` and ANY orthogonal gauge transport
   `R : E → SO(3)`, `‖D_U φ‖² + ‖C_U φ‖² = 2 ∑_x (deg x) ‖φ_x‖²`, yielding
   the configuration-independent uniform bound `‖D_U φ‖² ≤ 4d ‖φ‖²` on any
   `2d`-regular torus.
2. **Root-Averaging Bochner–`Γ_2` Curvature Formula**:
   Averaging over all `N = L^d` root sites promotes single-root `2 + 1/(2d)`
   to `(1 - 2/N)(1/d) + (2/N)(1/(2d)) = (1/d)(1 - 1/N)`, strictly increasing
   with `N` toward `2 + 1/d` (`9/4 = 2.25` in `d = 4`).
3. **Minimax Schur Blocking-Kernel Weight `w_* = (8√2 - 11)/2`**:
   Exact closed-form proof that `C_Nyq(w) = (1 + 6w)^2 / (2(1 - 2w)^2)` equals `4`
   uniquely on `(0, 1/2)` at `w_*`, stays `≤ 4` on `[0, w_*]`, and spikes to `25/2 = 12.5`
   at `w = 1/4`.
4. **Octahedral Unit-Quaternion Wilson Staple Flatness**:
   On `SU(2) ≅ S^3`, the 6 octahedral staples `{±i, ±j, ±k}` sum to zero in
   the Wilson potential (`∑ Re(U s†) ≡ 0`) while the quadratic heat-kernel
   well `2(1 - u_0^2)` vanishes iff `U = ±I`.
5. **4-Clique Fernández–Procacci Independence Polynomial & `Δ = 20` Rational Hierarchy**:
   Exact expansion `(1 + 5T)^4 + T` and `20^20 / 21^21 < 19^19 / 20^20`.
-/

namespace TauCore.Pillar2

public section

/-! ## 1. Configuration-Independent Global Covariant Edge-Operator Identity -/

/-- Covariant difference operator `(D_R φ)_e = φ(src e) - R_e φ(tgt e)`. -/
def covariantDiff {V E : Type*} (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (src tgt : E → V) (φ : V → (Fin 3 → ℝ)) (e : E) : Fin 3 → ℝ :=
  φ (src e) - Matrix.mulVec (R e) (φ (tgt e))

/-- Covariant sum operator `(C_R φ)_e = φ(src e) + R_e φ(tgt e)`. -/
def covariantSum {V E : Type*} (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (src tgt : E → V) (φ : V → (Fin 3 → ℝ)) (e : E) : Fin 3 → ℝ :=
  φ (src e) + Matrix.mulVec (R e) (φ (tgt e))

private lemma orthogonal_mulVec_normSq (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.transpose * M = 1) (y : Fin 3 → ℝ) :
    dotProduct (Matrix.mulVec M y) (Matrix.mulVec M y) = dotProduct y y := by
  have h1 : dotProduct y (Matrix.mulVec (M.transpose * M) y) =
      dotProduct (Matrix.mulVec M y) (Matrix.mulVec M y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← h1, hM, Matrix.one_mulVec]

private lemma polarization_three (a b : Fin 3 → ℝ) :
    dotProduct (a - b) (a - b) + dotProduct (a + b) (a + b) =
      2 * dotProduct a a + 2 * dotProduct b b := by
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Fin.sum_univ_three]
  ring

/-- Out-degree of vertex `x` for source map `src : E → V`. -/
def outDeg {V E : Type*} [Fintype E] [DecidableEq V] (src : E → V) (x : V) : ℕ :=
  (Finset.univ.filter fun e => src e = x).card

/-- Exact global operator identity:
`‖D_R φ‖² + ‖C_R φ‖² = 2 ∑_x (outDeg src x + outDeg tgt x) ‖φ_x‖²`
for every finite directed graph `(V, E)` and every orthogonal transport family `R`. -/
theorem covariant_edge_duality_identity
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (hR : ∀ e, (R e).transpose * R e = 1)
    (src tgt : E → V) (φ : V → (Fin 3 → ℝ)) :
    (∑ e : E, (dotProduct (covariantDiff R src tgt φ e) (covariantDiff R src tgt φ e) +
               dotProduct (covariantSum R src tgt φ e) (covariantSum R src tgt φ e))) =
      2 * ∑ x : V, ((outDeg src x + outDeg tgt x : ℕ) : ℝ) * dotProduct (φ x) (φ x) := by
  have hEdge :
      ∀ e : E,
        dotProduct (covariantDiff R src tgt φ e) (covariantDiff R src tgt φ e) +
        dotProduct (covariantSum R src tgt φ e) (covariantSum R src tgt φ e) =
          2 * dotProduct (φ (src e)) (φ (src e)) +
          2 * dotProduct (φ (tgt e)) (φ (tgt e)) := by
    intro e
    unfold covariantDiff covariantSum
    rw [polarization_three, orthogonal_mulVec_normSq (R e) (hR e)]
  simp_rw [hEdge, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hFib : ∀ (m : E → V),
      (∑ e : E, dotProduct (φ (m e)) (φ (m e))) =
        ∑ x : V, ((outDeg m x : ℕ) : ℝ) * dotProduct (φ x) (φ x) := by
    intro m
    calc
      (∑ e : E, dotProduct (φ (m e)) (φ (m e)))
          = ∑ x : V, ∑ e ∈ Finset.univ.filter (fun e => m e = x),
              dotProduct (φ (m e)) (φ (m e)) := by
            symm
            exact Finset.sum_fiberwise (Finset.univ : Finset E) m
              (fun e => dotProduct (φ (m e)) (φ (m e)))
      _ = ∑ x : V, ∑ _e ∈ Finset.univ.filter (fun e => m e = x),
              dotProduct (φ x) (φ x) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e he => ?_
            rw [(Finset.mem_filter.mp he).2]
      _ = ∑ x : V, ((outDeg m x : ℕ) : ℝ) * dotProduct (φ x) (φ x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [outDeg, nsmul_eq_mul]
  rw [hFib src, hFib tgt]
  simp_rw [Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

/-- On any `2d`-regular periodic graph/torus, `‖D_R φ‖² ≤ 4d ‖φ‖²` holds uniformly
for all gauge configurations `R` and all fields `φ`. -/
theorem covariant_edge_laplacian_upper_bound
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (hR : ∀ e, (R e).transpose * R e = 1)
    (src tgt : E → V) (d : ℕ) (hreg : ∀ x : V, outDeg src x + outDeg tgt x = 2 * d)
    (φ : V → (Fin 3 → ℝ)) :
    (∑ e : E, dotProduct (covariantDiff R src tgt φ e) (covariantDiff R src tgt φ e)) ≤
      4 * (d : ℝ) * ∑ x : V, dotProduct (φ x) (φ x) := by
  have hid := covariant_edge_duality_identity R hR src tgt φ
  have hCnonneg :
      0 ≤ ∑ e : E, dotProduct (covariantSum R src tgt φ e) (covariantSum R src tgt φ e) := by
    refine Finset.sum_nonneg fun e _ => ?_
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsum :
      (∑ e : E, dotProduct (covariantDiff R src tgt φ e) (covariantDiff R src tgt φ e)) ≤
        2 * ∑ x : V, ((outDeg src x + outDeg tgt x : ℕ) : ℝ) * dotProduct (φ x) (φ x) := by
    rw [← hid, Finset.sum_add_distrib]
    linarith
  have hregReal :
      (2 * ∑ x : V, ((outDeg src x + outDeg tgt x : ℕ) : ℝ) * dotProduct (φ x) (φ x)) =
        4 * (d : ℝ) * ∑ x : V, dotProduct (φ x) (φ x) := by
    have hr : ∀ x : V, ((outDeg src x + outDeg tgt x : ℕ) : ℝ) = 2 * (d : ℝ) := by
      intro x
      exact_mod_cast hreg x
    simp_rw [hr, mul_assoc, ← Finset.mul_sum]
    ring
  linarith

/-! ## 2. Root-Averaging Bochner–`Γ_2` Curvature Theorem -/

/-- Root-averaged Bochner–`Γ_2` bound `2 + (1/d)(1 - 1/N)` for `N = L^d`. -/
noncomputable def orbitSpaceGamma2Bound (d N : ℝ) : ℝ :=
  2 + (1 / d) * (1 - 1 / N)

theorem root_averaging_coeff (d N : ℝ) (hd : d ≠ 0) (hN : N ≠ 0) :
    (1 - 2 / N) * (1 / d) + (2 / N) * (1 / (2 * d)) = (1 / d) * (1 - 1 / N) := by
  field_simp
  ring

theorem orbit_space_gamma2_bound_range (d N : ℝ) (hd : 0 < d) (hN : 2 ≤ N) :
    2 + 1 / (2 * d) ≤ orbitSpaceGamma2Bound d N ∧
    orbitSpaceGamma2Bound d N < 2 + 1 / d := by
  unfold orbitSpaceGamma2Bound
  have hNpos : 0 < N := by linarith
  have h1 : 1 / N ≤ 1 / 2 := by
    rw [one_div_le_one_div hNpos (by norm_num)]
    exact hN
  have h2 : 0 < 1 / N := one_div_pos.mpr hNpos
  have hd_inv : 0 < 1 / d := one_div_pos.mpr hd
  constructor
  · have hleft : 2 + 1 / (2 * d) = 2 + (1 / d) * (1 - 1 / 2) := by
      field_simp
      ring
    rw [hleft]
    nlinarith
  · nlinarith

theorem orbit_space_gamma2_bound_strictMono (d N₁ N₂ : ℝ)
    (hd : 0 < d) (hN₁ : 0 < N₁) (hlt : N₁ < N₂) :
    orbitSpaceGamma2Bound d N₁ < orbitSpaceGamma2Bound d N₂ := by
  unfold orbitSpaceGamma2Bound
  have hN₂ : 0 < N₂ := lt_trans hN₁ hlt
  have hinv : 1 / N₂ < 1 / N₁ := (one_div_lt_one_div hN₂ hN₁).mpr hlt
  have hd_inv : 0 < 1 / d := one_div_pos.mpr hd
  nlinarith

theorem orbit_space_gamma2_exact_benchmarks :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      |orbitSpaceGamma2Bound 4 N - 9 / 4| < ε) ∧
    orbitSpaceGamma2Bound 2 4 = 19 / 8 := by
  constructor
  · intro ε hε
    refine ⟨1 / (2 * ε), by positivity, fun N hN => ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
    unfold orbitSpaceGamma2Bound
    have hdiff : 2 + (1 / 4 : ℝ) * (1 - 1 / N) - 9 / 4 = -(1 / (4 * N)) := by
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have h1 : 2 ≤ 4 * ε * N := by
      have hm := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 4 * ε)
      have hmul : 4 * ε * (1 / (2 * ε)) = 2 := by
        field_simp
        ring
      linarith
    rw [div_lt_iff₀ (by positivity : 0 < 4 * N)]
    linarith
  · unfold orbitSpaceGamma2Bound
    norm_num

/-! ## 3. Minimax Schur Blocking-Kernel Weight `w_* = (8√2 - 11)/2` -/

/-- Nyquist Schur blocking multiplier `C_Nyq(w) = (1 + 6w)^2 / (2(1 - 2w)^2)`. -/
noncomputable def C_nyq (w : ℝ) : ℝ :=
  (1 + 6 * w) ^ 2 / (2 * (1 - 2 * w) ^ 2)

/-- Exact minimax Schur staple weight `w_* = (8√2 - 11)/2`. -/
noncomputable def w_star : ℝ :=
  (8 * Real.sqrt 2 - 11) / 2

private lemma sqrt2_tight_bounds :
    (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem w_star_in_unit_quarter : 0 < w_star ∧ w_star < 1 / 4 := by
  have ⟨hlo, hhi⟩ := sqrt2_tight_bounds
  unfold w_star
  constructor <;> linarith

theorem C_nyq_at_w_star : C_nyq w_star = 4 := by
  have hden_pos : 0 < 1 - 2 * w_star := by
    have := w_star_in_unit_quarter.2
    linarith
  have hden_ne : 2 * (1 - 2 * w_star) ^ 2 ≠ 0 := by positivity
  unfold C_nyq
  rw [div_eq_iff hden_ne]
  unfold w_star
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem C_nyq_at_quarter : C_nyq (1 / 4 : ℝ) = 25 / 2 := by
  unfold C_nyq
  norm_num

theorem C_nyq_eq_four_iff (w : ℝ) (hw0 : 0 < w) (hw_half : w < 1 / 2) :
    C_nyq w = 4 ↔ w = w_star := by
  have hden_pos : 0 < 1 - 2 * w := by linarith
  have hden_ne : 2 * (1 - 2 * w) ^ 2 ≠ 0 := by positivity
  unfold C_nyq
  rw [div_eq_iff hden_ne]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly : (1 + 6 * w) ^ 2 - 4 * (2 * (1 - 2 * w) ^ 2) =
      4 * (w - w_star) * (w + (11 + 8 * Real.sqrt 2) / 2) := by
    unfold w_star
    nlinarith
  have ⟨hlo, _⟩ := sqrt2_tight_bounds
  have hfac_pos : 0 < w + (11 + 8 * Real.sqrt 2) / 2 := by linarith
  constructor
  · intro h
    have h0 : 4 * (w - w_star) * (w + (11 + 8 * Real.sqrt 2) / 2) = 0 := by linarith
    have hmul : (w - w_star) * (w + (11 + 8 * Real.sqrt 2) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hw | hbad
    · linarith
    · linarith
  · intro h
    subst h
    have : 4 * (w_star - w_star) * (w_star + (11 + 8 * Real.sqrt 2) / 2) = 0 := by ring
    linarith

theorem C_nyq_le_four_on_Icc (w : ℝ) (hw0 : 0 ≤ w) (hw_star : w ≤ w_star) :
    C_nyq w ≤ 4 := by
  have ⟨_, hws_lt⟩ := w_star_in_unit_quarter
  have hden_pos : 0 < 1 - 2 * w := by linarith
  have hden_sq_pos : 0 < 2 * (1 - 2 * w) ^ 2 := by positivity
  unfold C_nyq
  rw [div_le_iff₀ hden_sq_pos]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly : (1 + 6 * w) ^ 2 - 4 * (2 * (1 - 2 * w) ^ 2) =
      4 * (w - w_star) * (w + (11 + 8 * Real.sqrt 2) / 2) := by
    unfold w_star
    nlinarith
  have ⟨hlo, _⟩ := sqrt2_tight_bounds
  have hnonpos : 4 * (w - w_star) * (w + (11 + 8 * Real.sqrt 2) / 2) ≤ 0 := by
    have h1 : w - w_star ≤ 0 := by linarith
    have h2 : 0 < w + (11 + 8 * Real.sqrt 2) / 2 := by linarith
    nlinarith
  linarith

/-! ## 4. Octahedral Unit-Quaternion Wilson Staple Flatness -/

/-- Quaternion inner product `Re(u s†) = (1/2) Re Tr(U S†)` on `SU(2) ≅ S^3`. -/
def qReMulConj (u s : Fin 4 → ℝ) : ℝ :=
  u 0 * s 0 + u 1 * s 1 + u 2 * s 2 + u 3 * s 3

/-- The 6 octahedral unit-quaternion staples `{±i, ±j, ±k}`. -/
def octahedralStaples : List (Fin 4 → ℝ) :=
  [ ![0,  1,  0,  0], ![0, -1,  0,  0],
    ![0,  0,  1,  0], ![0,  0, -1,  0],
    ![0,  0,  0,  1], ![0,  0,  0, -1] ]

theorem octahedral_wilson_staple_identically_zero (u : Fin 4 → ℝ) :
    (octahedralStaples.map (qReMulConj u)).sum = 0 := by
  simp [octahedralStaples, qReMulConj]

theorem octahedral_quadratic_well (u : Fin 4 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) :
    (octahedralStaples.map (fun s => (qReMulConj u s) ^ 2)).sum =
      2 * (1 - u 0 ^ 2) := by
  simp [octahedralStaples, qReMulConj]
  linarith [hu]

theorem octahedral_poles_min_iff (u : Fin 4 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) :
    (octahedralStaples.map (fun s => (qReMulConj u s) ^ 2)).sum = 0 ↔
      (u 0 = 1 ∨ u 0 = -1) := by
  rw [octahedral_quadratic_well u hu]
  constructor
  · intro h
    have hsq : u 0 ^ 2 = 1 := by linarith
    have hfac : (u 0 - 1) * (u 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-! ## 5. 4-Clique FP Polynomial & `Δ = 20` Convergence Threshold Hierarchy -/

theorem fp_4clique_polynomial_identity (T : ℝ) :
    (1 + 5 * T) ^ 4 + T = 1 + 21 * T + 150 * T ^ 2 + 500 * T ^ 3 + 625 * T ^ 4 := by
  ring

/-- For `Δ = 20`, Dobrushin `20^20 / 21^21` is strictly below Shearer's tree threshold `19^19 / 20^20`. -/
theorem delta20_dobrushin_lt_shearer :
    ((20 : ℚ) ^ 20) / (21 ^ 21) < ((19 : ℚ) ^ 19) / (20 ^ 20) := by
  norm_num

end

end TauCore.Pillar2

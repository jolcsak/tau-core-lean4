module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 1: Stage (-1) Carrier, Stage (0) Morphological Parent Body, and 4D `D_4` Lattice

This module formalizes the foundational structural and lattice-geometric theorems
of Tau Core (Claims `C01`, `C21`, `C25`, `C76-A`, `C93`, `C101`):

1. **Euler–Pareto Minimality of `K_4` (`C01`)**: Among closed orientable triangulated
   surfaces (`g ≥ 0`, `F ≥ 4`, simple 1-skeleton), `(V, E, F) = (4, 6, 4)` is the
   strict componentwise minimum.
2. **Stage (-1) `S_4`-Invariant `K_4` Chung Normalized Laplacian (`C25`)**:
   `L_chung = (4/3) P_⊥`, `(4/3)`-scaled idempotency, constant kernel, trace `4`,
   and full `S_4` permutation invariance.
3. **Stage (0) Seed-Induced `S_4 -> S_3` Symmetry Breaking (`C76-A`)**:
   The linearized response spectrum `H_b(u) = diag(1+u, 1+5u, 1+4u, 1+4u)` is
   strictly positive-definite for all `u > 0`, splits `1 + 3 -> 1 + (1 + 2)` under
   any positive seed load `u > 0`, and its rational denominator structure at `u = 1/4`
   excludes prime `13`.
4. **4D `D_4` Root System Isotropy & Reflection-Positivity Plane Non-Crossing (`C21`, `C93`)**:
   Exact 2nd-order and 4th-order isotropy of the 24 `D_4` roots (contrasted with
   hypercubic `Z^4` anisotropy) and non-crossing of coordinate hyperplanes `x_μ = 0`.
-/

namespace TauCore.Pillar1

public section

/-! ## 1. Euler–Pareto Minimality of `K_4` (`C01`) -/

/-- Closed orientable triangulated 2-complex with simple 1-skeleton and `F ≥ 4`. -/
structure AdmissibleTriangulation where
  V : ℤ
  E : ℤ
  F : ℤ
  g : ℤ
  vertices_pos : 1 ≤ V
  genus_nonneg : 0 ≤ g
  faces_nondeg : 4 ≤ F
  edge_face_inc : 3 * F = 2 * E
  euler_poincare : V - E + F = 2 - 2 * g
  simple_graph : 2 * E ≤ V * (V - 1)

theorem k4_admissible_f_relations (T : AdmissibleTriangulation) :
    T.E = 3 * T.V - 6 + 6 * T.g ∧ T.F = 2 * T.V - 4 + 4 * T.g := by
  have hinc := T.edge_face_inc
  have heul := T.euler_poincare
  constructor <;> omega

theorem k4_euler_pareto_lower_bound (T : AdmissibleTriangulation) :
    4 ≤ T.V ∧ 6 ≤ T.E ∧ 4 ≤ T.F := by
  have ⟨hE, hF⟩ := k4_admissible_f_relations T
  have hVpos := T.vertices_pos
  have hsim := T.simple_graph
  have hg := T.genus_nonneg
  have hF4 := T.faces_nondeg
  have hV4 : 4 ≤ T.V := by
    by_contra! hVlt4
    interval_cases T.V <;> nlinarith
  refine ⟨hV4, ?_, hF4⟩
  omega

theorem k4_strict_pareto_uniqueness (T : AdmissibleTriangulation)
    (h_not_k4 : ¬(T.V = 4 ∧ T.g = 0)) :
    5 ≤ T.V ∧ 9 ≤ T.E ∧ 6 ≤ T.F := by
  have ⟨hE, hF⟩ := k4_admissible_f_relations T
  have ⟨hV4, _, _⟩ := k4_euler_pareto_lower_bound T
  have hg := T.genus_nonneg
  have hsim := T.simple_graph
  by_cases hg0 : T.g = 0
  · have hVne4 : T.V ≠ 4 := fun hv => h_not_k4 ⟨hv, hg0⟩
    have hV5 : 5 ≤ T.V := by omega
    refine ⟨hV5, ?_, ?_⟩ <;> omega
  · have hg1 : 1 ≤ T.g := by omega
    have hV7 : 7 ≤ T.V := by
      by_contra! hVlt7
      interval_cases T.V <;> nlinarith
    refine ⟨by omega, by omega, by omega⟩

/-! ## 2. Stage (-1) `S_4`-Invariant `K_4` Chung Normalized Laplacian (`C25`) -/

/-- Normalized graph Laplacian of the complete graph `K_4` over `ℚ`. -/
def k4ChungLaplacian : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => if i = j then 1 else -(1 / 3 : ℚ)

/-- Centered orthogonal projection `P_⊥ = I_4 - (1/4) J_4` on `ℚ^4`. -/
def k4CenteredProj : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => if i = j then (3 / 4 : ℚ) else -(1 / 4 : ℚ)

theorem k4_chung_eq_four_thirds_proj :
    k4ChungLaplacian = (4 / 3 : ℚ) • k4CenteredProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [k4ChungLaplacian, k4CenteredProj] <;> norm_num

theorem k4_chung_idempotent_scaled :
    k4ChungLaplacian * k4ChungLaplacian = (4 / 3 : ℚ) • k4ChungLaplacian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [k4ChungLaplacian, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem k4_chung_kernel_ones :
    Matrix.mulVec k4ChungLaplacian (fun _ => (1 : ℚ)) = 0 := by
  ext i
  fin_cases i <;>
    simp [k4ChungLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

theorem k4_chung_trace :
    Matrix.trace k4ChungLaplacian = 4 := by
  simp [k4ChungLaplacian, Matrix.trace]

theorem k4_chung_perm_invariant (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    k4ChungLaplacian (σ i) (σ j) = k4ChungLaplacian i j := by
  simp [k4ChungLaplacian, σ.injective.eq_iff]

/-! ## 3. Stage (0) Seed-Induced `S_4 -> S_3` Morphological Spectrum (`C76-A`) -/

/-- Eigenvalue profile of `H_b(u) = I_4 + u · diag(1, 5, 4, 4)`. -/
def stage0HbDiag (u : ℝ) : Fin 4 → ℝ :=
  ![1 + u, 1 + 5 * u, 1 + 4 * u, 1 + 4 * u]

theorem stage0_Hb_pos_def (u : ℝ) (hu : 0 < u) (i : Fin 4) :
    0 < stage0HbDiag u i := by
  fin_cases i <;> dsimp [stage0HbDiag] <;> linarith

theorem stage0_seed_symmetry_breaking_base :
    ∀ i : Fin 4, stage0HbDiag 0 i = 1 := by
  intro i
  fin_cases i <;> simp [stage0HbDiag]

theorem stage0_seed_symmetry_breaking (u : ℝ) (hu : 0 < u) :
    stage0HbDiag u 0 < stage0HbDiag u 2 ∧
    stage0HbDiag u 2 = stage0HbDiag u 3 ∧
    stage0HbDiag u 2 < stage0HbDiag u 1 := by
  dsimp [stage0HbDiag]
  refine ⟨by linarith, rfl, by linarith⟩

theorem stage0_Hb_quarter_exact :
    stage0HbDiag (1 / 4 : ℝ) 0 = 5 / 4 ∧
    stage0HbDiag (1 / 4 : ℝ) 1 = 9 / 4 ∧
    stage0HbDiag (1 / 4 : ℝ) 2 = 2 ∧
    stage0HbDiag (1 / 4 : ℝ) 3 = 2 ∧
    (∀ a b : ℕ, ¬ ((13 : ℤ) ∣ ((2 ^ a * 3 ^ b : ℕ) : ℤ))) := by
  dsimp [stage0HbDiag]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b hdiv
  have hnat : 13 ∣ 2 ^ a * 3 ^ b := Int.ofNat_dvd.mp hdiv
  have hp : Nat.Prime 13 := by decide
  rcases hp.dvd_mul.mp hnat with ha | hb
  · have h2 : 13 ∣ 2 := hp.dvd_of_dvd_pow ha
    omega
  · have h3 : 13 ∣ 3 := hp.dvd_of_dvd_pow hb
    omega

/-! ## 4. 4D `D_4` Root System `O(a^4)` Isotropy & OS Plane Non-Crossing (`C21`, `C93`) -/

/-- Explicit list of all 24 root vectors `(±1, ±1, 0, 0)` (and permutations) of `D_4`. -/
def d4Roots : List (Fin 4 → ℤ) :=
  [ ![ 1,  1,  0,  0], ![ 1, -1,  0,  0], ![-1,  1,  0,  0], ![-1, -1,  0,  0],
    ![ 1,  0,  1,  0], ![ 1,  0, -1,  0], ![-1,  0,  1,  0], ![-1,  0, -1,  0],
    ![ 1,  0,  0,  1], ![ 1,  0,  0, -1], ![-1,  0,  0,  1], ![-1,  0,  0, -1],
    ![ 0,  1,  1,  0], ![ 0,  1, -1,  0], ![ 0, -1,  1,  0], ![ 0, -1, -1,  0],
    ![ 0,  1,  0,  1], ![ 0,  1,  0, -1], ![ 0, -1,  0,  1], ![ 0, -1,  0, -1],
    ![ 0,  0,  1,  1], ![ 0,  0,  1, -1], ![ 0,  0, -1,  1], ![ 0,  0, -1, -1] ]

/-- The 8 hypercubic nearest-neighbor directions of `Z^4`. -/
def z4Dirs : List (Fin 4 → ℤ) :=
  [ ![ 1, 0, 0, 0], ![-1, 0, 0, 0],
    ![ 0, 1, 0, 0], ![ 0,-1, 0, 0],
    ![ 0, 0, 1, 0], ![ 0, 0,-1, 0],
    ![ 0, 0, 0, 1], ![ 0, 0, 0,-1] ]

theorem d4Roots_length : d4Roots.length = 24 := by
  decide

theorem d4Roots_nodup : d4Roots.Nodup := by
  decide

theorem d4Roots_norm_sq :
    ∀ r ∈ d4Roots, (∑ μ : Fin 4, (r μ) ^ 2) = 2 := by
  decide

theorem d4Roots_second_order_isotropy :
    ∀ μ ν : Fin 4,
      (d4Roots.map (fun r => r μ * r ν)).sum = if μ = ν then 12 else 0 := by
  decide

theorem d4Roots_fourth_order_isotropy :
    ∀ μ ν ρ σ : Fin 4,
      (d4Roots.map (fun r => r μ * r ν * r ρ * r σ)).sum =
        4 * ((if μ = ν ∧ ρ = σ then 1 else 0) +
             (if μ = ρ ∧ ν = σ then 1 else 0) +
             (if μ = σ ∧ ν = ρ then 1 else 0)) := by
  decide

theorem z4_fourth_order_anisotropic :
    (z4Dirs.map (fun r => r 0 * r 0 * r 0 * r 0)).sum = 2 ∧
    (z4Dirs.map (fun r => r 0 * r 0 * r 1 * r 1)).sum = 0 := by
  decide

theorem d4Roots_coord_abs_le_one :
    ∀ r ∈ d4Roots, ∀ μ : Fin 4, |r μ| ≤ 1 := by
  decide

/-- No `D_4` root step can jump strictly across a coordinate hyperplane `x_μ = 0`. -/
theorem d4_no_axis_hyperplane_crossing (x r : Fin 4 → ℤ) (hr : r ∈ d4Roots)
    (μ : Fin 4) (hx : x μ ≤ 0) (hx' : 0 ≤ x μ + r μ) :
    x μ = 0 ∨ x μ + r μ = 0 := by
  have hbound : |r μ| ≤ 1 := d4Roots_coord_abs_le_one r hr μ
  rw [abs_le] at hbound
  omega

end

end TauCore.Pillar1

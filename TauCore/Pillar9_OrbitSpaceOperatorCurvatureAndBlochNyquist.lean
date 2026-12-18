module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# Pillar 9: Operator-Level Orbit-Space Bakry–Émery Curvature & Exact `4×64` Bloch–Nyquist Schur Kernel

This module extends Pillar 2 (`TauCore.Pillar2`) from scalar curvature identities to the
full operator-level Riemannian submersion and Bloch-momentum proofs underlying
`su2-4d-heat-kernel-block-rg` (`C72`, Appendices A–B):

1. **Elementary Loewner Inverse Bound over `ℝ` (`symm_psd_cauchy_schwarz`, `loewner_inverse_lower_bound`)**:
   If a finite symmetric matrix `M` satisfies `0 ≤ vᵀ M v ≤ c ‖v‖²` (`c > 0`) and `M Minv = 1`,
   then `yᵀ Minv y ≥ (1/c) ‖y‖²` for every vector `y`.
2. **Exact `ℝ³` Killing-Norm Identity & Per-Edge `C_Uᵀ` Norm**:
   - `‖X × w‖² = ∑_{k=0}^2 ⟨e_k × X, w⟩²` and `∑_{k=0}^2 ‖e_k × X‖² = 2 ‖X‖²`.
   - For any loopless edge `e = (u, v)` (`u ≠ v`) and orthogonal `R_e ∈ O(3)`:
     `‖C_Uᵀ(n ⊗ δ_e)‖² = (if u ≠ x₀ ∧ v ≠ x₀ then 2 else 1) ‖n‖²`.
3. **Full Operator-Level Orbit-Space Bochner–`Γ_2` Curvature Theorem**:
   - On any `2d`-regular loopless finite graph `(V, E)` with orthogonal `R_e`, the based
     gauge Laplacian `M_{U,x₀} = D_{U,x₀}ᵀ D_{U,x₀}` obeys `M_{U,x₀} ⪯ 4d I`.
   - Consequently `Ric_BE^{A/G_*}(X, X) ≥ ∑_e (2 + c(e; x₀)) ‖X_e‖² ≥ (2 + 1/(2d)) ‖X‖²`,
     and averaging over all `N = |V| ≥ 2` root sites yields `(2 + (1/d)(1 - 1/N)) ‖X‖²`.
4. **Exact Rational Submersion Spectra**:
   - Single 2D plaquette (`N_s = 4, N_e = 4`): exact `‖A‖² = 5/2`, `‖T‖² = 1`, `Ric_BE = 8`.
   - Flat 2D `L = 2` periodic torus (`N_s = 4, N_e = 8`): exact `5D` horizontal spectrum
     `{7/2, 7/2, 5, 15/2, 15/2}` and global variational lower bound `hᵀ R_flat h ≥ (7/2) ‖h‖² > 19/8`.
5. **Exact `4 × 64` Bloch–Nyquist Schur Kernel (`C_Nyq(w)`)**:
   At the 4D Nyquist corner `k₀ = (π/2, π/2, π/2, π/2)`, `J_K(w) D_f = (-1/2) 1_{4×16}`
   (exact linearized gauge covariance) and `P_c J_K(w) J_K(w)† P_c = [2(1-2w)²/(1+6w)²] P_c`.
-/

namespace TauCore.Pillar9

public section

open scoped BigOperators
open Matrix

/-! ## 1. Elementary Symmetric Loewner Inverse Bound over `ℝ` -/

private lemma symm_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hSymm : M.transpose = M) (x y : ι → ℝ) :
    dotProduct y (M.mulVec x) = dotProduct x (M.mulVec y) := by
  calc
    dotProduct y (M.mulVec x)
        = dotProduct (Matrix.vecMul y M) x := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct (M.transpose.mulVec y) x := by
          rw [← Matrix.mulVec_transpose]
    _ = dotProduct (M.mulVec y) x := by rw [hSymm]
    _ = dotProduct x (M.mulVec y) := dotProduct_comm _ _

/-- Cauchy–Schwarz inequality for any symmetric positive semidefinite matrix `M : Matrix ι ι ℝ`. -/
theorem symm_psd_cauchy_schwarz {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hSymm : M.transpose = M)
    (hPsd : ∀ v : ι → ℝ, 0 ≤ dotProduct v (M.mulVec v))
    (x y : ι → ℝ) :
    (dotProduct x (M.mulVec y)) ^ 2 ≤
      dotProduct x (M.mulVec x) * dotProduct y (M.mulVec y) := by
  have hcross : dotProduct y (M.mulVec x) = dotProduct x (M.mulVec y) :=
    symm_dotProduct_mulVec M hSymm x y
  have hquad : ∀ t : ℝ,
      0 ≤ dotProduct x (M.mulVec x) + 2 * t * dotProduct x (M.mulVec y) +
        t ^ 2 * dotProduct y (M.mulVec y) := by
    intro t
    have hv := hPsd (x + t • y)
    have hexp :
        dotProduct (x + t • y) (M.mulVec (x + t • y)) =
          dotProduct x (M.mulVec x) +
          t * dotProduct x (M.mulVec y) +
          t * dotProduct y (M.mulVec x) +
          t ^ 2 * dotProduct y (M.mulVec y) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexp, hcross] at hv
    linarith
  set a := dotProduct x (M.mulVec x)
  set b := dotProduct x (M.mulVec y)
  set c := dotProduct y (M.mulVec y)
  have hc_nonneg : 0 ≤ c := hPsd y
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
  · have hb0 : b = 0 := by
      by_contra hbne
      have hbad := hquad (-(a + 1) / (2 * b))
      have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * c = -1 := by
        rw [← hc0]
        field_simp [hbne]
        ring
      linarith
    have ha_nonneg : 0 ≤ a := hPsd x
    rw [hb0, ← hc0]
    norm_num
  · have hmin := hquad (-b / c)
    have hsimp : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [ne_of_gt hcpos]
      ring
    rw [hsimp] at hmin
    have hnum : 0 ≤ a * c - b ^ 2 :=
      (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hcpos))
    linarith

/-- Symmetric Loewner inversion: if `0 ≤ M ⪯ c I` (`c > 0`) and `M * Minv = 1`,
then `(1 / c) ‖y‖² ≤ yᵀ Minv y` for every `y : ι → ℝ`. -/
theorem loewner_inverse_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M Minv : Matrix ι ι ℝ) (hSymm : M.transpose = M)
    (hMinvR : M * Minv = 1)
    (c : ℝ) (hc : 0 < c)
    (hPsd : ∀ v : ι → ℝ, 0 ≤ dotProduct v (M.mulVec v))
    (hUpper : ∀ v : ι → ℝ, dotProduct v (M.mulVec v) ≤ c * dotProduct v v)
    (y : ι → ℝ) :
    (1 / c) * dotProduct y y ≤ dotProduct y (Minv.mulVec y) := by
  let u : ι → ℝ := Minv.mulVec y
  have hMu : M.mulVec u = y := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hMinvR, Matrix.one_mulVec]
  have hcs := symm_psd_cauchy_schwarz M hSymm hPsd u y
  have hcross : dotProduct u (M.mulVec y) = dotProduct y y := by
    rw [symm_dotProduct_mulVec M hSymm y u, hMu]
  have hquad_u : dotProduct u (M.mulVec u) = dotProduct y (Minv.mulVec y) := by
    rw [hMu]
    exact dotProduct_comm u y
  have hy_nonneg : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases eq_or_lt_of_le hy_nonneg with hy0 | hypos
  · rw [← hy0, mul_zero, ← hquad_u]
    exact hPsd u
  · have hup := hUpper y
    have hmul : (dotProduct y y) ^ 2 ≤ dotProduct y (Minv.mulVec y) * (c * dotProduct y y) := by
      have h1 : (dotProduct y y) ^ 2 ≤ dotProduct y (Minv.mulVec y) * dotProduct y (M.mulVec y) := by
        simpa [hcross, hquad_u] using hcs
      have hminv_nn : 0 ≤ dotProduct y (Minv.mulVec y) := by
        rw [← hquad_u]
        exact hPsd u
      exact le_trans h1 (mul_le_mul_of_nonneg_left hup hminv_nn)
    have hdiv : dotProduct y y ≤ c * dotProduct y (Minv.mulVec y) := by
      nlinarith
    rw [one_div_mul_eq_div, div_le_iff₀ hc]
    linarith

/-! ## 2. `ℝ³` Cross-Product Killing-Norm Identity & Per-Edge `C_Uᵀ` Norm -/

/-- Cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Standard orthonormal basis vector `e_k` of `ℝ³`. -/
def e3 (k : Fin 3) : Fin 3 → ℝ := fun i => if i = k then 1 else 0

/-- Exact Killing-norm identity on `so(3) ≅ ℝ³`:
`‖X × w‖² = ∑_k ⟨e_k × X, w⟩²` and `∑_k ‖e_k × X‖² = 2 ‖X‖²`. -/
theorem cross_norm_sq_eq_triple_basis_sum (X w : Fin 3 → ℝ) :
    dotProduct (cross3 X w) (cross3 X w) =
      ∑ k : Fin 3, (dotProduct (cross3 (e3 k) X) w) ^ 2 ∧
    ∑ k : Fin 3, dotProduct (cross3 (e3 k) X) (cross3 (e3 k) X) =
      2 * dotProduct X X := by
  constructor
  · simp only [dotProduct, cross3, e3, Fin.sum_univ_three]
    norm_num
    ring
  · simp only [dotProduct, cross3, e3, Fin.sum_univ_three]
    norm_num
    ring

/-- Vertices excluding the fixed gauge-fixing root site `x₀`. -/
abbrev BasedV (V : Type*) (x₀ : V) := { x : V // x ≠ x₀ }

local instance instFintypeBasedV {V : Type*} [Fintype V] [DecidableEq V] (x₀ : V) :
    Fintype (BasedV V x₀) :=
  Subtype.fintype (fun x => x ≠ x₀)

/-- Single-edge column `C_Uᵀ (n ⊗ δ_e)` restricted to `BasedV V x₀ × Fin 3`. -/
def edgeVecC {V E : Type*} [DecidableEq V] (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (src tgt : E → V) (x₀ : V) (e : E) (n : Fin 3 → ℝ) :
    BasedV V x₀ × Fin 3 → ℝ :=
  fun p =>
    (if src e = p.1.1 then n p.2 else 0) +
    (if tgt e = p.1.1 then Matrix.mulVec (R e).transpose n p.2 else 0)

private lemma orthogonal_transpose_mulVec_normSq (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hMt : M * M.transpose = 1) (n : Fin 3 → ℝ) :
    dotProduct (Matrix.mulVec M.transpose n) (Matrix.mulVec M.transpose n) = dotProduct n n := by
  have h1 : dotProduct n (Matrix.mulVec (M * M.transpose) n) =
      dotProduct (Matrix.mulVec M.transpose n) (Matrix.mulVec M.transpose n) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [← h1, hMt, Matrix.one_mulVec]

/-- For any loopless edge `e` (`src e ≠ tgt e`) and orthogonal transport `R_e` (`R_e R_eᵀ = 1`),
`‖C_Uᵀ (n ⊗ δ_e)‖²` is `2 ‖n‖²` when `e` avoids `x₀` and `1 ‖n‖²` when `e` touches `x₀`. -/
theorem per_edge_C_transpose_norm_sq {V E : Type*} [Fintype V] [DecidableEq V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (hRt : ∀ e, R e * (R e).transpose = 1)
    (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (x₀ : V) (e : E) (n : Fin 3 → ℝ) :
    dotProduct (edgeVecC R src tgt x₀ e n) (edgeVecC R src tgt x₀ e n) =
      (if src e ≠ x₀ ∧ tgt e ≠ x₀ then (2 : ℝ) else 1) * dotProduct n n := by
  let Rn := Matrix.mulVec (R e).transpose n
  have hRn : dotProduct Rn Rn = dotProduct n n :=
    orthogonal_transpose_mulVec_normSq (R e) (hRt e) n
  have hsum :
      dotProduct (edgeVecC R src tgt x₀ e n) (edgeVecC R src tgt x₀ e n) =
        ∑ x : BasedV V x₀, ∑ i : Fin 3,
          ((if src e = x.1 then n i * n i else 0) +
           (if tgt e = x.1 then Rn i * Rn i else 0)) := by
    unfold dotProduct edgeVecC
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : src e = x.1 <;> by_cases ht : tgt e = x.1
    · exfalso; exact hloop e (hs.trans ht.symm)
    · dsimp [Rn]; simp [hs, ht]
    · dsimp [Rn]; simp [hs, ht]
    · dsimp [Rn]; simp [hs, ht]
  rw [hsum]
  have hsplit :
      (∑ x : BasedV V x₀, ∑ i : Fin 3,
        ((if src e = x.1 then n i * n i else 0) +
         (if tgt e = x.1 then Rn i * Rn i else 0))) =
      (∑ x : BasedV V x₀, if src e = x.1 then dotProduct n n else 0) +
      (∑ x : BasedV V x₀, if tgt e = x.1 then dotProduct Rn Rn else 0) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
    · by_cases h : src e = x.1 <;> simp [h, dotProduct]
    · by_cases h : tgt e = x.1 <;> simp [h, dotProduct]
  have hit : ∀ (u : V) (val : ℝ),
      (∑ x : BasedV V x₀, if u = x.1 then val else 0) = if u ≠ x₀ then val else 0 := by
    intro u val
    by_cases hu : u ≠ x₀
    · rw [show (if u ≠ x₀ then val else 0) = val from by split_ifs; rfl]
      have hsub :
          (∑ x : BasedV V x₀, if u = x.1 then val else 0) =
            ∑ x : BasedV V x₀, if (⟨u, hu⟩ : BasedV V x₀) = x then val else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have heq : (u = x.1) ↔ ((⟨u, hu⟩ : BasedV V x₀) = x) := by
          constructor
          · intro h; ext; exact h
          · intro h; exact congrArg Subtype.val h
        simp [heq]
      rw [hsub, Finset.sum_ite_eq Finset.univ (⟨u, hu⟩ : BasedV V x₀) (fun _ => val)]
      simp
    · rw [show (if u ≠ x₀ then val else 0) = 0 from by split_ifs; rfl]
      have hne : ∀ x : BasedV V x₀, u ≠ x.1 := fun x h => hu (h.symm ▸ x.2)
      simp [hne]
  rw [hsplit, hit (src e) (dotProduct n n), hit (tgt e) (dotProduct Rn Rn), hRn]
  by_cases hs : src e ≠ x₀ <;> by_cases ht : tgt e ≠ x₀
  · simp [hs, ht]; ring
  · simp [hs, ht]
  · simp [hs, ht]
  · exfalso
    have he1 : src e = x₀ := by tauto
    have he2 : tgt e = x₀ := by tauto
    exact hloop e (he1.trans he2.symm)

/-! ## 3. Full Operator-Level Orbit-Space Bochner–`Γ_2` Curvature Theorems -/

/-- Vertex incidence count for endpoint map `m : E → V`. -/
def edgeDeg {V E : Type*} [Fintype E] [DecidableEq V] (m : E → V) (x : V) : ℕ :=
  (Finset.univ.filter fun e => m e = x).card

/-- Based covariant difference matrix `D_{U,x₀} : ℝ^{3(N_s-1)} → ℝ^{3 N_e}` dropping root `x₀`. -/
def D_based {V E : Type*} [DecidableEq V] (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (src tgt : E → V) (x₀ : V) :
    Matrix (E × Fin 3) (BasedV V x₀ × Fin 3) ℝ :=
  Matrix.of fun row col =>
    (if src row.1 = col.1.1 ∧ row.2 = col.2 then 1 else 0) -
    (if tgt row.1 = col.1.1 then R row.1 row.2 col.2 else 0)

/-- Based gauge Laplacian `M_{U,x₀} = D_{U,x₀}ᵀ D_{U,x₀}`. -/
def M_based {V E : Type*} [Fintype E] [DecidableEq V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (src tgt : E → V) (x₀ : V) :
    Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ :=
  (D_based R src tgt x₀).transpose * D_based R src tgt x₀

private lemma polarization_three9 (a b : Fin 3 → ℝ) :
    dotProduct (a - b) (a - b) + dotProduct (a + b) (a + b) =
      2 * dotProduct a a + 2 * dotProduct b b := by
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Fin.sum_univ_three]
  ring

private lemma orthogonal_mulVec_normSq9 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.transpose * M = 1) (y : Fin 3 → ℝ) :
    dotProduct (Matrix.mulVec M y) (Matrix.mulVec M y) = dotProduct y y := by
  have h1 : dotProduct y (Matrix.mulVec (M.transpose * M) y) =
      dotProduct (Matrix.mulVec M y) (Matrix.mulVec M y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← h1, hM, Matrix.one_mulVec]

private lemma D_based_mulVec_pair {V E : Type*} [Fintype V] [DecidableEq V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (src tgt : E → V) (x₀ : V)
    (φ : BasedV V x₀ × Fin 3 → ℝ) (e : E) (i : Fin 3) :
    let φExt : V → Fin 3 → ℝ := fun x j => if h : x ≠ x₀ then φ (⟨x, h⟩, j) else 0
    (D_based R src tgt x₀).mulVec φ (e, i) =
      φExt (src e) i - Matrix.mulVec (R e) (φExt (tgt e)) i := by
  intro φExt
  dsimp [Matrix.mulVec, D_based]
  simp only [dotProduct, sub_mul, Fintype.sum_prod_type]
  simp_rw [Finset.sum_sub_distrib]
  have hsrc :
      (∑ x : BasedV V x₀, ∑ j : Fin 3, (if src e = x.1 ∧ i = j then (1 : ℝ) else 0) * φ (x, j)) =
        φExt (src e) i := by
    by_cases hs : src e ≠ x₀
    · have hφ : φExt (src e) i = φ (⟨src e, hs⟩, i) := by simp [φExt, hs]
      rw [hφ]
      have h1 : ∀ x : BasedV V x₀,
          (∑ j : Fin 3, (if src e = x.1 ∧ i = j then (1 : ℝ) else 0) * φ (x, j)) =
            if (⟨src e, hs⟩ : BasedV V x₀) = x then φ (x, i) else 0 := by
        intro x
        by_cases hx : (⟨src e, hs⟩ : BasedV V x₀) = x
        · have hx1 : src e = x.1 := congrArg Subtype.val hx
          simp [hx1]
        · have hx1 : src e ≠ x.1 := fun h => hx (by ext; exact h)
          simp [hx, hx1]
      simp_rw [h1]
      rw [Finset.sum_ite_eq Finset.univ (⟨src e, hs⟩ : BasedV V x₀)]
      simp
    · have hφ : φExt (src e) i = 0 := by simp [φExt, hs]
      rw [hφ]
      have hne : ∀ x : BasedV V x₀, src e ≠ x.1 := fun x h => hs (h.symm ▸ x.2)
      simp [hne]
  have htgt :
      (∑ x : BasedV V x₀, ∑ j : Fin 3, (if tgt e = x.1 then R e i j else 0) * φ (x, j)) =
        Matrix.mulVec (R e) (φExt (tgt e)) i := by
    rw [Finset.sum_comm]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ht : tgt e ≠ x₀
    · have hφ : φExt (tgt e) j = φ (⟨tgt e, ht⟩, j) := by simp [φExt, ht]
      rw [hφ]
      have h1 : ∀ x : BasedV V x₀,
          (if tgt e = x.1 then R e i j else 0) * φ (x, j) =
            if (⟨tgt e, ht⟩ : BasedV V x₀) = x then R e i j * φ (x, j) else 0 := by
        intro x
        by_cases hx : (⟨tgt e, ht⟩ : BasedV V x₀) = x
        · have hx1 : tgt e = x.1 := congrArg Subtype.val hx
          simp [hx1]
        · have hx1 : tgt e ≠ x.1 := fun h => hx (by ext; exact h)
          simp [hx, hx1]
      simp_rw [h1, Finset.sum_ite_eq Finset.univ (⟨tgt e, ht⟩ : BasedV V x₀)]
      simp
    · have hφ : φExt (tgt e) j = 0 := by simp [φExt, ht]
      rw [hφ, mul_zero]
      have hne : ∀ x : BasedV V x₀, tgt e ≠ x.1 := fun x h => ht (h.symm ▸ x.2)
      simp [hne]
  rw [hsrc, htgt]
  rfl

private lemma based_dotProduct_eq_ext {V : Type*} [Fintype V] [DecidableEq V]
    (x₀ : V) (φ : BasedV V x₀ × Fin 3 → ℝ) :
    dotProduct φ φ =
      ∑ x : V, dotProduct
        (fun i => if h : x ≠ x₀ then φ (⟨x, h⟩, i) else 0)
        (fun i => if h : x ≠ x₀ then φ (⟨x, h⟩, i) else 0) := by
  let φExt : V → Fin 3 → ℝ := fun x i => if h : x ≠ x₀ then φ (⟨x, h⟩, i) else 0
  change dotProduct φ φ = ∑ x : V, dotProduct (φExt x) (φExt x)
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  have h1 :
      (∑ x : BasedV V x₀, ∑ i : Fin 3, φ (x, i) * φ (x, i)) =
        ∑ x ∈ Finset.univ.filter (fun x : V => x ≠ x₀), ∑ i : Fin 3, φExt x i * φExt x i := by
    refine Finset.sum_nbij (fun x : BasedV V x₀ => x.1) ?_ ?_ ?_ ?_
    · intro x _; simp [x.2]
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact ⟨⟨y, hy.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro x _
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : x.1 ≠ x₀ := x.2
      simp [φExt, hx]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => x ≠ x₀)]
  have hzero :
      (∑ x ∈ Finset.univ.filter (fun x : V => ¬ (x ≠ x₀)), ∑ i : Fin 3, φExt x i * φExt x i) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hnx : ¬ (x ≠ x₀) := (Finset.mem_filter.mp hx).2
    simp [φExt, hnx]
  rw [hzero, add_zero]

/-- On any `2d`-regular graph, the based gauge Laplacian satisfies `0 ⪯ M_{U,x₀} ⪯ 4d I`
uniformly for all gauge configurations `R`. -/
theorem based_gauge_laplacian_le_4d {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (hR : ∀ e, (R e).transpose * R e = 1)
    (src tgt : E → V) (d : ℕ) (hreg : ∀ x : V, edgeDeg src x + edgeDeg tgt x = 2 * d)
    (x₀ : V) (φ : BasedV V x₀ × Fin 3 → ℝ) :
    0 ≤ dotProduct φ ((M_based R src tgt x₀).mulVec φ) ∧
    dotProduct φ ((M_based R src tgt x₀).mulVec φ) ≤ 4 * (d : ℝ) * dotProduct φ φ := by
  have hquad :
      dotProduct φ ((M_based R src tgt x₀).mulVec φ) =
        dotProduct ((D_based R src tgt x₀).mulVec φ) ((D_based R src tgt x₀).mulVec φ) := by
    unfold M_based
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  constructor
  · rw [hquad]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · let φExt : V → Fin 3 → ℝ := fun x i => if h : x ≠ x₀ then φ (⟨x, h⟩, i) else 0
    let diffVec : E → Fin 3 → ℝ := fun e => φExt (src e) - Matrix.mulVec (R e) (φExt (tgt e))
    let sumVec : E → Fin 3 → ℝ := fun e => φExt (src e) + Matrix.mulVec (R e) (φExt (tgt e))
    have hD :
        dotProduct ((D_based R src tgt x₀).mulVec φ) ((D_based R src tgt x₀).mulVec φ) =
          ∑ e : E, dotProduct (diffVec e) (diffVec e) := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
      have hi := D_based_mulVec_pair R src tgt x₀ φ e i
      dsimp at hi
      rw [hi]
      rfl
    have hEdge : ∀ e : E,
        dotProduct (diffVec e) (diffVec e) + dotProduct (sumVec e) (sumVec e) =
          2 * dotProduct (φExt (src e)) (φExt (src e)) +
          2 * dotProduct (φExt (tgt e)) (φExt (tgt e)) := by
      intro e
      dsimp [diffVec, sumVec]
      rw [polarization_three9, orthogonal_mulVec_normSq9 (R e) (hR e)]
    have hFib : ∀ m : E → V,
        (∑ e : E, dotProduct (φExt (m e)) (φExt (m e))) =
          ∑ x : V, ((edgeDeg m x : ℕ) : ℝ) * dotProduct (φExt x) (φExt x) := by
      intro m
      calc
        (∑ e : E, dotProduct (φExt (m e)) (φExt (m e)))
            = ∑ x : V, ∑ e ∈ Finset.univ.filter (fun e => m e = x),
                dotProduct (φExt (m e)) (φExt (m e)) := by
              symm
              exact Finset.sum_fiberwise (Finset.univ : Finset E) m
                (fun e => dotProduct (φExt (m e)) (φExt (m e)))
        _ = ∑ x : V, ∑ _e ∈ Finset.univ.filter (fun e => m e = x),
                dotProduct (φExt x) (φExt x) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e he => ?_
              rw [(Finset.mem_filter.mp he).2]
        _ = ∑ x : V, ((edgeDeg m x : ℕ) : ℝ) * dotProduct (φExt x) (φExt x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp [edgeDeg, nsmul_eq_mul]
    have htot :
        (∑ e : E, dotProduct (diffVec e) (diffVec e)) +
          (∑ e : E, dotProduct (sumVec e) (sumVec e)) =
          4 * (d : ℝ) * ∑ x : V, dotProduct (φExt x) (φExt x) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hEdge, Finset.sum_add_distrib, ← Finset.mul_sum, hFib src, hFib tgt]
      have hregR : ∀ x : V,
          ((edgeDeg src x : ℕ) : ℝ) + ((edgeDeg tgt x : ℕ) : ℝ) = 2 * (d : ℝ) := by
        intro x
        exact_mod_cast hreg x
      calc
        2 * ∑ x : V, ((edgeDeg src x : ℕ) : ℝ) * dotProduct (φExt x) (φExt x) +
          2 * ∑ x : V, ((edgeDeg tgt x : ℕ) : ℝ) * dotProduct (φExt x) (φExt x)
            = 2 * ∑ x : V, (((edgeDeg src x : ℕ) : ℝ) + ((edgeDeg tgt x : ℕ) : ℝ)) *
                dotProduct (φExt x) (φExt x) := by
                rw [← mul_add, ← Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * ∑ x : V, (2 * (d : ℝ)) * dotProduct (φExt x) (φExt x) := by
                congr 1
                refine Finset.sum_congr rfl fun x _ => by rw [hregR x]
        _ = 4 * (d : ℝ) * ∑ x : V, dotProduct (φExt x) (φExt x) := by
                rw [← Finset.mul_sum]; ring
    have hSnonneg : 0 ≤ ∑ e : E, dotProduct (sumVec e) (sumVec e) :=
      Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hext : dotProduct φ φ = ∑ x : V, dotProduct (φExt x) (φExt x) :=
      based_dotProduct_eq_ext x₀ φ
    rw [← hext] at htot
    linarith

/-- O'Neill + Bakry–Émery lower curvature quadratic form on horizontal tangent vectors `X`
after dropping `2‖P_H ∇J‖² + ‖P_V ∇J‖² ≥ ‖∇J‖²`:
`2 ‖X‖² + ∑_e ∑_k ⟨C_Uᵀ((e_k × X_e) ⊗ δ_e), M_{U,x₀}⁻¹ C_Uᵀ((e_k × X_e) ⊗ δ_e)⟩`. -/
noncomputable def ricBE_lower {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (src tgt : E → V) (x₀ : V)
    (Minv : Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (X : E → Fin 3 → ℝ) : ℝ :=
  2 * (∑ e : E, dotProduct (X e) (X e)) +
  ∑ e : E, ∑ k : Fin 3,
    dotProduct (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
      (Minv.mulVec (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e))))

/-- Full fixed-root Orbit-Space Bakry–Émery Ricci curvature lower bound:
`Ric_BE^{A/G_*}(X, X) ≥ ∑_e (2 + c(e; x₀)) ‖X_e‖² ≥ (2 + 1/(2d)) ‖X‖²`
on every `2d`-regular loopless finite graph `(V, E)` with invertible based Laplacian
(`M_based * Minv = 1`, e.g., connected graphs) and every orthogonal `R`. -/
theorem fixed_root_orbit_space_RicBE_lower_bound
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ e, (R e).transpose * R e = 1) (hRt : ∀ e, R e * (R e).transpose = 1)
    (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (d : ℕ) (hd : 0 < d) (hreg : ∀ x : V, edgeDeg src x + edgeDeg tgt x = 2 * d)
    (x₀ : V) (Minv : Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (hMinvR : M_based R src tgt x₀ * Minv = 1)
    (X : E → Fin 3 → ℝ) :
    (∑ e : E, (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
        dotProduct (X e) (X e)) ≤ ricBE_lower R src tgt x₀ Minv X ∧
    (2 + 1 / (2 * (d : ℝ))) * (∑ e : E, dotProduct (X e) (X e)) ≤
      ricBE_lower R src tgt x₀ Minv X := by
  have hd_real : (0 : ℝ) < 4 * (d : ℝ) := by positivity
  have hSymm : (M_based R src tgt x₀).transpose = M_based R src tgt x₀ := by
    unfold M_based
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPsd : ∀ φ, 0 ≤ dotProduct φ ((M_based R src tgt x₀).mulVec φ) :=
    fun φ => (based_gauge_laplacian_le_4d R hR src tgt d hreg x₀ φ).1
  have hUp : ∀ φ, dotProduct φ ((M_based R src tgt x₀).mulVec φ) ≤ 4 * (d : ℝ) * dotProduct φ φ :=
    fun φ => (based_gauge_laplacian_le_4d R hR src tgt d hreg x₀ φ).2
  have hEdge : ∀ e : E,
      (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))) *
        dotProduct (X e) (X e) ≤
      ∑ k : Fin 3,
        dotProduct (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
          (Minv.mulVec (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))) := by
    intro e
    have hk : ∀ k : Fin 3,
        (1 / (4 * (d : ℝ))) *
          ((if src e ≠ x₀ ∧ tgt e ≠ x₀ then (2 : ℝ) else 1) *
            dotProduct (cross3 (e3 k) (X e)) (cross3 (e3 k) (X e))) ≤
        dotProduct (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
          (Minv.mulVec (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))) := by
      intro k
      have hlo := loewner_inverse_lower_bound (M_based R src tgt x₀) Minv hSymm hMinvR
        (4 * (d : ℝ)) hd_real hPsd hUp (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
      rw [per_edge_C_transpose_norm_sq R hRt src tgt hloop x₀ e] at hlo
      exact hlo
    have hsumk := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [← Finset.mul_sum, ← Finset.mul_sum,
        (cross_norm_sq_eq_triple_basis_sum (X e) (X e)).2] at hsumk
    have hcoef :
        (1 / (4 * (d : ℝ))) *
          ((if src e ≠ x₀ ∧ tgt e ≠ x₀ then (2 : ℝ) else 1) * (2 * dotProduct (X e) (X e))) =
        (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))) *
          dotProduct (X e) (X e) := by
      split_ifs with hcond
      · field_simp [show (d : ℝ) ≠ 0 by positivity]
        ring
      · field_simp [show (d : ℝ) ≠ 0 by positivity]
        ring
    linarith
  have h1 :
      (∑ e : E, (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
          dotProduct (X e) (X e)) ≤ ricBE_lower R src tgt x₀ Minv X := by
    unfold ricBE_lower
    have hsplit :
        (∑ e : E, (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
            dotProduct (X e) (X e)) =
          2 * (∑ e : E, dotProduct (X e) (X e)) +
          ∑ e : E, (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))) *
            dotProduct (X e) (X e) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    gcongr with e
    exact hEdge e
  have h2 :
      (2 + 1 / (2 * (d : ℝ))) * (∑ e : E, dotProduct (X e) (X e)) ≤
        ricBE_lower R src tgt x₀ Minv X := by
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hX : 0 ≤ dotProduct (X e) (X e) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hc : 1 / (2 * (d : ℝ)) ≤
        (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))) := by
      split_ifs with hcond
      · have hd_pos : (0 : ℝ) < d := by positivity
        field_simp [ne_of_gt hd_pos]
        linarith
      · exact le_rfl
    exact mul_le_mul_of_nonneg_right (by linarith) hX
  exact ⟨h1, h2⟩

/-- Full operator-level root-averaged Bochner–`Γ_2` curvature theorem:
averaging `ricBE_lower` over all `N = |V| ≥ 2` root sites yields `(2 + (1/d)(1 - 1/N)) ‖X‖²`. -/
theorem root_averaged_orbit_space_Gamma2_lower_bound
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ e, (R e).transpose * R e = 1) (hRt : ∀ e, R e * (R e).transpose = 1)
    (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (d : ℕ) (hd : 0 < d) (hreg : ∀ x : V, edgeDeg src x + edgeDeg tgt x = 2 * d)
    (hV : 2 ≤ Fintype.card V)
    (Minv : ∀ x₀ : V, Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (hMinvR : ∀ x₀, M_based R src tgt x₀ * Minv x₀ = 1)
    (X : E → Fin 3 → ℝ) :
    (2 + (1 / (d : ℝ)) * (1 - 1 / (Fintype.card V : ℝ))) *
      (∑ e : E, dotProduct (X e) (X e)) ≤
      (1 / (Fintype.card V : ℝ)) * ∑ x₀ : V, ricBE_lower R src tgt x₀ (Minv x₀) X := by
  let N : ℝ := Fintype.card V
  have hN_ge2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hV
  have hN_pos : 0 < N := by linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  have hfixed : ∀ x₀ : V,
      (∑ e : E, (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
          dotProduct (X e) (X e)) ≤ ricBE_lower R src tgt x₀ (Minv x₀) X :=
    fun x₀ => (fixed_root_orbit_space_RicBE_lower_bound R hR hRt src tgt hloop d hd hreg x₀
      (Minv x₀) (hMinvR x₀) X).1
  have hsum :
      (∑ x₀ : V, ∑ e : E,
        (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
          dotProduct (X e) (X e)) ≤
        ∑ x₀ : V, ricBE_lower R src tgt x₀ (Minv x₀) X :=
    Finset.sum_le_sum fun x₀ _ => hfixed x₀
  have hswap :
      (∑ x₀ : V, ∑ e : E,
        (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
          dotProduct (X e) (X e)) =
        (N * (2 + (1 / (d : ℝ)) * (1 - 1 / N))) * (∑ e : E, dotProduct (X e) (X e)) := by
    rw [Finset.sum_comm]
    have hper : ∀ e : E,
        (∑ x₀ : V,
          (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ)))) *
            dotProduct (X e) (X e)) =
          (N * (2 + (1 / (d : ℝ)) * (1 - 1 / N))) * dotProduct (X e) (X e) := by
      intro e
      rw [← Finset.sum_mul]
      congr 1
      have hcard_touch :
          (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e).card = 2 := by
        have hpair :
            (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e) =
              ({src e, tgt e} : Finset V) := by
          ext x₀
          simp
        rw [hpair, Finset.card_pair (hloop e)]
      have hcomp :
          (Finset.univ.filter fun x₀ : V => src e ≠ x₀ ∧ tgt e ≠ x₀).card +
            (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e).card =
            Fintype.card V := by
        have hdisj :
            Disjoint (Finset.univ.filter fun x₀ : V => src e ≠ x₀ ∧ tgt e ≠ x₀)
                     (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e) := by
          rw [Finset.disjoint_filter]
          intro x₀ _ h1 h2
          tauto
        have hunion :
            (Finset.univ.filter fun x₀ : V => src e ≠ x₀ ∧ tgt e ≠ x₀) ∪
              (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e) = Finset.univ := by
          ext x₀
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have hcard_avoid : (Finset.univ.filter fun x₀ : V => src e ≠ x₀ ∧ tgt e ≠ x₀).card =
          Fintype.card V - 2 := by omega
      have hsplit_c :
          (∑ x₀ : V,
            (2 + (if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))))) =
            2 * N +
            ((Fintype.card V - 2 : ℕ) : ℝ) * (1 / (d : ℝ)) +
            (2 : ℝ) * (1 / (2 * (d : ℝ))) := by
        rw [Finset.sum_add_distrib]
        have h2N : (∑ _x₀ : V, (2 : ℝ)) = 2 * N := by
          simp [N]; ring
        have hc :
            (∑ x₀ : V, if src e ≠ x₀ ∧ tgt e ≠ x₀ then 1 / (d : ℝ) else 1 / (2 * (d : ℝ))) =
              ((Fintype.card V - 2 : ℕ) : ℝ) * (1 / (d : ℝ)) +
              (2 : ℝ) * (1 / (2 * (d : ℝ))) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hnot :
              (Finset.univ.filter fun x₀ : V => ¬ (src e ≠ x₀ ∧ tgt e ≠ x₀)) =
                (Finset.univ.filter fun x₀ : V => x₀ = src e ∨ x₀ = tgt e) := by
            ext x₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, ne_eq, not_not]
            tauto
          rw [hnot, hcard_touch, hcard_avoid]
          norm_num
        rw [h2N, hc, add_assoc]
      rw [hsplit_c]
      have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) = N - 2 := by
        dsimp [N]
        rw [Nat.cast_sub hV]
        norm_num
      rw [hcast]
      field_simp [ne_of_gt hd_pos, ne_of_gt hN_pos]
      ring
    simp_rw [hper, ← Finset.mul_sum]
  rw [hswap] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (le_of_lt hN_pos))
  have hinv : (1 / N) * N = 1 := one_div_mul_cancel (ne_of_gt hN_pos)
  calc
    (2 + (1 / (d : ℝ)) * (1 - 1 / N)) * (∑ e : E, dotProduct (X e) (X e))
        = (1 / N) * (N * (2 + (1 / (d : ℝ)) * (1 - 1 / N)) * (∑ e : E, dotProduct (X e) (X e))) := by
          rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
    _ ≤ (1 / N) * ∑ x₀ : V, ricBE_lower R src tgt x₀ (Minv x₀) X := hmul

/-! ## 3b. Differential-Geometric Submersion Bridge: Rodrigues Killing & O'Neill Bochner Split -/

/-- Exact adjoint `SO(3)` Rodrigues geodesic rotation `R_{\exp(t X)}` on `ℝ³` with right-trivialized
angle `2 t ‖X‖` (`[e_a^R, e_b^R] = -2 (e_a × e_b)^R`). -/
noncomputable def rodrigues2 (X : Fin 3 → ℝ) (t : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r2 := dotProduct X X
  let r := Real.sqrt r2
  if r = 0 then w
  else
    Real.cos (2 * t * r) • w +
    (Real.sin (2 * t * r) / r) • cross3 X w +
    ((1 - Real.cos (2 * t * r)) / r2) • ((dotProduct X w) • X)

/-- First-principles `S³` geodesic differentiation of `(D_{\exp(t X) U} φ)_e`, bi-invariant
Levi-Civita connection `∇^{Haar}_X Y = -X × Y` yielding `(∇_X J_a)_e = -X_e × (C_U φ)_e`,
and exact Killing skew-symmetry `⟨Y, ∇_X J⟩ + ⟨X, ∇_Y J⟩ = 0`. -/
theorem su2_killing_covariant_deriv_from_rodrigues
    (R_e : Matrix (Fin 3) (Fin 3) ℝ) (X_e Y_e φ_u φ_v v : Fin 3 → ℝ) :
    rodrigues2 X_e 0 (R_e.mulVec φ_v) = R_e.mulVec φ_v ∧
    (∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => (φ_u - rodrigues2 X_e t (R_e.mulVec φ_v)) i)
        ((-2 • cross3 X_e (R_e.mulVec φ_v)) i) 0) ∧
    (-2 • cross3 X_e (R_e.mulVec φ_v) + (-cross3 X_e (φ_u - R_e.mulVec φ_v)) =
      -cross3 X_e (φ_u + R_e.mulVec φ_v)) ∧
    (dotProduct Y_e (-cross3 X_e v) + dotProduct X_e (-cross3 Y_e v) = 0) := by
  let w := R_e.mulVec φ_v
  let r2 := dotProduct X_e X_e
  let r := Real.sqrt r2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [rodrigues2]
    split_ifs
    · rfl
    · ext i
      simp
  · intro i
    by_cases hr : r = 0
    · have hr2_nonneg : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hr2_zero : r2 = 0 := (Real.sqrt_eq_zero hr2_nonneg).mp hr
      have hXi_zero : ∀ j : Fin 3, X_e j = 0 := by
        intro j
        have hsum_nonneg : ∀ k : Fin 3, 0 ≤ X_e k * X_e k := fun k => mul_self_nonneg _
        have hj : X_e j * X_e j = 0 := by
          have hle : X_e j * X_e j ≤ ∑ k : Fin 3, X_e k * X_e k :=
            Finset.single_le_sum (fun k _ => hsum_nonneg k) (Finset.mem_univ j)
          have hr2_sum : (∑ k : Fin 3, X_e k * X_e k) = 0 := hr2_zero
          linarith [hsum_nonneg j]
        exact mul_self_eq_zero.mp hj
      have hX_zero : X_e = 0 := funext hXi_zero
      have hr' : Real.sqrt (dotProduct X_e X_e) = 0 := hr
      have hconst_fn :
          (fun t : ℝ => (φ_u - rodrigues2 X_e t w) i) = fun _ : ℝ => φ_u i - w i := by
        funext t
        simp [Pi.sub_apply, rodrigues2, hr']
      have htarget : (-2 • cross3 X_e w) i = 0 := by
        simp only [hX_zero, cross3, Pi.smul_apply]
        fin_cases i <;> simp
      rw [hconst_fn, htarget]
      exact hasDerivAt_const (0 : ℝ) (φ_u i - w i)
    · have hlin : HasDerivAt (fun t : ℝ => 2 * t * r) (2 * r) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const r
        rw [show (2 : ℝ) * 1 * r = 2 * r by ring] at h1
        exact h1
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (2 * t * r)) 0 0 := by
        have hc := (Real.hasDerivAt_cos (2 * (0 : ℝ) * r)).comp (0 : ℝ) hlin
        rw [show -Real.sin (2 * (0 : ℝ) * r) * (2 * r) = 0 by simp] at hc
        exact hc
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * t * r) / r) 2 0 := by
        have hs := ((Real.hasDerivAt_sin (2 * (0 : ℝ) * r)).comp (0 : ℝ) hlin).div_const r
        rw [show Real.cos (2 * (0 : ℝ) * r) * (2 * r) / r = 2 by
          simp only [mul_zero, zero_mul, Real.cos_zero, one_mul]
          field_simp [hr]] at hs
        exact hs
      have hcos1 : HasDerivAt (fun t : ℝ => (1 - Real.cos (2 * t * r)) / r2) 0 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcos).div_const r2
        rw [show ((0 : ℝ) - 0) / r2 = 0 by simp] at h1
        exact h1
      have hcomb := (((hcos.mul_const (w i)).add (hsin.mul_const (cross3 X_e w i))).add
        (hcos1.mul_const (dotProduct X_e w * X_e i))).const_sub (φ_u i)
      have hr' : Real.sqrt (dotProduct X_e X_e) ≠ 0 := hr
      have hfn_eq :
          (fun t : ℝ => (φ_u - rodrigues2 X_e t w) i) =
            (fun y : ℝ =>
              φ_u i -
                ((Real.cos (2 * y * r) * w i + Real.sin (2 * y * r) / r * cross3 X_e w i) +
                  (1 - Real.cos (2 * y * r)) / r2 * (dotProduct X_e w * X_e i))) := by
        funext t
        dsimp only [Pi.sub_apply, rodrigues2]
        simp only [hr', ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      have hderiv_val :
          -((0 : ℝ) * w i + 2 * cross3 X_e w i + 0 * (dotProduct X_e w * X_e i)) =
            (-2 • cross3 X_e w) i := by
        simp only [Pi.smul_apply]
        ring
      rw [hfn_eq, ← hderiv_val]
      exact hcomb
  · ext i
    fin_cases i <;> simp [cross3] <;> ring
  · simp only [dotProduct, Pi.neg_apply, cross3, Fin.sum_univ_three]
    ring

private lemma trace_transpose_mul_split {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β]
    (P_H P_V : Matrix ι ι ℝ)
    (hPHt : P_H.transpose = P_H) (hPVt : P_V.transpose = P_V)
    (hPH2 : P_H * P_H = P_H) (hPV2 : P_V * P_V = P_V)
    (hsum : P_H + P_V = 1) (M : Matrix ι β ℝ) :
    Matrix.trace (M.transpose * M) =
      Matrix.trace ((P_H * M).transpose * (P_H * M)) +
      Matrix.trace ((P_V * M).transpose * (P_V * M)) := by
  have hid :
      (P_H * M).transpose * (P_H * M) + (P_V * M).transpose * (P_V * M) = M.transpose * M := by
    calc
      (P_H * M).transpose * (P_H * M) + (P_V * M).transpose * (P_V * M)
          = M.transpose * (P_H.transpose * P_H) * M + M.transpose * (P_V.transpose * P_V) * M := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M.transpose * P_H * M + M.transpose * P_V * M := by
            rw [hPHt, hPH2, hPVt, hPV2]
      _ = M.transpose * (P_H + P_V) * M := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = M.transpose * M := by
            rw [hsum, Matrix.mul_one]
  rw [← hid, Matrix.trace_add]

/-- Finite-dimensional Bochner–O'Neill symmetric Hessian block decomposition for any symmetric
matrix `H` (`Hᵀ = H`) and vertical orthogonal projection `P_V = V_orth V_orthᵀ`, `P_H = 1 - P_V`:
`‖H‖_F² = ‖P_H H P_H‖_F² + 2 ‖P_H H P_V‖_F² + ‖P_V H P_V‖_F²`
together with the column sum identities matching O'Neill's `2 ‖A‖²` and `‖T‖²`. -/
theorem bochner_symmetric_hessian_block_decomposition {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (H : Matrix ι ι ℝ) (hH : H.transpose = H)
    (V_orth : Matrix ι α ℝ) (hV : V_orth.transpose * V_orth = 1) :
    let P_V := V_orth * V_orth.transpose
    let P_H := 1 - P_V
    (P_V.transpose = P_V ∧ P_V * P_V = P_V ∧
     P_H.transpose = P_H ∧ P_H * P_H = P_H ∧ P_H * P_V = 0 ∧ P_V * P_H = 0) ∧
    Matrix.trace (H.transpose * H) =
      Matrix.trace ((P_H * H * P_H).transpose * (P_H * H * P_H)) +
      2 * Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) +
      Matrix.trace ((P_V * H * P_V).transpose * (P_V * H * P_V)) ∧
    ((∑ a : α, dotProduct (fun i => (P_H * (H * V_orth)) i a)
        (fun i => (P_H * (H * V_orth)) i a)) =
      Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) ∧
     (∑ a : α, dotProduct (fun i => (P_V * (H * V_orth)) i a)
        (fun i => (P_V * (H * V_orth)) i a)) =
      Matrix.trace ((P_V * H * P_V).transpose * (P_V * H * P_V))) := by
  dsimp only
  set P_V : Matrix ι ι ℝ := V_orth * V_orth.transpose
  set P_H : Matrix ι ι ℝ := 1 - P_V
  have hPVt : P_V.transpose = P_V := by
    simp only [P_V, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPV2 : P_V * P_V = P_V := by
    calc
      (V_orth * V_orth.transpose) * (V_orth * V_orth.transpose)
          = V_orth * ((V_orth.transpose * V_orth) * V_orth.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = V_orth * ((1 : Matrix α α ℝ) * V_orth.transpose) := by rw [hV]
      _ = V_orth * V_orth.transpose := by rw [Matrix.one_mul]
  have hPHt : P_H.transpose = P_H := by
    simp only [P_H, Matrix.transpose_sub, Matrix.transpose_one, hPVt]
  have hPH2 : P_H * P_H = P_H := by
    calc
      (1 - P_V) * (1 - P_V) = 1 - P_V - P_V + P_V * P_V := by noncomm_ring
      _ = 1 - P_V := by rw [hPV2]; abel
  have hPHV : P_H * P_V = 0 := by
    calc
      (1 - P_V) * P_V = P_V - P_V * P_V := by noncomm_ring
      _ = 0 := by rw [hPV2, sub_self]
  have hPVH : P_V * P_H = 0 := by
    calc
      P_V * (1 - P_V) = P_V - P_V * P_V := by noncomm_ring
      _ = 0 := by rw [hPV2, sub_self]
  have hsum : P_H + P_V = 1 := by simp only [P_H, sub_add_cancel]
  refine ⟨⟨hPVt, hPV2, hPHt, hPH2, hPHV, hPVH⟩, ?_, ?_⟩
  · have hleft := trace_transpose_mul_split (β := ι) P_H P_V hPHt hPVt hPH2 hPV2 hsum H
    have hcomm : ∀ X : Matrix ι ι ℝ,
        Matrix.trace (X.transpose * X) = Matrix.trace (X * X.transpose) := by
      intro X; exact Matrix.trace_mul_comm X.transpose X
    have h1 : Matrix.trace ((P_H * H).transpose * (P_H * H)) =
        Matrix.trace ((P_H * H * P_H).transpose * (P_H * H * P_H)) +
        Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) := by
      have hM : (P_H * H).transpose = H * P_H := by
        rw [Matrix.transpose_mul, hH, hPHt]
      have hsp := trace_transpose_mul_split (β := ι) P_H P_V hPHt hPVt hPH2 hPV2 hsum (H * P_H)
      have htrA : Matrix.trace ((P_H * H * P_H).transpose * (P_H * H * P_H)) =
          Matrix.trace ((P_H * (H * P_H)).transpose * (P_H * (H * P_H))) := by
        rw [← Matrix.mul_assoc P_H H P_H]
      have htrB : Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) =
          Matrix.trace ((P_V * (H * P_H)).transpose * (P_V * (H * P_H))) := by
        have hT : (P_V * (H * P_H)).transpose = P_H * H * P_V := by
          simp only [Matrix.transpose_mul, hH, hPHt, hPVt, Matrix.mul_assoc]
        calc
          Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V))
              = Matrix.trace ((P_V * (H * P_H)) * (P_V * (H * P_H)).transpose) := by
                rw [← hT, Matrix.transpose_transpose]
          _ = Matrix.trace ((P_V * (H * P_H)).transpose * (P_V * (H * P_H))) :=
                (hcomm (P_V * (H * P_H))).symm
      calc
        Matrix.trace ((P_H * H).transpose * (P_H * H))
            = Matrix.trace ((P_H * H) * (P_H * H).transpose) := hcomm (P_H * H)
        _ = Matrix.trace ((H * P_H).transpose * (H * P_H)) := by
              rw [← hM, Matrix.transpose_transpose]
        _ = Matrix.trace ((P_H * (H * P_H)).transpose * (P_H * (H * P_H))) +
            Matrix.trace ((P_V * (H * P_H)).transpose * (P_V * (H * P_H))) := hsp
        _ = Matrix.trace ((P_H * H * P_H).transpose * (P_H * H * P_H)) +
            Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) := by
              rw [htrA, htrB]
    have h2 : Matrix.trace ((P_V * H).transpose * (P_V * H)) =
        Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) +
        Matrix.trace ((P_V * H * P_V).transpose * (P_V * H * P_V)) := by
      have hM : (P_V * H).transpose = H * P_V := by
        rw [Matrix.transpose_mul, hH, hPVt]
      have hsp := trace_transpose_mul_split (β := ι) P_H P_V hPHt hPVt hPH2 hPV2 hsum (H * P_V)
      have htr1 : Matrix.trace ((P_H * (H * P_V)).transpose * (P_H * (H * P_V))) =
          Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) := by
        rw [← Matrix.mul_assoc P_H H P_V]
      have htr2 : Matrix.trace ((P_V * (H * P_V)).transpose * (P_V * (H * P_V))) =
          Matrix.trace ((P_V * H * P_V).transpose * (P_V * H * P_V)) := by
        rw [← Matrix.mul_assoc P_V H P_V]
      calc
        Matrix.trace ((P_V * H).transpose * (P_V * H))
            = Matrix.trace ((P_V * H) * (P_V * H).transpose) := hcomm (P_V * H)
        _ = Matrix.trace ((H * P_V).transpose * (H * P_V)) := by
              rw [← hM, Matrix.transpose_transpose]
        _ = Matrix.trace ((P_H * (H * P_V)).transpose * (P_H * (H * P_V))) +
            Matrix.trace ((P_V * (H * P_V)).transpose * (P_V * (H * P_V))) := hsp
        _ = Matrix.trace ((P_H * H * P_V).transpose * (P_H * H * P_V)) +
            Matrix.trace ((P_V * H * P_V).transpose * (P_V * H * P_V)) := by
              rw [htr1, htr2]
    linarith
  · have hcol : ∀ M : Matrix ι α ℝ,
        (∑ a : α, dotProduct (fun i => M i a) (fun i => M i a)) = Matrix.trace (M.transpose * M) := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have hPVproj : ∀ Q : Matrix ι ι ℝ,
        Matrix.trace ((Q * (H * V_orth)).transpose * (Q * (H * V_orth))) =
          Matrix.trace ((Q * H * P_V).transpose * (Q * H * P_V)) := by
      intro Q
      calc
        Matrix.trace ((Q * (H * V_orth)).transpose * (Q * (H * V_orth)))
            = Matrix.trace ((Q * H * V_orth).transpose * (Q * H * V_orth)) := by
              rw [← Matrix.mul_assoc Q H V_orth]
        _ = Matrix.trace ((Q * H * V_orth) * (Q * H * V_orth).transpose) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Q * H * P_V) * (Q * H * P_V).transpose) := by
              have hl : (Q * H * V_orth) * (Q * H * V_orth).transpose =
                  (Q * H * P_V) * (Q * H * P_V).transpose := by
                simp only [P_V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
                rw [← Matrix.mul_assoc V_orth.transpose V_orth _, hV, Matrix.one_mul]
              rw [hl]
        _ = Matrix.trace ((Q * H * P_V).transpose * (Q * H * P_V)) :=
              (Matrix.trace_mul_comm _ _).symm
    exact ⟨by rw [hcol, hPVproj P_H], by rw [hcol, hPVproj P_V]⟩

/-- Based covariant sum matrix `C_{U,x₀} : ℝ^{3(N_s-1)} → ℝ^{3 N_e}` dropping root `x₀`. -/
def C_based {V E : Type*} [DecidableEq V] (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (src tgt : E → V) (x₀ : V) :
    Matrix (E × Fin 3) (BasedV V x₀ × Fin 3) ℝ :=
  Matrix.of fun row col =>
    (if src row.1 = col.1.1 ∧ row.2 = col.2 then 1 else 0) +
    (if tgt row.1 = col.1.1 then R row.1 row.2 col.2 else 0)

/-- Right-trivialized Killing covariant derivative vector `(∇_X J_a)_e = -X_e × (C_U W)_{e,a}`. -/
noncomputable def nablaJ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (src tgt : E → V) (x₀ : V)
    (W : Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (X : E → Fin 3 → ℝ) (a : BasedV V x₀ × Fin 3) (p : E × Fin 3) : ℝ :=
  -(cross3 (X p.1) (fun i => (C_based R src tgt x₀ * W) (p.1, i) a)) p.2

/-- Full un-relaxed O'Neill + Bakry–Émery Ricci quadratic form retaining `2 ‖A‖² + ‖T‖²`:
`2 ‖X‖² + 2 ∑_a ‖P_H (∇_X J_a)‖² + ∑_a ‖P_V (∇_X J_a)‖²`. -/
noncomputable def ricBE_full {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ) (src tgt : E → V) (x₀ : V)
    (W : Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (P_H P_V : Matrix (E × Fin 3) (E × Fin 3) ℝ) (X : E → Fin 3 → ℝ) : ℝ :=
  2 * (∑ e : E, dotProduct (X e) (X e)) +
  2 * (∑ a : BasedV V x₀ × Fin 3,
    dotProduct (P_H.mulVec (nablaJ R src tgt x₀ W X a))
               (P_H.mulVec (nablaJ R src tgt x₀ W X a))) +
  ∑ a : BasedV V x₀ × Fin 3,
    dotProduct (P_V.mulVec (nablaJ R src tgt x₀ W X a))
               (P_V.mulVec (nablaJ R src tgt x₀ W X a))

/-- End-to-end O'Neill / Bakry–Émery orbit-space bridge theorem:
for any gauge-fixing inverse square root `W` (`W Wᵀ = Minv`, `M_based Minv = 1`) and orthogonal
horizontal/vertical splitting `P_H + P_V = 1`, `ricBE_full` splits exactly as
`ricBE_lower + ∑_a ‖P_H (∇_X J_a)‖² ≥ ricBE_lower`, proving both the fixed-root bound
`≥ (2 + 1/(2d)) ‖X‖²` and the root-averaged bound `≥ (2 + (1/d)(1 - 1/N)) ‖X‖²`. -/
theorem bochner_oneill_ricBE_eq_and_ge_ricBE_lower
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : E → Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ e, (R e).transpose * R e = 1) (hRt : ∀ e, R e * (R e).transpose = 1)
    (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (d : ℕ) (hd : 0 < d) (hreg : ∀ x : V, edgeDeg src x + edgeDeg tgt x = 2 * d)
    (hV : 2 ≤ Fintype.card V)
    (W Minv : ∀ x₀ : V, Matrix (BasedV V x₀ × Fin 3) (BasedV V x₀ × Fin 3) ℝ)
    (hW : ∀ x₀, W x₀ * (W x₀).transpose = Minv x₀)
    (hMinvR : ∀ x₀, M_based R src tgt x₀ * Minv x₀ = 1)
    (P_H P_V : ∀ _x₀ : V, Matrix (E × Fin 3) (E × Fin 3) ℝ)
    (hPHt : ∀ x₀, (P_H x₀).transpose = P_H x₀) (hPVt : ∀ x₀, (P_V x₀).transpose = P_V x₀)
    (hPH2 : ∀ x₀, P_H x₀ * P_H x₀ = P_H x₀) (hPV2 : ∀ x₀, P_V x₀ * P_V x₀ = P_V x₀)
    (_hPHV : ∀ x₀, P_H x₀ * P_V x₀ = 0)
    (hsum : ∀ x₀, P_H x₀ + P_V x₀ = 1)
    (X : E → Fin 3 → ℝ) :
    (∀ x₀ : V,
      ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X =
        ricBE_lower R src tgt x₀ (Minv x₀) X +
        ∑ a : BasedV V x₀ × Fin 3,
          dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                     ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))) ∧
    (∀ x₀ : V, ricBE_lower R src tgt x₀ (Minv x₀) X ≤
      ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X) ∧
    (∀ x₀ : V, (2 + 1 / (2 * (d : ℝ))) * (∑ e : E, dotProduct (X e) (X e)) ≤
      ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X) ∧
    ((2 + (1 / (d : ℝ)) * (1 - 1 / (Fintype.card V : ℝ))) *
      (∑ e : E, dotProduct (X e) (X e)) ≤
      (1 / (Fintype.card V : ℝ)) *
        ∑ x₀ : V, ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X) := by
  have heq : ∀ x₀ : V,
      ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X =
        ricBE_lower R src tgt x₀ (Minv x₀) X +
        ∑ a : BasedV V x₀ × Fin 3,
          dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                     ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a)) := by
    intro x₀
    have hpyth : ∀ z : E × Fin 3 → ℝ,
        dotProduct ((P_H x₀).mulVec z) ((P_H x₀).mulVec z) +
          dotProduct ((P_V x₀).mulVec z) ((P_V x₀).mulVec z) = dotProduct z z := by
      intro z
      have hsq : ∀ (P : Matrix (E × Fin 3) (E × Fin 3) ℝ),
          P.transpose = P → P * P = P →
          dotProduct (P.mulVec z) (P.mulVec z) = dotProduct z (P.mulVec z) := by
        intro P hPt hP2
        calc
          dotProduct (P.mulVec z) (P.mulVec z)
              = dotProduct (Matrix.vecMul (P.mulVec z) P) z := by
                rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct (P.transpose.mulVec (P.mulVec z)) z := by
                rw [← Matrix.mulVec_transpose]
          _ = dotProduct ((P * P).mulVec z) z := by rw [hPt, Matrix.mulVec_mulVec]
          _ = dotProduct z (P.mulVec z) := by rw [hP2, dotProduct_comm]
      rw [hsq (P_H x₀) (hPHt x₀) (hPH2 x₀), hsq (P_V x₀) (hPVt x₀) (hPV2 x₀),
          ← dotProduct_add, ← Matrix.add_mulVec, hsum x₀, Matrix.one_mulVec]
    have hnabla_sum :
        (∑ a : BasedV V x₀ × Fin 3,
          dotProduct (nablaJ R src tgt x₀ (W x₀) X a)
                     (nablaJ R src tgt x₀ (W x₀) X a)) =
          ∑ e : E, ∑ k : Fin 3,
            dotProduct (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
              ((Minv x₀).mulVec (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))) := by
      have hsplitE :
          (∑ a : BasedV V x₀ × Fin 3,
            dotProduct (nablaJ R src tgt x₀ (W x₀) X a)
                       (nablaJ R src tgt x₀ (W x₀) X a)) =
            ∑ e : E, ∑ a : BasedV V x₀ × Fin 3,
              dotProduct (-cross3 (X e) (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a))
                         (-cross3 (X e) (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold dotProduct nablaJ
        rw [Fintype.sum_prod_type]
        rfl
      rw [hsplitE]
      refine Finset.sum_congr rfl fun e _ => ?_
      have htriple : ∀ a : BasedV V x₀ × Fin 3,
          dotProduct (-cross3 (X e) (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a))
                     (-cross3 (X e) (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a)) =
            ∑ k : Fin 3,
              (dotProduct (cross3 (e3 k) (X e))
                (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a)) ^ 2 := by
        intro a
        have hneg : ∀ u : Fin 3 → ℝ, dotProduct (-u) (-u) = dotProduct u u := by
          intro u; simp [dotProduct]
        rw [hneg, (cross_norm_sq_eq_triple_basis_sum (X e)
          (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a)).1]
      simp_rw [htriple]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hedg : ∀ a : BasedV V x₀ × Fin 3,
          dotProduct (cross3 (e3 k) (X e)) (fun i => (C_based R src tgt x₀ * W x₀) (e, i) a) =
            dotProduct (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e))) (fun b => W x₀ b a) := by
        intro a
        let n := cross3 (e3 k) (X e)
        have hc : ∀ i : Fin 3,
            (C_based R src tgt x₀ * W x₀) (e, i) a =
              ∑ b : BasedV V x₀ × Fin 3, C_based R src tgt x₀ (e, i) b * W x₀ b a := fun i => rfl
        have hswap :
            (∑ i : Fin 3, n i * ∑ b : BasedV V x₀ × Fin 3,
                C_based R src tgt x₀ (e, i) b * W x₀ b a) =
              ∑ b : BasedV V x₀ × Fin 3,
                (∑ i : Fin 3, n i * C_based R src tgt x₀ (e, i) b) * W x₀ b a := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
        have hedgb : ∀ b : BasedV V x₀ × Fin 3,
            (∑ i : Fin 3, n i * C_based R src tgt x₀ (e, i) b) =
              edgeVecC R src tgt x₀ e n b := by
          intro b
          simp only [edgeVecC, C_based, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
          congr 1
          · by_cases hs : src e = b.1.1
            · simp [hs]
            · simp [hs]
          · by_cases ht : tgt e = b.1.1
            · simp [ht, Matrix.mulVec, dotProduct, mul_comm]
            · simp [ht]
        unfold dotProduct
        simp_rw [hc]
        rw [hswap]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hedgb b]
      simp_rw [hedg]
      have hW_quad : ∀ y : BasedV V x₀ × Fin 3 → ℝ,
          (∑ a : BasedV V x₀ × Fin 3, (dotProduct y (fun b => W x₀ b a)) ^ 2) =
            dotProduct y ((Minv x₀).mulVec y) := by
        intro y
        have h1 :
            (∑ a : BasedV V x₀ × Fin 3, (dotProduct y (fun b => W x₀ b a)) ^ 2) =
              ∑ b : BasedV V x₀ × Fin 3, y b * ∑ b' : BasedV V x₀ × Fin 3,
                (∑ a : BasedV V x₀ × Fin 3, W x₀ b a * W x₀ b' a) * y b' := by
          simp_rw [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1]
        unfold dotProduct Matrix.mulVec
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        unfold dotProduct
        refine Finset.sum_congr rfl fun b' _ => ?_
        have hWW : (∑ a : BasedV V x₀ × Fin 3, W x₀ b a * W x₀ b' a) = Minv x₀ b b' := by
          have := congrArg (fun M : Matrix _ _ ℝ => M b b') (hW x₀)
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        rw [hWW]
      exact hW_quad (edgeVecC R src tgt x₀ e (cross3 (e3 k) (X e)))
    have hsplit_full :
        ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X =
          2 * (∑ e : E, dotProduct (X e) (X e)) +
          (∑ a : BasedV V x₀ × Fin 3,
            dotProduct (nablaJ R src tgt x₀ (W x₀) X a)
                       (nablaJ R src tgt x₀ (W x₀) X a)) +
          (∑ a : BasedV V x₀ × Fin 3,
            dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                       ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))) := by
      unfold ricBE_full
      have htot :
          (∑ a : BasedV V x₀ × Fin 3,
            dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                       ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))) +
          (∑ a : BasedV V x₀ × Fin 3,
            dotProduct ((P_V x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                       ((P_V x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))) =
            ∑ a : BasedV V x₀ × Fin 3,
              dotProduct (nablaJ R src tgt x₀ (W x₀) X a)
                         (nablaJ R src tgt x₀ (W x₀) X a) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => hpyth _
      linarith
    rw [hsplit_full, hnabla_sum]
    rfl
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro x₀
    have hHnonneg : 0 ≤ ∑ a : BasedV V x₀ × Fin 3,
        dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                   ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith [heq x₀]
  · intro x₀
    have hlow := (fixed_root_orbit_space_RicBE_lower_bound R hR hRt src tgt hloop d hd hreg x₀
      (Minv x₀) (hMinvR x₀) X).2
    have hHnonneg : 0 ≤ ∑ a : BasedV V x₀ × Fin 3,
        dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                   ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith [heq x₀]
  · have havg := root_averaged_orbit_space_Gamma2_lower_bound R hR hRt src tgt hloop d hd hreg hV
      Minv hMinvR X
    have hsum_le :
        (∑ x₀ : V, ricBE_lower R src tgt x₀ (Minv x₀) X) ≤
          ∑ x₀ : V, ricBE_full R src tgt x₀ (W x₀) (P_H x₀) (P_V x₀) X := by
      refine Finset.sum_le_sum fun x₀ _ => ?_
      have hHnonneg : 0 ≤ ∑ a : BasedV V x₀ × Fin 3,
          dotProduct ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a))
                     ((P_H x₀).mulVec (nablaJ R src tgt x₀ (W x₀) X a)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      linarith [heq x₀]
    have hN_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_le hN_nonneg
    exact le_trans havg hmul

/-! ## 4. Exact Rational Submersion Spectra: Plaquette & 2D `L = 2` Torus -/

/-- Exact integer single-plaquette `4 × 3` matrices `D_p` and `C_p`, and `4 M_p⁻¹`. -/
def plaqDZ : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun e v => match e.val, v.val with
  | 0, 0 => -1 | 1, 0 => 1 | 1, 1 => -1 | 2, 1 => 1 | 2, 2 => -1 | 3, 2 => 1
  | _, _ => 0

def plaqCZ : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of fun e v => match e.val, v.val with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1 | 3, 2 => 1
  | _, _ => 0

def plaqMinvZ4 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
  | _, _ => 0

private lemma plaq_int_certificates :
    (plaqDZ.transpose * plaqDZ) * plaqMinvZ4 = (4 : ℤ) • 1 ∧
    plaqDZ.transpose.mulVec (fun _ => (1 : ℤ)) = 0 ∧
    (let K4 := plaqCZ * plaqMinvZ4 * plaqCZ.transpose
     let PH4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun _ _ => 1
     let PV4 : Matrix (Fin 4) (Fin 4) ℤ := (4 : ℤ) • 1 - PH4
     2 * Matrix.trace (PH4 * K4) = 160 ∧
     2 * Matrix.trace (PV4 * K4) = 64) := by
  decide

/-- Single 2D plaquette (`SU(2)⁴ / G_* ≅ S³_{r=1/2}`): exact O'Neill/BE invariants
`‖A‖² = 5/2`, `‖T‖² = 1`, `Ric_BE = 2 + 2‖A‖² + ‖T‖² = 8`. -/
theorem single_plaquette_exact_RicBE_eq_8 :
    let Dp := plaqDZ.map (Int.castRingHom ℚ)
    let Cp := plaqCZ.map (Int.castRingHom ℚ)
    let Minvp := (1 / 4 : ℚ) • plaqMinvZ4.map (Int.castRingHom ℚ)
    let M_p := Dp.transpose * Dp
    let K_p := Cp * Minvp * Cp.transpose
    let h : Fin 4 → ℚ := fun _ => 1 / 2
    let P_H : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => h i * h j
    let P_V : Matrix (Fin 4) (Fin 4) ℚ := 1 - P_H
    let Dh : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal h
    let normA_sq : ℚ := 2 * Matrix.trace (P_H * Dh * K_p * Dh)
    let normT_sq : ℚ := 2 * Matrix.trace (P_V * Dh * K_p * Dh)
    M_p * Minvp = 1 ∧
    Dp.transpose.mulVec h = 0 ∧
    dotProduct h h = 1 ∧
    normA_sq = 5 / 2 ∧
    normT_sq = 1 ∧
    2 + 2 * normA_sq + normT_sq = 8 := by
  dsimp only
  have hi := plaq_int_certificates
  have hM : (plaqDZ.map (Int.castRingHom ℚ)).transpose * (plaqDZ.map (Int.castRingHom ℚ)) *
      ((1 / 4 : ℚ) • plaqMinvZ4.map (Int.castRingHom ℚ)) = 1 := by
    ext i j
    have hz := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℤ => (1 / 4 : ℚ) * (X i j : ℚ)) hi.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four,
      Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Int.cast_ofNat, eq_intCast] at hz ⊢
    split_ifs at hz ⊢ <;> linarith
  have hDh : (plaqDZ.map (Int.castRingHom ℚ)).transpose.mulVec (fun _ => (1 / 2 : ℚ)) = 0 := by
    ext i
    have hz := congrArg (fun v : Fin 3 → ℤ => (1 / 2 : ℚ) * (v i : ℚ)) hi.2.1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_four, Pi.zero_apply, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_zero,
      eq_intCast] at hz ⊢
    linarith
  have hhh : dotProduct (fun _ : Fin 4 => (1 / 2 : ℚ)) (fun _ => 1 / 2) = 1 := by
    simp [dotProduct]; norm_num
  have hA :
      2 * Matrix.trace ((Matrix.of fun i j : Fin 4 => (1 / 2 : ℚ) * (1 / 2)) *
        Matrix.diagonal (fun _ : Fin 4 => (1 / 2 : ℚ)) *
        ((plaqCZ.map (Int.castRingHom ℚ)) * ((1 / 4 : ℚ) • plaqMinvZ4.map (Int.castRingHom ℚ)) *
          (plaqCZ.map (Int.castRingHom ℚ)).transpose) *
        Matrix.diagonal (fun _ : Fin 4 => (1 / 2 : ℚ))) = 5 / 2 := by
    dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, plaqCZ, plaqMinvZ4]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, smul_eq_mul, eq_intCast]
    norm_num
  have hT :
      2 * Matrix.trace ((1 - (Matrix.of fun i j : Fin 4 => (1 / 2 : ℚ) * (1 / 2))) *
        Matrix.diagonal (fun _ : Fin 4 => (1 / 2 : ℚ)) *
        ((plaqCZ.map (Int.castRingHom ℚ)) * ((1 / 4 : ℚ) • plaqMinvZ4.map (Int.castRingHom ℚ)) *
          (plaqCZ.map (Int.castRingHom ℚ)).transpose) *
        Matrix.diagonal (fun _ : Fin 4 => (1 / 2 : ℚ))) = 1 := by
    dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.map_apply, plaqCZ, plaqMinvZ4]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, smul_eq_mul, eq_intCast]
    norm_num
  refine ⟨hM, hDh, hhh, hA, hT, ?_⟩
  rw [hA, hT]
  norm_num

/-- Exact 2D `L = 2` periodic torus edge endpoints (`8` edges, `4` sites, root `0` dropped). -/
def torus2EdgeSrc : Fin 8 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3

def torus2EdgeTgt : Fin 8 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 3 | 5 => 0 | 6 => 2 | 7 => 1

def torus2DZ : Matrix (Fin 8) (Fin 3) ℤ :=
  Matrix.of fun e v =>
    (if (torus2EdgeSrc e).val = v.val + 1 then (1 : ℤ) else 0) -
    (if (torus2EdgeTgt e).val = v.val + 1 then (1 : ℤ) else 0)

def torus2CZ : Matrix (Fin 8) (Fin 3) ℤ :=
  Matrix.of fun e v =>
    (if (torus2EdgeSrc e).val = v.val + 1 then (1 : ℤ) else 0) +
    (if (torus2EdgeTgt e).val = v.val + 1 then (1 : ℤ) else 0)

def torus2MinvZ8 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 4
  | _, _ => 0

/-- Scaled `32 * R_flat` integer matrix on 2D `L = 2` torus (since `8 K_t` and `8 P_H` are integer). -/
def torus2RFlatZ32 : Matrix (Fin 8) (Fin 8) ℤ :=
  let Kt8 := torus2CZ * torus2MinvZ8 * torus2CZ.transpose
  let PH8 : Matrix (Fin 8) (Fin 8) ℤ := (8 : ℤ) • 1 - torus2DZ * torus2MinvZ8 * torus2DZ.transpose
  (64 : ℤ) • 1 + Matrix.of fun i j => ((8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) i j + PH8 i j) * Kt8 i j

/-- Explicit orthogonal basis of the `5`-dimensional horizontal space `ker(D_tᵀ)` on 2D `L = 2`. -/
def torus2HBasisZ : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![ 1,  0,  1,  0,  0,  0,  0,  0]
  | 1 => ![ 0,  1,  0,  0,  0,  1,  0,  0]
  | 2 => ![-1,  1,  1, -1,  1, -1, -1,  1]
  | 3 => ![ 0,  0,  0,  0,  1,  0,  1,  0]
  | 4 => ![ 0,  0,  0,  1,  0,  0,  0,  1]

/-- Eigenvalues scaled by `32`: `(112, 112, 160, 240, 240) = 32 * (7/2, 7/2, 5, 15/2, 15/2)`. -/
def torus2HEigs32 : Fin 5 → ℤ
  | 0 => 112
  | 1 => 112
  | 2 => 160
  | 3 => 240
  | 4 => 240

private lemma torus2_int_certificates :
    (torus2DZ.transpose * torus2DZ) * torus2MinvZ8 = (8 : ℤ) • 1 ∧
    (∀ k : Fin 5, torus2DZ.transpose.mulVec (torus2HBasisZ k) = 0) ∧
    (∀ i j : Fin 5, i ≠ j → dotProduct (torus2HBasisZ i) (torus2HBasisZ j) = 0) ∧
    (∀ k : Fin 5,
      ((8 : ℤ) • 1 - torus2DZ * torus2MinvZ8 * torus2DZ.transpose).mulVec
        (torus2RFlatZ32.mulVec (torus2HBasisZ k)) =
      (8 * torus2HEigs32 k) • torus2HBasisZ k) := by
  decide

/-- Rational `D_t` and `R_flat` on the 2D `L = 2` torus. -/
def torus2D : Matrix (Fin 8) (Fin 3) ℚ := torus2DZ.map (Int.castRingHom ℚ)
def torus2RFlat : Matrix (Fin 8) (Fin 8) ℚ := (1 / 32 : ℚ) • torus2RFlatZ32.map (Int.castRingHom ℚ)
def torus2HBasis (k : Fin 5) (i : Fin 8) : ℚ := (torus2HBasisZ k i : ℚ)
def torus2HEigs (k : Fin 5) : ℚ := (torus2HEigs32 k : ℚ) / 32

private lemma torus2RFlat_eq_definition :
    let Ct := torus2CZ.map (Int.castRingHom ℚ)
    let Minvt := (1 / 8 : ℚ) • torus2MinvZ8.map (Int.castRingHom ℚ)
    let Kt := Ct * Minvt * Ct.transpose
    let P_H : Matrix (Fin 8) (Fin 8) ℚ := 1 - torus2D * Minvt * torus2D.transpose
    torus2RFlat =
      2 • (1 : Matrix (Fin 8) (Fin 8) ℚ) +
        Matrix.of fun i j => 2 * ((1 : Matrix (Fin 8) (Fin 8) ℚ) i j + P_H i j) * Kt i j := by
  ext i j
  simp only [torus2RFlat, torus2RFlatZ32, torus2D, Matrix.smul_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, eq_intCast]
  split_ifs with h <;> ring

/-- Exact 2D `L = 2` periodic torus horizontal spectrum `{7/2, 7/2, 5, 15/2, 15/2}` and
global variational lower bound `hᵀ R_flat h ≥ (7/2) ‖h‖²` across ALL `h ∈ ker(D_tᵀ)`. -/
theorem torus_2d_L2_flat_exact_RicBE_spectrum :
    let Minvt := (1 / 8 : ℚ) • torus2MinvZ8.map (Int.castRingHom ℚ)
    (torus2D.transpose * torus2D) * Minvt = 1 ∧
    (∀ k : Fin 5, torus2D.transpose.mulVec (torus2HBasis k) = 0) ∧
    (∀ k : Fin 5, torus2HBasis k ≠ 0) ∧
    (∀ i j : Fin 5, i ≠ j → dotProduct (torus2HBasis i) (torus2HBasis j) = 0) ∧
    (∀ k : Fin 5,
      (1 - torus2D * Minvt * torus2D.transpose).mulVec
        (torus2RFlat.mulVec (torus2HBasis k)) = torus2HEigs k • torus2HBasis k) ∧
    (∀ h : Fin 8 → ℚ, torus2D.transpose.mulVec h = 0 →
      (7 / 2 : ℚ) * dotProduct h h ≤ dotProduct h (torus2RFlat.mulVec h)) ∧
    ((19 / 8 : ℚ) < 7 / 2) := by
  have hi := torus2_int_certificates
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    have hz := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℤ => (1 / 8 : ℚ) * (X i j : ℚ)) hi.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight, Fin.sum_univ_three, Int.cast_add,
      Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at hz ⊢
    simp only [torus2D, Matrix.map_apply, eq_intCast] at hz ⊢
    split_ifs at hz ⊢ <;> linarith
  · intro k
    ext i
    have hz := congrArg (fun v : Fin 3 → ℤ => (v i : ℚ)) (hi.2.1 k)
    simpa [torus2D, torus2HBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using hz
  · intro k hk
    fin_cases k
    · exact absurd (congrFun hk 0) (by norm_num [torus2HBasis, torus2HBasisZ])
    · exact absurd (congrFun hk 1) (by norm_num [torus2HBasis, torus2HBasisZ])
    · exact absurd (congrFun hk 0) (by norm_num [torus2HBasis, torus2HBasisZ])
    · exact absurd (congrFun hk 4) (by norm_num [torus2HBasis, torus2HBasisZ])
    · exact absurd (congrFun hk 3) (by norm_num [torus2HBasis, torus2HBasisZ])
  · intro i j hij
    have hz := congrArg (Int.castRingHom ℚ) (hi.2.2.1 i j hij)
    simpa [torus2HBasis, dotProduct, Fin.sum_univ_eight] using hz
  · intro k
    have hPH :
        (1 - torus2D * ((1 / 8 : ℚ) • torus2MinvZ8.map (Int.castRingHom ℚ)) * torus2D.transpose) =
          (1 / 8 : ℚ) • ((8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) -
            torus2DZ * torus2MinvZ8 * torus2DZ.transpose).map (Int.castRingHom ℚ) := by
      ext i j
      simp only [torus2D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, Fin.sum_univ_three, Int.cast_sub,
        Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat, eq_intCast]
      push_cast
      split_ifs <;> ring
    have hmul_map :
        ∀ (A B : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ),
          (A.map (Int.castRingHom ℚ)).mulVec ((B.map (Int.castRingHom ℚ)).mulVec (fun i => (v i : ℚ))) =
            fun i => ((A.mulVec (B.mulVec v) i : ℤ) : ℚ) := by
      intro A B v
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [hPH]
    change ((1 / 8 : ℚ) • ((8 : ℤ) • 1 - torus2DZ * torus2MinvZ8 * torus2DZ.transpose).map (Int.castRingHom ℚ)).mulVec
      (((1 / 32 : ℚ) • torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec (fun i => (torus2HBasisZ k i : ℚ))) =
        ((torus2HEigs32 k : ℚ) / 32) • (fun i => (torus2HBasisZ k i : ℚ))
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hmul_map, hi.2.2.2 k]
    ext i
    simp [smul_eq_mul]
    ring
  · intro h hh
    have e0 : -h 0 + h 2 + h 3 + -h 7 = 0 := by
      have := congrFun hh 0
      simpa [torus2D, torus2DZ, torus2EdgeSrc, torus2EdgeTgt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] using this
    have e1 : -h 1 + h 4 + h 5 + -h 6 = 0 := by
      have := congrFun hh 1
      simpa [torus2D, torus2DZ, torus2EdgeSrc, torus2EdgeTgt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] using this
    have e2 : -h 3 + -h 4 + h 6 + h 7 = 0 := by
      have := congrFun hh 2
      simpa [torus2D, torus2DZ, torus2EdgeSrc, torus2EdgeTgt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] using this
    have h1 : h 1 = -h 0 + h 2 + h 5 := by linarith
    have h4 : h 4 = -h 0 + h 2 + h 6 := by linarith
    have h7 : h 7 = -h 0 + h 2 + h 3 := by linarith
    have hmatZ : torus2RFlatZ32 =
        Matrix.of ![![103, -1, 9, 5, -3, 1, 3, -5],
                    ![-1, 103, 1, -3, 5, 9, -5, 3],
                    ![9, 1, 103, -5, 3, -1, -3, 5],
                    ![5, -3, -5, 207, -9, 3, 9, 33],
                    ![-3, 5, 3, -9, 207, -5, 33, 9],
                    ![1, 9, -1, 3, -5, 103, 5, -3],
                    ![3, -5, -3, 9, 33, 5, 207, -9],
                    ![-5, 3, 5, 33, 9, -3, -9, 207]] := by decide
    have hr0 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 0 =
        103*h 0 - h 1 + 9*h 2 + 5*h 3 - 3*h 4 + h 5 + 3*h 6 - 5*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr1 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 1 =
        -h 0 + 103*h 1 + h 2 - 3*h 3 + 5*h 4 + 9*h 5 - 5*h 6 + 3*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr2 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 2 =
        9*h 0 + h 1 + 103*h 2 - 5*h 3 + 3*h 4 - h 5 - 3*h 6 + 5*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr3 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 3 =
        5*h 0 - 3*h 1 - 5*h 2 + 207*h 3 - 9*h 4 + 3*h 5 + 9*h 6 + 33*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr4 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 4 =
        -3*h 0 + 5*h 1 + 3*h 2 - 9*h 3 + 207*h 4 - 5*h 5 + 33*h 6 + 9*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr5 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 5 =
        h 0 + 9*h 1 - h 2 + 3*h 3 - 5*h 4 + 103*h 5 + 5*h 6 - 3*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr6 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 6 =
        3*h 0 - 5*h 1 - 3*h 2 + 9*h 3 + 33*h 4 + 5*h 5 + 207*h 6 - 9*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hr7 : (torus2RFlatZ32.map (Int.castRingHom ℚ)).mulVec h 7 =
        -5*h 0 + 3*h 1 + 5*h 2 + 33*h 3 + 9*h 4 - 3*h 5 - 9*h 6 + 207*h 7 := by
      rw [hmatZ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hquad_eq :
        dotProduct h (torus2RFlat.mulVec h) =
          (h 0 * (103*h 0 - h 1 + 9*h 2 + 5*h 3 - 3*h 4 + h 5 + 3*h 6 - 5*h 7) +
           h 1 * (-h 0 + 103*h 1 + h 2 - 3*h 3 + 5*h 4 + 9*h 5 - 5*h 6 + 3*h 7) +
           h 2 * (9*h 0 + h 1 + 103*h 2 - 5*h 3 + 3*h 4 - h 5 - 3*h 6 + 5*h 7) +
           h 3 * (5*h 0 - 3*h 1 - 5*h 2 + 207*h 3 - 9*h 4 + 3*h 5 + 9*h 6 + 33*h 7) +
           h 4 * (-3*h 0 + 5*h 1 + 3*h 2 - 9*h 3 + 207*h 4 - 5*h 5 + 33*h 6 + 9*h 7) +
           h 5 * (h 0 + 9*h 1 - h 2 + 3*h 3 - 5*h 4 + 103*h 5 + 5*h 6 - 3*h 7) +
           h 6 * (3*h 0 - 5*h 1 - 3*h 2 + 9*h 3 + 33*h 4 + 5*h 5 + 207*h 6 - 9*h 7) +
           h 7 * (-5*h 0 + 3*h 1 + 5*h 2 + 33*h 3 + 9*h 4 - 3*h 5 - 9*h 6 + 207*h 7)) / 32 := by
      unfold torus2RFlat
      rw [Matrix.smul_mulVec]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
      rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
      ring
    have hdiff :
        dotProduct h (torus2RFlat.mulVec h) - (7 / 2 : ℚ) * dotProduct h h =
          12 * ((h 2 - h 0) / 2) ^ 2 + 8 * ((h 4 + h 6) / 2) ^ 2 + 8 * ((h 3 + h 7) / 2) ^ 2 := by
      rw [hquad_eq]
      simp only [dotProduct, Fin.sum_univ_eight]
      rw [h1, h4, h7]
      ring
    have hsos :
        0 ≤ 12 * ((h 2 - h 0) / 2) ^ 2 + 8 * ((h 4 + h 6) / 2) ^ 2 + 8 * ((h 3 + h 7) / 2) ^ 2 := by
      positivity
    linarith

/-! ## 5. Exact `4 × 64` Bloch–Nyquist Schur Kernel (`C_Nyq(w)`) -/

/-- Gaussian integer `(re, im)` representing `re + i * im`. -/
abbrev GInt := ℤ × ℤ

def gAdd (a b : GInt) : GInt := (a.1 + b.1, a.2 + b.2)
def gConj (a : GInt) : GInt := (a.1, -a.2)
def gMul (a b : GInt) : GInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Explicit `64`-term sum over `Fin 16 × Fin 4` so `decide` evaluates in milliseconds. -/
def gSum64 (f : Fin 16 × Fin 4 → GInt) : GInt :=
  (List.finRange 16).foldl
    (fun acc s =>
      (List.finRange 4).foldl (fun a ν => gAdd a (f (s, ν))) acc)
    (0, 0)

def nyqSgn (s : Fin 16) (μ : Fin 4) : ℤ :=
  if s.val.testBit μ.val then -1 else 1

def nyqJ0 (μ : Fin 4) (col : Fin 16 × Fin 4) : GInt :=
  if μ = col.2 then (1, nyqSgn col.1 μ) else (0, 0)

def nyqJ1 (μ : Fin 4) (col : Fin 16 × Fin 4) : GInt :=
  if μ = col.2 then (0, 0) else (2, 2 * nyqSgn col.1 col.2)

def nyqDf (row : Fin 16 × Fin 4) (t : Fin 16) : GInt :=
  if row.1 = t then (-1, nyqSgn row.1 row.2) else (0, 0)

private lemma nyq_gaussian_integer_identities :
    (∀ μ : Fin 4, ∀ t : Fin 16,
      gSum64 (fun col => gMul (nyqJ0 μ col) (nyqDf col t)) = (-2, 0)) ∧
    (∀ μ : Fin 4, ∀ t : Fin 16,
      gSum64 (fun col => gMul (nyqJ1 μ col) (nyqDf col t)) = (-12, 0)) ∧
    (∀ μ₁ μ₂ : Fin 4,
      gSum64 (fun col => gMul (nyqJ0 μ₁ col) (gConj (nyqJ0 μ₂ col))) =
        if μ₁ = μ₂ then (32, 0) else (0, 0)) ∧
    (∀ μ₁ μ₂ : Fin 4,
      gAdd
        (gSum64 (fun col => gMul (nyqJ0 μ₁ col) (gConj (nyqJ1 μ₂ col))))
        (gSum64 (fun col => gMul (nyqJ1 μ₁ col) (gConj (nyqJ0 μ₂ col)))) =
        if μ₁ = μ₂ then (0, 0) else (128, 0)) ∧
    (∀ μ₁ μ₂ : Fin 4,
      gSum64 (fun col => gMul (nyqJ1 μ₁ col) (gConj (nyqJ1 μ₂ col))) =
        if μ₁ = μ₂ then (384, 0) else (256, 0)) := by
  decide

/-- Lift Gaussian integer `(re, im)` to `ℂ`. -/
noncomputable def gToC (a : GInt) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

private lemma gToC_add (a b : GInt) : gToC (gAdd a b) = gToC a + gToC b := by
  unfold gToC gAdd
  push_cast
  ring

private lemma gToC_mul (a b : GInt) : gToC (gMul a b) = gToC a * gToC b := by
  unfold gToC gMul
  push_cast
  calc
    ((a.1 : ℂ) * b.1 - a.2 * b.2) + ((a.1 : ℂ) * b.2 + a.2 * b.1) * Complex.I
        = (a.1 : ℂ) * b.1 + (a.2 : ℂ) * b.2 * (Complex.I ^ 2) +
          ((a.1 : ℂ) * b.2 + a.2 * b.1) * Complex.I := by
            rw [Complex.I_sq]; ring
    _ = ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) * ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I) := by ring

private lemma gToC_conj (a : GInt) : gToC (gConj a) = star (gToC a) := by
  unfold gToC gConj
  simp [Complex.conj_I]

private lemma gToC_sum64 (f : Fin 16 × Fin 4 → GInt) :
    gToC (gSum64 f) = ∑ col : Fin 16 × Fin 4, gToC (f col) := by
  have hgen : ∀ (L : List (Fin 4)) (s : Fin 16) (init : GInt),
      gToC (L.foldl (fun a ν => gAdd a (f (s, ν))) init) =
        gToC init + (L.map fun ν => gToC (f (s, ν))).sum := by
    intro L s
    induction L with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih (gAdd init (f (s, x))), gToC_add]
      ring
  have hgen16 : ∀ (L : List (Fin 16)) (init : GInt),
      gToC (L.foldl
        (fun acc s => (List.finRange 4).foldl (fun a ν => gAdd a (f (s, ν))) acc) init) =
        gToC init + (L.map fun s => ((List.finRange 4).map fun ν => gToC (f (s, ν))).sum).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons s ss ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _, hgen]
      ring
  unfold gSum64
  rw [hgen16]
  have hz : gToC (0, 0) = 0 := by unfold gToC; simp
  rw [hz, zero_add, Fintype.sum_prod_type]
  have h16 : ∀ g : Fin 16 → ℂ, ((List.finRange 16).map g).sum = ∑ s : Fin 16, g s := by
    intro g
    rw [← List.sum_toFinset _ (List.nodup_finRange 16), List.toFinset_finRange]
  have h4 : ∀ g : Fin 4 → ℂ, ((List.finRange 4).map g).sum = ∑ ν : Fin 4, g ν := by
    intro g
    rw [← List.sum_toFinset _ (List.nodup_finRange 4), List.toFinset_finRange]
  rw [h16]
  refine Finset.sum_congr rfl fun s _ => h4 _

/-- Exact `4 × 64` Nyquist Bloch Jacobian `J_K(w)` at `k₀ = (π/2, π/2, π/2, π/2)`. -/
noncomputable def J_Nyq_C (w : ℝ) : Matrix (Fin 4) (Fin 16 × Fin 4) ℂ :=
  ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ) •
    (Matrix.of (fun μ col => gToC (nyqJ0 μ col)) +
      (w : ℂ) • Matrix.of (fun μ col => gToC (nyqJ1 μ col)))

/-- Exact `64 × 16` Nyquist fine-lattice covariant exterior derivative `D_f`. -/
noncomputable def Df_Nyq_C : Matrix (Fin 16 × Fin 4) (Fin 16) ℂ :=
  Matrix.of fun row t => gToC (nyqDf row t)

/-- Coarse Landau-transverse projector `P_c = I_4 - (1/4) 1_{4×4}` on `ker(d_c†)`. -/
noncomputable def P_c : Matrix (Fin 4) (Fin 4) ℂ :=
  1 - ((1 / 4 : ℝ) : ℂ) • Matrix.of (fun _ _ => (1 : ℂ))

/-- Exact linearized gauge covariance at the Nyquist corner for all `w` with `1 + 6w ≠ 0`:
`J_K(w) D_f = (-1/2) 1_{4×16} = d_c 1_{16}ᵀ`, hence `P_c J_K(w) D_f = 0`. -/
theorem bloch_nyquist_gauge_covariance (w : ℝ) (hw : 1 + 6 * w ≠ 0) :
    J_Nyq_C w * Df_Nyq_C = Matrix.of (fun _ _ => (-1 / 2 : ℂ)) ∧
    P_c * J_Nyq_C w * Df_Nyq_C = 0 := by
  have hJ : J_Nyq_C w * Df_Nyq_C = Matrix.of (fun _ _ => (-1 / 2 : ℂ)) := by
    ext μ t
    have h0 :
        (∑ col : Fin 16 × Fin 4, gToC (nyqJ0 μ col) * gToC (nyqDf col t)) = (-2 : ℂ) := by
      have hg := congrArg gToC (nyq_gaussian_integer_identities.1 μ t)
      rw [gToC_sum64] at hg
      have hmul :
          (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ0 μ col) (nyqDf col t))) =
            ∑ col : Fin 16 × Fin 4, gToC (nyqJ0 μ col) * gToC (nyqDf col t) :=
        Finset.sum_congr rfl fun col _ => gToC_mul _ _
      rw [← hmul, hg]
      unfold gToC
      simp
    have h1 :
        (∑ col : Fin 16 × Fin 4, gToC (nyqJ1 μ col) * gToC (nyqDf col t)) = (-12 : ℂ) := by
      have hg := congrArg gToC (nyq_gaussian_integer_identities.2.1 μ t)
      rw [gToC_sum64] at hg
      have hmul :
          (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ1 μ col) (nyqDf col t))) =
            ∑ col : Fin 16 × Fin 4, gToC (nyqJ1 μ col) * gToC (nyqDf col t) :=
        Finset.sum_congr rfl fun col _ => gToC_mul _ _
      rw [← hmul, hg]
      unfold gToC
      simp
    simp only [J_Nyq_C, Df_Nyq_C, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hexp :
        (∑ j : Fin 16 × Fin 4,
          ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ) * (gToC (nyqJ0 μ j) + (w : ℂ) * gToC (nyqJ1 μ j)) *
            gToC (nyqDf j t)) =
          ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ) *
            ((∑ j : Fin 16 × Fin 4, gToC (nyqJ0 μ j) * gToC (nyqDf j t)) +
              (w : ℂ) * (∑ j : Fin 16 × Fin 4, gToC (nyqJ1 μ j) * gToC (nyqDf j t))) := by
      have hterm : ∀ j : Fin 16 × Fin 4,
          ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ) * (gToC (nyqJ0 μ j) + (w : ℂ) * gToC (nyqJ1 μ j)) *
            gToC (nyqDf j t) =
          ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ) *
            (gToC (nyqJ0 μ j) * gToC (nyqDf j t) +
              (w : ℂ) * (gToC (nyqJ1 μ j) * gToC (nyqDf j t))) := fun j => by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, h0, h1]
    have hc : (1 + 6 * (w : ℂ)) ≠ 0 := by exact_mod_cast hw
    push_cast
    field_simp [hc]
    ring
  refine ⟨hJ, ?_⟩
  rw [Matrix.mul_assoc, hJ]
  ext i j
  fin_cases i <;> simp [P_c, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] <;> norm_num

/-- Exact closed-form `4 × 64` Nyquist Schur transverse Gram matrix:
`P_c J_K(w) J_K(w)† P_c = [2 (1 - 2w)^2 / (1 + 6w)^2] P_c` for all `w` with `1 + 6w ≠ 0`. -/
theorem bloch_nyquist_transverse_gram (w : ℝ) (hw : 1 + 6 * w ≠ 0) :
    P_c * J_Nyq_C w * (J_Nyq_C w).conjTranspose * P_c =
      ((2 * (1 - 2 * w) ^ 2 / (1 + 6 * w) ^ 2 : ℝ) : ℂ) • P_c := by
  let A0 : Matrix (Fin 4) (Fin 16 × Fin 4) ℂ := Matrix.of fun μ col => gToC (nyqJ0 μ col)
  let A1 : Matrix (Fin 4) (Fin 16 × Fin 4) ℂ := Matrix.of fun μ col => gToC (nyqJ1 μ col)
  let c : ℂ := ((1 / (4 * (1 + 6 * w)) : ℝ) : ℂ)
  have hstar_c : star c = c := Complex.conj_ofReal _
  have hstar_w : star (w : ℂ) = (w : ℂ) := Complex.conj_ofReal _
  have hJJH :
      J_Nyq_C w * (J_Nyq_C w).conjTranspose =
        (c * c) • (A0 * A0.conjTranspose + (w : ℂ) • (A0 * A1.conjTranspose + A1 * A0.conjTranspose) +
          ((w : ℂ) ^ 2) • (A1 * A1.conjTranspose)) := by
    have hconj : (J_Nyq_C w).conjTranspose =
        c • (A0.conjTranspose + (w : ℂ) • A1.conjTranspose) := by
      ext col μ
      simp [J_Nyq_C, A0, A1, c, Matrix.conjTranspose_apply, hstar_w]
      ring
    calc
      J_Nyq_C w * (J_Nyq_C w).conjTranspose
          = (c • (A0 + (w : ℂ) • A1)) * (c • (A0.conjTranspose + (w : ℂ) • A1.conjTranspose)) := by
              rw [hconj]; rfl
      _ = (c * c) • ((A0 + (w : ℂ) • A1) * (A0.conjTranspose + (w : ℂ) • A1.conjTranspose)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (c * c) • (A0 * A0.conjTranspose + (w : ℂ) • (A0 * A1.conjTranspose + A1 * A0.conjTranspose) +
            ((w : ℂ) ^ 2) • (A1 * A1.conjTranspose)) := by
              congr 1
              ext i j
              simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
              ring
  let Jmat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have h00 : A0 * A0.conjTranspose = (32 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    have hg := congrArg gToC (nyq_gaussian_integer_identities.2.2.1 i j)
    rw [gToC_sum64] at hg
    have hmul :
        (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ0 i col) (gConj (nyqJ0 j col)))) =
          (A0 * A0.conjTranspose) i j := by
      simp only [A0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [gToC_mul, gToC_conj]
    rw [← hmul, hg]
    by_cases hij : i = j
    · subst hij; simp [gToC]
    · simp [hij, gToC]
  have h01 : A0 * A1.conjTranspose + A1 * A0.conjTranspose =
      (128 : ℂ) • (Jmat - (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    ext i j
    have hg := congrArg gToC (nyq_gaussian_integer_identities.2.2.2.1 i j)
    rw [gToC_add, gToC_sum64, gToC_sum64] at hg
    have hmul :
        (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ0 i col) (gConj (nyqJ1 j col)))) +
          (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ1 i col) (gConj (nyqJ0 j col)))) =
            (A0 * A1.conjTranspose + A1 * A0.conjTranspose) i j := by
      simp only [A0, A1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun col _ => ?_ <;> rw [gToC_mul, gToC_conj]
    rw [← hmul, hg]
    by_cases hij : i = j
    · subst hij; simp [gToC, Jmat]
    · simp [hij, gToC, Jmat]
  have h11 : A1 * A1.conjTranspose =
      (128 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (256 : ℂ) • Jmat := by
    ext i j
    have hg := congrArg gToC (nyq_gaussian_integer_identities.2.2.2.2 i j)
    rw [gToC_sum64] at hg
    have hmul :
        (∑ col : Fin 16 × Fin 4, gToC (gMul (nyqJ1 i col) (gConj (nyqJ1 j col)))) =
          (A1 * A1.conjTranspose) i j := by
      simp only [A1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [gToC_mul, gToC_conj]
    rw [← hmul, hg]
    by_cases hij : i = j
    · subst hij; simp [gToC, Jmat]; norm_num
    · simp [hij, gToC, Jmat]
  have hPc_sq : P_c * P_c = P_c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P_c, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] <;> norm_num
  have hPc_J : P_c * Jmat = 0 := by
    ext i j
    fin_cases i <;> simp [P_c, Jmat, Matrix.mul_apply, Matrix.one_apply]
  have hexpand :
      P_c * ((32 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (w : ℂ) • ((128 : ℂ) • (Jmat - (1 : Matrix (Fin 4) (Fin 4) ℂ))) +
        ((w : ℂ) ^ 2) • ((128 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (256 : ℂ) • Jmat)) * P_c =
      (32 * (1 - 2 * (w : ℂ)) ^ 2) • P_c := by
    have hmul1 :
        P_c * ((32 : ℂ) • 1 + (w : ℂ) • ((128 : ℂ) • (Jmat - 1)) +
            ((w : ℂ) ^ 2) • ((128 : ℂ) • 1 + (256 : ℂ) • Jmat)) =
          (32 - 128 * (w : ℂ) + 128 * (w : ℂ) ^ 2) • P_c := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hPc_J]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    rw [hmul1, Matrix.smul_mul, hPc_sq]
    congr 1
    ring
  have hAssoc : P_c * J_Nyq_C w * (J_Nyq_C w).conjTranspose * P_c =
      P_c * (J_Nyq_C w * (J_Nyq_C w).conjTranspose) * P_c := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc, hJJH, Matrix.mul_smul, Matrix.smul_mul, h00, h01, h11, hexpand, smul_smul]
  congr 1
  have hc : (1 + 6 * (w : ℂ)) ≠ 0 := by exact_mod_cast hw
  dsimp [c]
  push_cast
  field_simp [hc]
  ring

end

end TauCore.Pillar9

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 10: `SO(10)` Orbifold Doublet–Triplet Splitting, Complete `Z_4^R`, HMY & `(3,2)` Bipartitions (`C78`, `C79`)

This module formalizes all algebraic and combinatorial theorems of `C78` and `C79`
(`verify_tau_d5_d6_proton_decay_uv_closure_4gate.py` &
`verify_tau_bgw_mirage_wino_fricke_pdecay_closure_4gate.py`):

1. **Explicit `10 × 10` `SO(10)` Orbifold Parity Projection (`P_ps`) on `45` and `10_H` (`C79` P4)**:
   - Explicit `45`-element `so(10)` basis over `ℤ` in the `5 + 5bar` invariant metric `S_metric10`.
   - Parity involution `P_ps = diag(-1,-1,-1,1,1,-1,-1,-1,1,1)` commutes with `S_metric10` and
     splits the `45`-dimensional Lie algebra into `21` parity-even generators (`so(6) ⊕ so(4)`,
     forming an exact Lie subalgebra) and `24` parity-odd coset generators (`dim ℚ = 45 → 21`).
   - On `10_H`, `P_ps` keeps `4` electroweak doublet zero modes (`+1`) and projects out `6`
     color-triplet components (`-1`).
2. **Complete `12`-Operator `Z_4^R` Selection Table & Hidden `D_4` `N_v = 1` (`C79` P4)**:
   - Verifies superpotential `ZMod 4` charges across all `12` operators (allowing Yukawa, Seesaw,
     Weinberg, Twin-Triplet `R2`, forbidding bare `μ`, `d=4` RPV, `d=5` `QQQL/uudc`, diag triplet)
     and proves `N_v = 1` (`A_{D_4} = 5 ≡ 1 mod 2`, `c_{2,eff} = 17/3`) is uniquely selected
     among `N_v ∈ {0, 1}` at `k_{D_4} = 1`.
3. **Exact HMY (1993) Triplet-Mass Beta-Function & Cutoff Cancellation (`C79` P2)**:
   - Exact `1`-loop `SU(5)` universality `b_MSSM + Δb_{HC} + Δb_{XY} + Δb_Σ = (-3, -3, -3)` and
     exact independence of `hmy · α⁻¹(M_Z)` from the UV unification cutoff `ln Λ` (`tL`).
4. **Exhaustive `32`-Bipartition `(3,2)` vs `(4,1)` & Kirchhoff Dominance (`C78`)**:
   - Across all `2^5 = 32` bipartitions of `5` vertices: `20` vs `10` balanced splits (`2×`), cut
     flux `6` vs `4` (`3/2×`), Kirchhoff spanning-tree determinants `12` vs `1` (`12×`), and exact
     variational Fiedler algebraic connectivity `λ_2(K_{3,2}) = 2` vs `λ_2(K_{4,1}) = 1` (`2×`).
-/

namespace TauCore.Pillar10

public section

open scoped BigOperators
open Matrix

/-! ## 1. Explicit `10 × 10` `SO(10)` Orbifold Parity Projection on `45` and `10_H` (`C79` P4) -/

/-- `5 + 5bar` invariant symmetric bilinear form `S_metric10 = [[0, I_5], [I_5, 0]]`. -/
def S_metric10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if i.val + 5 = j.val ∨ j.val + 5 = i.val then 1 else 0

/-- Diagonal entry of `P_ps = diag(-1,-1,-1,1,1,-1,-1,-1,1,1)`. -/
def diagP10 (i : Fin 10) : ℤ :=
  if (i.val < 3) ∨ (5 ≤ i.val ∧ i.val < 8) then -1 else 1

/-- Pati–Salam orbifold parity involution `P_ps = diag(-1,-1,-1,1,1,-1,-1,-1,1,1)`. -/
def P_ps10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.diagonal diagP10

/-- The `10` strictly increasing upper-triangular index pairs `(i, j)` in `Fin 5`. -/
def pair10 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4)
  | 9 => (3, 4)

/-- Shift `Fin 5` index `i` by `+5` into `Fin 10`. -/
def shift5 (i : Fin 5) : Fin 10 := ⟨i.val + 5, by omega⟩

/-- Lift `Fin 5` index `i` into upper `Fin 10` block. -/
def lift5 (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩

/-- Explicit `45`-element `so(10)` Lie-algebra basis over `ℤ` in the `5 + 5bar` basis
(`0..24` = `A_{ij}` block, `25..34` = skew `B_{ij}`, `35..44` = skew `C_{ij}`). -/
def so10BasisZ (k : Fin 45) : Matrix (Fin 10) (Fin 10) ℤ :=
  if h1 : k.val < 25 then
    let i : Fin 5 := ⟨k.val / 5, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 5 := ⟨k.val % 5, Nat.mod_lt _ (by norm_num)⟩
    Matrix.of fun r c =>
      (if r = lift5 i ∧ c = lift5 j then 1 else 0) +
      (if r = shift5 j ∧ c = shift5 i then -1 else 0)
  else if h2 : k.val < 35 then
    let p := pair10 ⟨k.val - 25, by omega⟩
    Matrix.of fun r c =>
      (if r = lift5 p.1 ∧ c = shift5 p.2 then 1 else 0) +
      (if r = lift5 p.2 ∧ c = shift5 p.1 then -1 else 0)
  else
    let p := pair10 ⟨k.val - 35, by omega⟩
    Matrix.of fun r c =>
      (if r = shift5 p.1 ∧ c = lift5 p.2 then 1 else 0) +
      (if r = shift5 p.2 ∧ c = lift5 p.1 then -1 else 0)

/-- The `21` parity-even generator indices inside `Fin 45` (`13` in `A`, `4` in `B`, `4` in `C`). -/
def so10EvenIndices (j : Fin 21) : Fin 45 :=
  ![0, 1, 2, 5, 6, 7, 10, 11, 12, 18, 19, 23, 24, 25, 26, 29, 34, 35, 36, 39, 44] j

/-- Computable Boolean membership in the `21` parity-even generator indices. -/
def isEven45 (k : Fin 45) : Bool :=
  (List.finRange 21).any fun j => so10EvenIndices j == k

private lemma isEven45_iff (k : Fin 45) :
    isEven45 k = true ↔ ∃ j : Fin 21, so10EvenIndices j = k := by
  simp [isEven45, List.mem_finRange]

private lemma conj_P_ps10_entry (M : Matrix (Fin 10) (Fin 10) ℤ) (r c : Fin 10) :
    (P_ps10 * M * P_ps10) r c = diagP10 r * M r c * diagP10 c := by
  simp [P_ps10, Matrix.mul_apply, Matrix.diagonal]

private lemma so10_even_idx_bool_check :
    ∀ k : Fin 45, ∀ r c : Fin 10,
      diagP10 r * so10BasisZ k r c * diagP10 c =
        cond (isEven45 k) (so10BasisZ k r c) (-(so10BasisZ k r c)) := by
  decide

private lemma so10_basis_skew_check :
    (∀ k : Fin 45, (so10BasisZ k).transpose * S_metric10 + S_metric10 * so10BasisZ k = 0) ∧
    P_ps10 * P_ps10 = 1 ∧
    P_ps10.transpose * S_metric10 * P_ps10 = S_metric10 := by
  decide

/-- Involution & `so(10)` membership certificates over `ℤ`. -/
theorem so10_orbifold_basis_membership_and_involution :
    P_ps10 * P_ps10 = 1 ∧
    P_ps10.transpose * S_metric10 * P_ps10 = S_metric10 ∧
    (∀ k : Fin 45, (so10BasisZ k).transpose * S_metric10 + S_metric10 * so10BasisZ k = 0) :=
  ⟨so10_basis_skew_check.2.1, so10_basis_skew_check.2.2, so10_basis_skew_check.1⟩

private lemma so10EvenIndices_inj : Function.Injective so10EvenIndices := by
  decide

private lemma so10_conj_eq_pos (k : Fin 45) (hk : ∃ j : Fin 21, so10EvenIndices j = k) :
    P_ps10 * so10BasisZ k * P_ps10 = so10BasisZ k := by
  ext r c
  rw [conj_P_ps10_entry]
  have h := so10_even_idx_bool_check k r c
  have hb : isEven45 k = true := (isEven45_iff k).mpr hk
  simpa [hb] using h

private lemma so10_conj_eq_neg (k : Fin 45) (hk : ¬ ∃ j : Fin 21, so10EvenIndices j = k) :
    P_ps10 * so10BasisZ k * P_ps10 = -(so10BasisZ k) := by
  ext r c
  rw [conj_P_ps10_entry]
  have h := so10_even_idx_bool_check k r c
  have hb : isEven45 k = false := Bool.eq_false_iff.mpr fun htr => hk ((isEven45_iff k).mp htr)
  simpa [hb] using h

private lemma so10BasisZ_ne_zero : ∀ k : Fin 45, so10BasisZ k ≠ -(so10BasisZ k) := by
  decide

/-- Parity splitting of all `45` generators into `21` Pati–Salam (`+1`) and `24` coset (`-1`). -/
theorem so10_orbifold_45_splits_21_plus_24 :
    (∀ k : Fin 45,
      P_ps10 * so10BasisZ k * P_ps10 = so10BasisZ k ∨
      P_ps10 * so10BasisZ k * P_ps10 = -(so10BasisZ k)) ∧
    (Finset.univ.filter fun k : Fin 45 => P_ps10 * so10BasisZ k * P_ps10 = so10BasisZ k).card = 21 ∧
    (Finset.univ.filter fun k : Fin 45 => P_ps10 * so10BasisZ k * P_ps10 = -(so10BasisZ k)).card = 24 := by
  have heven :
      (Finset.univ.filter fun k : Fin 45 => P_ps10 * so10BasisZ k * P_ps10 = so10BasisZ k) =
        Finset.univ.image so10EvenIndices := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_contra hnot
      have hneg := so10_conj_eq_neg k hnot
      exact so10BasisZ_ne_zero k (h.symm.trans hneg)
    · intro h
      exact so10_conj_eq_pos k h
  have hodd :
      (Finset.univ.filter fun k : Fin 45 => P_ps10 * so10BasisZ k * P_ps10 = -(so10BasisZ k)) =
        Finset.univ \ Finset.univ.image so10EvenIndices := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · intro h hex
      have hpos := so10_conj_eq_pos k hex
      exact so10BasisZ_ne_zero k (hpos.symm.trans h)
    · intro h
      exact so10_conj_eq_neg k h
  have himg : (Finset.univ.image so10EvenIndices).card = 21 := by
    rw [Finset.card_image_of_injective _ so10EvenIndices_inj]
    simp
  refine ⟨fun k => ?_, ?_, ?_⟩
  · by_cases hk : ∃ j : Fin 21, so10EvenIndices j = k
    · exact Or.inl (so10_conj_eq_pos k hk)
    · exact Or.inr (so10_conj_eq_neg k hk)
  · rw [heven, himg]
  · rw [hodd, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, himg]

/-- Rational `5 + 5bar` invariant metric `S_metric10Q` and parity involution `P_ps10Q`. -/
def S_metric10Q : Matrix (Fin 10) (Fin 10) ℚ := S_metric10.map (Int.castRingHom ℚ)
def P_ps10Q : Matrix (Fin 10) (Fin 10) ℚ := P_ps10.map (Int.castRingHom ℚ)
def so10BasisQ (k : Fin 45) : Matrix (Fin 10) (Fin 10) ℚ :=
  (so10BasisZ k).map (Int.castRingHom ℚ)

/-- Full Lie-algebra subspace `so(10) = { M : Mᵀ S + S M = 0 }` over `ℚ`. -/
def so10Submodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := { M | M.transpose * S_metric10Q + S_metric10Q * M = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add] at hA hB ⊢
    calc
      A.transpose * S_metric10Q + B.transpose * S_metric10Q +
          (S_metric10Q * A + S_metric10Q * B)
          = (A.transpose * S_metric10Q + S_metric10Q * A) +
            (B.transpose * S_metric10Q + S_metric10Q * B) := by abel
      _ = 0 + 0 := by rw [hA, hB]
      _ = 0 := zero_add 0
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add] at hA ⊢
    rw [hA, smul_zero]

/-- Parity-even Pati–Salam subspace `so(10)^{P=+1} = { M ∈ so(10) | P M P = M }`. -/
def so10EvenSubmodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := { M | M ∈ so10Submodule ∧ P_ps10Q * M * P_ps10Q = M }
  zero_mem' := ⟨so10Submodule.zero_mem, by simp⟩
  add_mem' := by
    intro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    refine ⟨so10Submodule.add_mem hA1 hB1, ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hA2, hB2]
  smul_mem' := by
    intro r A ⟨hA1, hA2⟩
    refine ⟨so10Submodule.smul_mem r hA1, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hA2]

/-- Extract the `45` independent coordinates of `M ∈ so(10)`. -/
def extract45 {α : Type*} (M : Matrix (Fin 10) (Fin 10) α) (k : Fin 45) : α :=
  if h1 : k.val < 25 then
    let i : Fin 5 := ⟨k.val / 5, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 5 := ⟨k.val % 5, Nat.mod_lt _ (by norm_num)⟩
    M (lift5 i) (lift5 j)
  else if h2 : k.val < 35 then
    let p := pair10 ⟨k.val - 25, by omega⟩
    M (lift5 p.1) (shift5 p.2)
  else
    let p := pair10 ⟨k.val - 35, by omega⟩
    M (shift5 p.1) (lift5 p.2)

private lemma map_int_mul10 (A B : Matrix (Fin 10) (Fin 10) ℤ) :
    (A * B).map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma so10Basis_mem (k : Fin 45) : so10BasisQ k ∈ so10Submodule := by
  have hz := so10_orbifold_basis_membership_and_involution.2.2 k
  change (so10BasisQ k).transpose * S_metric10Q + S_metric10Q * so10BasisQ k = 0
  have ht : (so10BasisQ k).transpose = (so10BasisZ k).transpose.map (Int.castRingHom ℚ) := by
    ext i j; simp [so10BasisQ]
  rw [ht, so10BasisQ, S_metric10Q, ← map_int_mul10, ← map_int_mul10]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => (M i j : ℚ)) hz
  simpa using hij

private lemma extract45Z_basis :
    ∀ k l : Fin 45, extract45 (so10BasisZ k) l = if k = l then 1 else 0 := by
  decide

private lemma extract45_basis (k l : Fin 45) :
    extract45 (so10BasisQ k) l = if k = l then 1 else 0 := by
  have h := congrArg (Int.castRingHom ℚ) (extract45Z_basis k l)
  have hval : ((extract45 (so10BasisZ k) l : ℤ) : ℚ) = extract45 (so10BasisQ k) l := by
    unfold extract45 so10BasisQ
    split_ifs <;> simp
  rw [← hval]
  simpa using h

private lemma extract45_add (M N : Matrix (Fin 10) (Fin 10) ℚ) (l : Fin 45) :
    extract45 (M + N) l = extract45 M l + extract45 N l := by
  unfold extract45
  split_ifs <;> simp

private lemma extract45_smul (r : ℚ) (M : Matrix (Fin 10) (Fin 10) ℚ) (l : Fin 45) :
    extract45 (r • M) l = r * extract45 M l := by
  unfold extract45
  split_ifs <;> simp

private lemma fin10_sum_eq (g : Fin 10 → ℚ) :
    (∑ x : Fin 10, g x) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma S_metric10Q_row_lift5 (i : Fin 5) (X : Matrix (Fin 10) (Fin 10) ℚ) (c : Fin 10) :
    (S_metric10Q * X) (lift5 i) c = X (shift5 i) c := by
  simp only [Matrix.mul_apply, S_metric10Q, Matrix.map_apply, fin10_sum_eq]
  fin_cases i <;> simp [S_metric10, lift5, shift5]

private lemma S_metric10Q_row_shift5 (i : Fin 5) (X : Matrix (Fin 10) (Fin 10) ℚ) (c : Fin 10) :
    (S_metric10Q * X) (shift5 i) c = X (lift5 i) c := by
  simp only [Matrix.mul_apply, S_metric10Q, Matrix.map_apply, fin10_sum_eq]
  fin_cases i <;> simp [S_metric10, lift5, shift5]

private lemma mul_S_metric10Q_col_lift5 (X : Matrix (Fin 10) (Fin 10) ℚ) (r : Fin 10) (j : Fin 5) :
    (X * S_metric10Q) r (lift5 j) = X r (shift5 j) := by
  simp only [Matrix.mul_apply, S_metric10Q, Matrix.map_apply, fin10_sum_eq]
  fin_cases j <;> simp [S_metric10, lift5, shift5]

private lemma mul_S_metric10Q_col_shift5 (X : Matrix (Fin 10) (Fin 10) ℚ) (r : Fin 10) (j : Fin 5) :
    (X * S_metric10Q) r (shift5 j) = X r (lift5 j) := by
  simp only [Matrix.mul_apply, S_metric10Q, Matrix.map_apply, fin10_sum_eq]
  fin_cases j <;> simp [S_metric10, lift5, shift5]

private lemma eq_zero_of_extract45_eq_zero (M : Matrix (Fin 10) (Fin 10) ℚ)
    (hM : M ∈ so10Submodule) (hex : extract45 M = 0) : M = 0 := by
  have hskewS : ∀ r c : Fin 10, (M.transpose * S_metric10Q + S_metric10Q * M) r c = 0 :=
    fun r c => congrArg (fun X : Matrix (Fin 10) (Fin 10) ℚ => X r c) hM
  have hA : ∀ i j : Fin 5, M (lift5 i) (lift5 j) = 0 := by
    intro i j
    let k : Fin 45 := ⟨i.val * 5 + j.val, by omega⟩
    have hk := congrFun hex k
    have hk1 : k.val < 25 := by dsimp [k]; omega
    have hdiv : k.val / 5 = i.val := by dsimp [k]; omega
    have hmod : k.val % 5 = j.val := by dsimp [k]; omega
    simpa [extract45, hk1, hdiv, hmod] using hk
  have hB_upper : ∀ m : Fin 10, M (lift5 (pair10 m).1) (shift5 (pair10 m).2) = 0 := by
    intro m
    let k : Fin 45 := ⟨25 + m.val, by omega⟩
    have hk := congrFun hex k
    have hk1 : ¬ (k.val < 25) := by dsimp [k]; omega
    have hk2 : k.val < 35 := by dsimp [k]; omega
    have hsub : (⟨k.val - 25, by omega⟩ : Fin 10) = m := by ext; dsimp [k]; omega
    simpa [extract45, hk1, hk2, hsub] using hk
  have hC_upper : ∀ m : Fin 10, M (shift5 (pair10 m).1) (lift5 (pair10 m).2) = 0 := by
    intro m
    let k : Fin 45 := ⟨35 + m.val, by omega⟩
    have hk := congrFun hex k
    have hk1 : ¬ (k.val < 25) := by dsimp [k]; omega
    have hk2 : ¬ (k.val < 35) := by dsimp [k]; omega
    have hsub : (⟨k.val - 35, by omega⟩ : Fin 10) = m := by ext; dsimp [k]; omega
    simpa [extract45, hk1, hk2, hsub] using hk
  have hC_skew : ∀ i j : Fin 5, M (shift5 j) (lift5 i) + M (shift5 i) (lift5 j) = 0 := by
    intro i j
    have he := hskewS (lift5 i) (lift5 j)
    rw [Matrix.add_apply, mul_S_metric10Q_col_lift5, S_metric10Q_row_lift5,
      Matrix.transpose_apply] at he
    exact he
  have hB_skew : ∀ i j : Fin 5, M (lift5 j) (shift5 i) + M (lift5 i) (shift5 j) = 0 := by
    intro i j
    have he := hskewS (shift5 i) (shift5 j)
    rw [Matrix.add_apply, mul_S_metric10Q_col_shift5, S_metric10Q_row_shift5,
      Matrix.transpose_apply] at he
    exact he
  have hD_rel : ∀ i j : Fin 5, M (shift5 i) (shift5 j) = -M (lift5 j) (lift5 i) := by
    intro i j
    have he := hskewS (lift5 i) (shift5 j)
    rw [Matrix.add_apply, mul_S_metric10Q_col_shift5, S_metric10Q_row_lift5,
      Matrix.transpose_apply] at he
    linarith
  have hB_lt : ∀ a b : Fin 5, a < b → M (lift5 a) (shift5 b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact (by simpa [pair10] using hB_upper 0)
      | exact (by simpa [pair10] using hB_upper 1)
      | exact (by simpa [pair10] using hB_upper 2)
      | exact (by simpa [pair10] using hB_upper 3)
      | exact (by simpa [pair10] using hB_upper 4)
      | exact (by simpa [pair10] using hB_upper 5)
      | exact (by simpa [pair10] using hB_upper 6)
      | exact (by simpa [pair10] using hB_upper 7)
      | exact (by simpa [pair10] using hB_upper 8)
      | exact (by simpa [pair10] using hB_upper 9)
      | (exfalso; revert hab; decide)
  have hC_lt : ∀ a b : Fin 5, a < b → M (shift5 a) (lift5 b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact (by simpa [pair10] using hC_upper 0)
      | exact (by simpa [pair10] using hC_upper 1)
      | exact (by simpa [pair10] using hC_upper 2)
      | exact (by simpa [pair10] using hC_upper 3)
      | exact (by simpa [pair10] using hC_upper 4)
      | exact (by simpa [pair10] using hC_upper 5)
      | exact (by simpa [pair10] using hC_upper 6)
      | exact (by simpa [pair10] using hC_upper 7)
      | exact (by simpa [pair10] using hC_upper 8)
      | exact (by simpa [pair10] using hC_upper 9)
      | (exfalso; revert hab; decide)
  have hB : ∀ i j : Fin 5, M (lift5 i) (shift5 j) = 0 := fun i j => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hB_lt i j hlt
    · have := hB_skew i i; linarith
    · have := hB_skew j i; have := hB_lt j i hgt; linarith
  have hC : ∀ i j : Fin 5, M (shift5 i) (lift5 j) = 0 := fun i j => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hC_lt i j hlt
    · have := hC_skew i i; linarith
    · have := hC_skew j i; have := hC_lt j i hgt; linarith
  have hD : ∀ i j : Fin 5, M (shift5 i) (shift5 j) = 0 := fun i j => by
    rw [hD_rel i j, hA j i, neg_zero]
  ext r c
  by_cases hr : r.val < 5 <;> by_cases hc : c.val < 5
  · have hr' : r = lift5 ⟨r.val, hr⟩ := by ext; rfl
    have hc' : c = lift5 ⟨c.val, hc⟩ := by ext; rfl
    rw [hr', hc']; exact hA _ _
  · have hr' : r = lift5 ⟨r.val, hr⟩ := by ext; rfl
    have hc' : c = shift5 ⟨c.val - 5, by omega⟩ := by ext; dsimp [shift5]; omega
    rw [hr', hc']; exact hB _ _
  · have hr' : r = shift5 ⟨r.val - 5, by omega⟩ := by ext; dsimp [shift5]; omega
    have hc' : c = lift5 ⟨c.val, hc⟩ := by ext; rfl
    rw [hr', hc']; exact hC _ _
  · have hr' : r = shift5 ⟨r.val - 5, by omega⟩ := by ext; dsimp [shift5]; omega
    have hc' : c = shift5 ⟨c.val - 5, by omega⟩ := by ext; dsimp [shift5]; omega
    rw [hr', hc']; exact hD _ _

private lemma so10EvenBasis_mem (j : Fin 21) : so10BasisQ (so10EvenIndices j) ∈ so10EvenSubmodule := by
  refine ⟨so10Basis_mem (so10EvenIndices j), ?_⟩
  have hz := so10_conj_eq_pos (so10EvenIndices j) ⟨j, rfl⟩
  rw [so10BasisQ, P_ps10Q, ← map_int_mul10, ← map_int_mul10]
  ext r c
  have hrc := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => (M r c : ℚ)) hz
  simpa using hrc

private def linearEquiv45 : (Fin 45 → ℚ) ≃ₗ[ℚ] so10Submodule :=
  { toFun := fun c => ⟨∑ k : Fin 45, c k • so10BasisQ k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (c k) (so10Basis_mem k)⟩
    map_add' := fun c d => by ext r c'; simp [Finset.sum_add_distrib, add_smul]
    map_smul' := fun r c => by ext r' c'; simp [Finset.smul_sum, smul_smul]
    invFun := fun M => extract45 M.1
    left_inv := fun c => by
      ext l
      change extract45 (∑ k : Fin 45, c k • so10BasisQ k) l = c l
      have hlin : ∀ s : Finset (Fin 45),
          extract45 (∑ k ∈ s, c k • so10BasisQ k) l = ∑ k ∈ s, c k * extract45 (so10BasisQ k) l := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [extract45]
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, extract45_add, extract45_smul, ih, Finset.sum_insert ha]
      rw [hlin]
      simp [extract45_basis]
    right_inv := fun M => by
      ext1
      let S : Matrix (Fin 10) (Fin 10) ℚ := ∑ k : Fin 45, extract45 M.1 k • so10BasisQ k
      have hS_mem : S ∈ so10Submodule :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (so10Basis_mem k)
      have hex_zero : extract45 (S - M.1) = 0 := by
        ext l
        have hlin : ∀ s : Finset (Fin 45),
            extract45 (∑ k ∈ s, extract45 M.1 k • so10BasisQ k) l =
              ∑ k ∈ s, extract45 M.1 k * extract45 (so10BasisQ k) l := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [extract45]
          | @insert a s ha ih =>
              rw [Finset.sum_insert ha, extract45_add, extract45_smul, ih, Finset.sum_insert ha]
        have hsub : extract45 (S - M.1) l = extract45 S l - extract45 M.1 l := by
          rw [sub_eq_add_neg, extract45_add, show (-M.1 : Matrix (Fin 10) (Fin 10) ℚ) = (-1 : ℚ) • M.1 by simp,
              extract45_smul]
          ring
        rw [hsub]
        dsimp [S]
        rw [hlin]
        simp only [extract45_basis, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq' Finset.univ l, Finset.mem_univ, ↓reduceIte, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_extract45_eq_zero (S - M.1) (so10Submodule.sub_mem hS_mem M.2) hex_zero) }

/-- Exact linear dimensions over `ℚ`: `dim so(10) = 45` and `dim so(10)^{P=+1} = 21`. -/
theorem so10_orbifold_45_basis_finrank :
    Module.finrank ℚ ↥so10Submodule = 45 ∧
    Module.finrank ℚ ↥so10EvenSubmodule = 21 := by
  have h45 : Module.finrank ℚ ↥so10Submodule = 45 := by
    rw [LinearEquiv.finrank_eq linearEquiv45.symm]
    simp
  have heq_even : (Fin 21 → ℚ) ≃ₗ[ℚ] ↥so10EvenSubmodule :=
    { toFun := fun c => ⟨∑ j : Fin 21, c j • so10BasisQ (so10EvenIndices j),
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (so10EvenBasis_mem j)⟩
      map_add' := fun c d => by ext r c'; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by ext r' c'; simp [Finset.smul_sum, smul_smul]
      invFun := fun M j => extract45 M.1 (so10EvenIndices j)
      left_inv := fun c => by
        ext j
        change extract45 (∑ i : Fin 21, c i • so10BasisQ (so10EvenIndices i)) (so10EvenIndices j) = c j
        have hlin : ∀ s : Finset (Fin 21),
            extract45 (∑ i ∈ s, c i • so10BasisQ (so10EvenIndices i)) (so10EvenIndices j) =
              ∑ i ∈ s, c i * extract45 (so10BasisQ (so10EvenIndices i)) (so10EvenIndices j) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [extract45]
          | @insert a s ha ih =>
              rw [Finset.sum_insert ha, extract45_add, extract45_smul, ih, Finset.sum_insert ha]
        rw [hlin]
        simp_rw [extract45_basis]
        have hinj : ∀ i : Fin 21, (so10EvenIndices i = so10EvenIndices j) ↔ i = j :=
          fun i => ⟨fun h => so10EvenIndices_inj h, fun h => congrArg so10EvenIndices h⟩
        simp [hinj]
      right_inv := fun M => by
        ext1
        have hMsub : M.1 ∈ so10Submodule := M.2.1
        have hMp : P_ps10Q * M.1 * P_ps10Q = M.1 := M.2.2
        have hrecon : M.1 = ∑ k : Fin 45, extract45 M.1 k • so10BasisQ k := by
          have hr := congrArg Subtype.val (linearEquiv45.right_inv ⟨M.1, hMsub⟩)
          exact hr.symm
        have hcoeff_zero : ∀ k : Fin 45, (∀ j : Fin 21, so10EvenIndices j ≠ k) → extract45 M.1 k = 0 := by
          intro k hk
          have hLHS : P_ps10Q * M.1 * P_ps10Q =
              ∑ l : Fin 45, extract45 M.1 l • (P_ps10Q * so10BasisQ l * P_ps10Q) := by
            conv_lhs => rw [hrecon]
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          have hparity_all : ∀ l : Fin 45,
              P_ps10Q * so10BasisQ l * P_ps10Q =
                (if ∃ j : Fin 21, so10EvenIndices j = l then (1 : ℚ) else -1) • so10BasisQ l := by
            intro l
            by_cases hl : ∃ j : Fin 21, so10EvenIndices j = l
            · rcases hl with ⟨j, rfl⟩
              have hex : ∃ j' : Fin 21, so10EvenIndices j' = so10EvenIndices j := ⟨j, rfl⟩
              simp only [hex, ↓reduceIte, one_smul]
              exact (so10EvenBasis_mem j).2
            · simp only [hl, ↓reduceIte, neg_one_smul]
              have hnz := so10_conj_eq_neg l hl
              rw [so10BasisQ, P_ps10Q, ← map_int_mul10, ← map_int_mul10]
              ext r c
              have hrc := congrArg (fun X : Matrix (Fin 10) (Fin 10) ℤ => (X r c : ℚ)) hnz
              simpa using hrc
          have hM_alt : M.1 = ∑ l : Fin 45,
              (extract45 M.1 l * (if ∃ j : Fin 21, so10EvenIndices j = l then (1 : ℚ) else -1)) •
                so10BasisQ l := by
            conv_lhs => rw [← hMp, hLHS]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hparity_all l, smul_smul]
          have hexM := congrArg (fun X => extract45 X k) hM_alt
          have hlin2 : ∀ s : Finset (Fin 45),
              extract45 (∑ l ∈ s, (extract45 M.1 l *
                (if ∃ j : Fin 21, so10EvenIndices j = l then (1 : ℚ) else -1)) • so10BasisQ l) k =
              ∑ l ∈ s, (extract45 M.1 l *
                (if ∃ j : Fin 21, so10EvenIndices j = l then (1 : ℚ) else -1)) *
                  extract45 (so10BasisQ l) k := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [extract45]
            | @insert a s ha ih =>
                rw [Finset.sum_insert ha, extract45_add, extract45_smul, ih, Finset.sum_insert ha]
          rw [hlin2] at hexM
          simp_rw [extract45_basis] at hexM
          have hnot_ex : ¬ (∃ j : Fin 21, so10EvenIndices j = k) := fun ⟨j, hj⟩ => hk j hj
          simp [hnot_ex] at hexM
          linarith
        have hsum_eq :
            (∑ j : Fin 21, extract45 M.1 (so10EvenIndices j) • so10BasisQ (so10EvenIndices j)) =
              ∑ k : Fin 45, extract45 M.1 k • so10BasisQ k := by
          have hmap :
              (∑ j : Fin 21, extract45 M.1 (so10EvenIndices j) • so10BasisQ (so10EvenIndices j)) =
                ∑ k ∈ Finset.univ.image so10EvenIndices, extract45 M.1 k • so10BasisQ k := by
            symm
            exact Finset.sum_image fun a _ b _ h => so10EvenIndices_inj h
          rw [hmap]
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hknot => ?_
          have hk : ∀ j : Fin 21, so10EvenIndices j ≠ k := fun j hj =>
            hknot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          rw [hcoeff_zero k hk, zero_smul]
        change (∑ j : Fin 21, extract45 M.1 (so10EvenIndices j) • so10BasisQ (so10EvenIndices j)) = M.1
        rw [hsum_eq, ← hrecon] }
  have h21 : Module.finrank ℚ ↥so10EvenSubmodule = 21 := by
    rw [LinearEquiv.finrank_eq heq_even.symm]
    simp
  exact ⟨h45, h21⟩

/-- The parity-even Pati–Salam subspace `so(10)^{P=+1}` is closed under the Lie bracket
`[M₁, M₂] = M₁ M₂ - M₂ M₁`. -/
theorem so10_orbifold_even_lie_subalgebra
    (M₁ M₂ : Matrix (Fin 10) (Fin 10) ℚ)
    (h₁ : M₁ ∈ so10EvenSubmodule) (h₂ : M₂ ∈ so10EvenSubmodule) :
    M₁ * M₂ - M₂ * M₁ ∈ so10EvenSubmodule := by
  rcases h₁ with ⟨hm₁, hp₁⟩
  rcases h₂ with ⟨hm₂, hp₂⟩
  have hP2 : P_ps10Q * P_ps10Q = 1 := by
    have hz := so10_orbifold_basis_membership_and_involution.1
    rw [P_ps10Q, ← map_int_mul10]
    ext r c
    have hrc := congrArg (fun X : Matrix (Fin 10) (Fin 10) ℤ => (X r c : ℚ)) hz
    simpa [Matrix.one_apply] using hrc
  constructor
  · change (M₁ * M₂ - M₂ * M₁).transpose * S_metric10Q + S_metric10Q * (M₁ * M₂ - M₂ * M₁) = 0
    have hS1 : M₁.transpose * S_metric10Q = -(S_metric10Q * M₁) := eq_neg_of_add_eq_zero_left hm₁
    have hS2 : M₂.transpose * S_metric10Q = -(S_metric10Q * M₂) := eq_neg_of_add_eq_zero_left hm₂
    calc
      (M₁ * M₂ - M₂ * M₁).transpose * S_metric10Q + S_metric10Q * (M₁ * M₂ - M₂ * M₁)
          = M₂.transpose * (M₁.transpose * S_metric10Q) -
            M₁.transpose * (M₂.transpose * S_metric10Q) +
            S_metric10Q * (M₁ * M₂) - S_metric10Q * (M₂ * M₁) := by
              simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
                Matrix.mul_assoc]
              abel
      _ = M₂.transpose * (-(S_metric10Q * M₁)) -
            M₁.transpose * (-(S_metric10Q * M₂)) +
            S_metric10Q * (M₁ * M₂) - S_metric10Q * (M₂ * M₁) := by rw [hS1, hS2]
      _ = -(M₂.transpose * S_metric10Q) * M₁ +
            (M₁.transpose * S_metric10Q) * M₂ +
            S_metric10Q * (M₁ * M₂) - S_metric10Q * (M₂ * M₁) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              abel
      _ = -(-(S_metric10Q * M₂)) * M₁ + (-(S_metric10Q * M₁)) * M₂ +
            S_metric10Q * (M₁ * M₂) - S_metric10Q * (M₂ * M₁) := by rw [hS1, hS2]
      _ = 0 := by
              simp only [neg_neg, Matrix.neg_mul, Matrix.mul_assoc]
              abel
  · calc
      P_ps10Q * (M₁ * M₂ - M₂ * M₁) * P_ps10Q
          = P_ps10Q * M₁ * (P_ps10Q * P_ps10Q) * M₂ * P_ps10Q -
            P_ps10Q * M₂ * (P_ps10Q * P_ps10Q) * M₁ * P_ps10Q := by
              rw [hP2]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (P_ps10Q * M₁ * P_ps10Q) * (P_ps10Q * M₂ * P_ps10Q) -
            (P_ps10Q * M₂ * P_ps10Q) * (P_ps10Q * M₁ * P_ps10Q) := by
              simp only [Matrix.mul_assoc]
      _ = M₁ * M₂ - M₂ * M₁ := by rw [hp₁, hp₂]

/-- `10_H` orbifold doublet–triplet splitting: `4` electroweak doublet zero modes (`+1`) and
`6` color-triplet modes projected out (`-1`). -/
theorem so10_orbifold_10H_doublet_triplet_splitting :
    (Finset.univ.filter fun k : Fin 10 => P_ps10 k k = 1).card = 4 ∧
    (Finset.univ.filter fun k : Fin 10 => P_ps10 k k = -1).card = 6 := by
  decide

/-! ## 2. Complete `12`-Operator `Z_4^R` Selection & Hidden `D_4` `N_v = 1` (`C79` P4) -/

/-- Complete `12`-operator `Z_4^R` superpotential selection table (`W ≡ 2 mod 4` allowed)
with `q_{16} = 1`, `q_H = 0`, `q_{126bar} = 0`, `q_{126'} = 2`. -/
theorem z4r_complete_12_operator_selection :
    let q16 : ZMod 4 := 1
    let qH : ZMod 4 := 0
    let q126b : ZMod 4 := 0
    let q126p : ZMod 4 := 2
    -- Allowed (≡ 2 mod 4)
    (2 * q16 + qH = 2) ∧            -- Yukawa 16·16·10_H
    (2 * q16 + q126b = 2) ∧         -- Seesaw 16·16·126bar_H
    (2 * q16 + 2 * qH = 2) ∧        -- Weinberg L L H_u H_u
    (qH + q126p = 2) ∧              -- Twin triplet H_C · Hbar_C'
    (qH + (0 : ZMod 4) + q126p = 2) ∧ -- 10_H · 210_H(q=0) · 126'_H
    (qH + (2 : ZMod 4) + q126b = 2) ∧ -- 10_H · 210_H(q=2) · 126bar_H
    -- Forbidden (≢ 2 mod 4)
    (2 * qH ≠ 2) ∧                  -- Bare μ H_u H_d (R = 0)
    (4 * q16 ≠ 2) ∧                 -- d=5 QQQL / uudc (R = 0)
    (3 * q16 ≠ 2) ∧                 -- d=4 RPV udd / QLd (R = 3)
    (2 * qH ≠ 2) ∧                  -- Diag triplet H_C · Hbar_C (R = 0)
    (qH + (2 : ZMod 4) + q126p ≠ 2) ∧ -- 10_H · 210_H(q=2) · 126'_H (R = 0)
    (qH + (0 : ZMod 4) + q126b ≠ 2)   -- 10_H · 210_H(q=0) · 126bar_H (R = 0)
    := by
  decide

/-- Hidden `D_4 = SO(8)` Green–Schwarz anomaly matching at level `k_{D_4} = 1`:
`c_{2,eff}(N_v) = 6 - N_v / 3`, `A_{D_4}(N_v) = 6 - N_v`, and among LHC-allowed `N_v ∈ {0, 1}`,
discrete mod-2 GS matching uniquely selects `N_v = 1` (`A_{D_4} = 5`, `c_{2,eff} = 17/3`). -/
theorem z4r_hidden_d4_nv1_unique_selection :
    let c2_eff : ℚ → ℚ := fun nv => 6 - nv / 3
    let A_D4 : ℤ → ℤ := fun nv => 6 - nv
    c2_eff 0 = 6 ∧ c2_eff 1 = 17 / 3 ∧ c2_eff 2 = 16 / 3 ∧ c2_eff 3 = 5 ∧
    (∀ nv ∈ ({0, 1} : Finset ℤ), A_D4 nv % 2 = 1 ↔ nv = 1) ∧
    A_D4 1 = 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro nv hnv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnv
  rcases hnv with rfl | rfl <;> norm_num

/-! ## 3. Exact HMY (1993) Triplet-Mass Beta-Function & Cutoff Cancellation (`C79` P2) -/

/-- Exact 1-loop HMY (`L = (-1, 3, -2)`) beta-function algebra over `ℚ` and exact algebraic
cancellation of the unification scale `tL = ln Λ` across `(M_Z, M_w, M_g, μ, M_sq, M_T)`. -/
theorem hmy_beta_function_and_cutoff_cancellation :
    let b_SM : Fin 3 → ℚ := ![41 / 10, -19 / 6, -7]
    let db_w : Fin 3 → ℚ := ![0, 4 / 3, 0]
    let db_g : Fin 3 → ℚ := ![0, 0, 2]
    let db_h : Fin 3 → ℚ := ![2 / 5, 2 / 3, 0]
    let b_MSSM : Fin 3 → ℚ := ![33 / 5, 1, -3]
    let db_heavy := b_MSSM - (b_SM + db_w + db_g + db_h)
    let db_HC : Fin 3 → ℚ := ![2 / 5, 0, 1]
    let db_XY : Fin 3 → ℚ := ![-10, -6, -4]
    let db_Sig : Fin 3 → ℚ := ![0, 2, 3]
    let b_SU5 := b_MSSM + db_HC + db_XY + db_Sig
    let hmy : Fin 3 → ℚ := ![-1, 3, -2]
    b_SU5 = ![-3, -3, -3] ∧
    db_heavy = ![21 / 10, 13 / 6, 2] ∧
    dotProduct hmy b_SU5 = 0 ∧
    dotProduct hmy db_XY = 0 ∧
    dotProduct hmy db_Sig = 0 ∧
    dotProduct hmy db_HC = -12 / 5 ∧
    dotProduct hmy b_MSSM = 12 / 5 ∧
    dotProduct hmy b_SM = 2 / 5 ∧
    dotProduct hmy db_h = 8 / 5 ∧
    dotProduct hmy db_w = 4 ∧
    dotProduct hmy db_g = -4 ∧
    dotProduct hmy db_heavy = 2 / 5 ∧
    (∀ tZ tW tG tMu tSq tT tL : ℝ,
      (2 / 5 : ℝ) * (tL - tZ) + 4 * (tL - tW) - 4 * (tL - tG) +
        (8 / 5) * (tL - tMu) + (2 / 5) * (tL - tSq) - (12 / 5) * (tL - tT) =
      -(2 / 5) * tZ - 4 * tW + 4 * tG - (8 / 5) * tMu - (2 / 5) * tSq + (12 / 5) * tT) := by
  refine ⟨by ext i; fin_cases i <;> norm_num,
    by ext i; fin_cases i <;> norm_num,
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three], ?_⟩
  intro tZ tW tG tMu tSq tT tL
  ring

/-! ## 4. Exhaustive `32`-Bipartition `(3,2)` vs `(4,1)` & Kirchhoff Dominance (`C78`) -/

/-- `5 × 5` integer graph Laplacian of `K_{3,2}` (vertices `{0,1,2}` vs `{3,4}`). -/
def laplacianK32Z : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    if i = j then (if i.val < 3 then (2 : ℤ) else 3)
    else if (i.val < 3) != (j.val < 3) then -1 else 0

/-- `5 × 5` integer graph Laplacian of `K_{4,1}` (vertices `{0,1,2,3}` vs `{4}`). -/
def laplacianK41Z : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    if i = j then (if i.val < 4 then (1 : ℤ) else 4)
    else if (i.val < 4) != (j.val < 4) then -1 else 0

/-- Rational `5 × 5` graph Laplacians of `K_{3,2}` and `K_{4,1}`. -/
def laplacianK32 : Matrix (Fin 5) (Fin 5) ℚ := laplacianK32Z.map (Int.castRingHom ℚ)
def laplacianK41 : Matrix (Fin 5) (Fin 5) ℚ := laplacianK41Z.map (Int.castRingHom ℚ)

private lemma bipartition_counts_and_kirchhoff_dets_Z :
    (Finset.univ.filter fun S : Finset (Fin 5) => S.card = 2 ∨ S.card = 3).card = 20 ∧
    (Finset.univ.filter fun S : Finset (Fin 5) => S.card = 1 ∨ S.card = 4).card = 10 ∧
    Matrix.det (laplacianK32Z.submatrix Fin.succ Fin.succ) = 12 ∧
    Matrix.det (laplacianK41Z.submatrix Fin.succ Fin.succ) = 1 := by
  decide

/-- Exhaustive `5`-vertex bipartition dominance of `(3,2)` over `(4,1)`:
`2×` subset count (`20` vs `10`), `3/2×` cut flux (`6` vs `4`), `12×` Kirchhoff spanning-tree
determinant (`12` vs `1`), and exact variational Fiedler eigenvalue `λ_2(K_{3,2}) = 2` vs
`λ_2(K_{4,1}) = 1` (`2×`). -/
theorem k5_bipartition_32_dominates_41_and_kirchhoff :
    (Finset.univ.filter fun S : Finset (Fin 5) => S.card = 2 ∨ S.card = 3).card = 20 ∧
    (Finset.univ.filter fun S : Finset (Fin 5) => S.card = 1 ∨ S.card = 4).card = 10 ∧
    (∀ k : ℕ, (k = 2 ∨ k = 3) → k * (5 - k) = 6) ∧
    (∀ k : ℕ, (k = 1 ∨ k = 4) → k * (5 - k) = 4) ∧
    Matrix.det (laplacianK32.submatrix Fin.succ Fin.succ) = 12 ∧
    Matrix.det (laplacianK41.submatrix Fin.succ Fin.succ) = 1 ∧
    (∀ v : Fin 5 → ℚ, (∑ i : Fin 5, v i) = 0 →
      2 * dotProduct v v ≤ dotProduct v (laplacianK32.mulVec v)) ∧
    (∀ v : Fin 5 → ℚ, (∑ i : Fin 5, v i) = 0 →
      1 * dotProduct v v ≤ dotProduct v (laplacianK41.mulVec v)) ∧
    (let f32 : Fin 5 → ℚ := ![1, -1, 0, 0, 0]
     let f41 : Fin 5 → ℚ := ![0, 1, -1, 0, 0]
     (∑ i : Fin 5, f32 i) = 0 ∧ laplacianK32.mulVec f32 = (2 : ℚ) • f32 ∧
     (∑ i : Fin 5, f41 i) = 0 ∧ laplacianK41.mulVec f41 = (1 : ℚ) • f41) := by
  have hdet32 : Matrix.det (laplacianK32.submatrix Fin.succ Fin.succ) = 12 := by
    have hdet_eq : Matrix.det (laplacianK32.submatrix Fin.succ Fin.succ) =
        ((Matrix.det (laplacianK32Z.submatrix Fin.succ Fin.succ) : ℤ) : ℚ) := by
      simp [Matrix.det_apply', laplacianK32]
    rw [hdet_eq, bipartition_counts_and_kirchhoff_dets_Z.2.2.1]
    norm_num
  have hdet41 : Matrix.det (laplacianK41.submatrix Fin.succ Fin.succ) = 1 := by
    have hdet_eq : Matrix.det (laplacianK41.submatrix Fin.succ Fin.succ) =
        ((Matrix.det (laplacianK41Z.submatrix Fin.succ Fin.succ) : ℤ) : ℚ) := by
      simp [Matrix.det_apply', laplacianK41]
    rw [hdet_eq, bipartition_counts_and_kirchhoff_dets_Z.2.2.2]
    norm_num
  refine ⟨bipartition_counts_and_kirchhoff_dets_Z.1,
    bipartition_counts_and_kirchhoff_dets_Z.2.1,
    fun k hk => by rcases hk with rfl | rfl <;> norm_num,
    fun k hk => by rcases hk with rfl | rfl <;> norm_num,
    hdet32, hdet41, ?_, ?_, ?_⟩
  · intro v hv
    have hvsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
      simpa [Fin.sum_univ_five] using hv
    have hdiff :
        dotProduct v (laplacianK32.mulVec v) - 2 * dotProduct v v =
          v 3 ^ 2 + v 4 ^ 2 + 2 * (v 0 + v 1 + v 2) ^ 2 := by
      have hv4 : v 4 = -(v 0 + v 1 + v 2 + v 3) := by linarith
      simp only [dotProduct, Matrix.mulVec, laplacianK32, laplacianK32Z, Matrix.map_apply,
        Matrix.of_apply, Fin.sum_univ_five]
      norm_num [hv4]
      ring
    have hsos : 0 ≤ v 3 ^ 2 + v 4 ^ 2 + 2 * (v 0 + v 1 + v 2) ^ 2 := by positivity
    linarith
  · intro v hv
    have hvsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
      simpa [Fin.sum_univ_five] using hv
    have hdiff :
        dotProduct v (laplacianK41.mulVec v) - 1 * dotProduct v v =
          5 * v 4 ^ 2 := by
      have hv4 : v 4 = -(v 0 + v 1 + v 2 + v 3) := by linarith
      simp only [dotProduct, Matrix.mulVec, laplacianK41, laplacianK41Z, Matrix.map_apply,
        Matrix.of_apply, Fin.sum_univ_five]
      norm_num [hv4]
      ring
    have hsos : 0 ≤ 5 * v 4 ^ 2 := by positivity
    linarith
  · refine ⟨by norm_num [Fin.sum_univ_five], ?_, by norm_num [Fin.sum_univ_five], ?_⟩
    · ext i; fin_cases i <;> simp [laplacianK32, laplacianK32Z, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · ext i; fin_cases i <;> simp [laplacianK41, laplacianK41Z, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

end

end TauCore.Pillar10

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 7: 14D Lorentzian Lattice Unification (`C75-B`), Binary Tetrahedral `2T` (`C77-A/B`), and `D_4` Local Geometry

This module formalizes three core algebraic and lattice-geometric structures of Tau Core:

1. **Explicit `14 × 14` Unimodular Lattice Isomorphism `E_8 ⊕ D_4 ⊕ U ≅ D_{12} ⊕ U` (`C75-B`)**:
   - Exact explicit matrix `M14 : Matrix (Fin 14) (Fin 14) ℤ` with `M14 * M14_inv = 1`
     and `M14.det = 1` (via integer LU certificate, avoiding float rounding or `native_decide`).
   - Exact Gram congruence `M14 * G_lor14 * M14ᵀ = G_wb14`.
   - Exact even-lattice Gram determinants `det(G_E8) = 1`, `det(G_D4) = 4`, `det(G_12B) = 4`
     and symmetric even-diagonal invariants (`G i i = 2`).
2. **Binary Tetrahedral Group `2T = SL(2, 3)` (`24` Hurwitz Unit Quaternions, `C77-A/B`)**:
   - Explicit `24`-element closure in `×2` integer coordinates (`q0^2 + q1^2 + q2^2 + q3^2 = 4`),
     exact pre-division evenness (`% 2 = 0`), identity, conjugate inverses, general Hamilton
     associativity, order-2 center `{±1}`, and exact order histogram `(1, 1, 8, 6, 8)`.
3. **`D_4` Local Plaquette & `120°` Y-Junction Geometry (`su2-4d-d4-lattice-ym`)**:
   - From `TauCore.Pillar1.d4Roots` (`24` roots): exactly `96` equilateral triangles incident
     to the origin and `32` exact `120°` Y-junction triples (`r_1 + r_2 + r_3 = 0`).
-/

namespace TauCore.Pillar7

public section

/-! ## 1. Explicit `14 × 14` Lorentzian `SL(14, ℤ)` Isomorphism (`C75-B`) -/

def G_E8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
    ![2, -1, 0, 0, 0, 0, 0, 0],
    ![-1, 2, -1, 0, 0, 0, 0, 0],
    ![0, -1, 2, -1, 0, 0, 0, 0],
    ![0, 0, -1, 2, -1, 0, 0, 0],
    ![0, 0, 0, -1, 2, -1, -1, 0],
    ![0, 0, 0, 0, -1, 2, 0, 0],
    ![0, 0, 0, 0, -1, 0, 2, -1],
    ![0, 0, 0, 0, 0, 0, -1, 2]
  ]

def G_D4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![
    ![2, -1, 0, 0],
    ![-1, 2, -1, -1],
    ![0, -1, 2, 0],
    ![0, -1, 0, 2]
  ]

def G_12B : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of ![
    ![2, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1],
    ![-1, 2, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 2, -1, 1, 1, 0, 0, 0, 0, 0],
    ![1, -1, 0, -1, 2, -1, -1, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, -1, 2, 1, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, -1, 1, 2, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 2, -1, -1, 1, 1],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 2, 1, -1, -1],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 1, 2, -1, -1],
    ![1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 2, 1],
    ![1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 2]
  ]

def G_lor14 : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  ]

def G_wb14 : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![2, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 0, 0],
    ![-1, 2, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 2, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, 0, -1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, -1, 2, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, 1, -1, 1, 2, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 2, -1, -1, 1, 1, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 2, 1, -1, -1, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, -1, 1, 2, -1, -1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 2, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  ]

def M14 : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 1, 1, 2, -2],
    ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 4, 5, 6, 3, 4, 2, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, -1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, -1],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, -2],
    ![-2, -2, -2, -2, -2, -1, -1, -1, -2, -2, -1, -1, -2, 2]
  ]

def M14_inv : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![-2, 1, -3, 1, 4, 1, 1, 0, 0, 0, 0, 0, -2, 2],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1],
    ![-2, 1, -3, 1, 4, 1, 1, -1, 0, 0, 1, 1, -2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
    ![-2, 0, -1, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0],
    ![2, -1, 3, -1, -4, -1, -1, 0, 0, 0, 0, -1, 2, -2],
    ![-2, 1, -3, 1, 4, 1, 1, 0, 0, 0, 1, 0, -2, 2]
  ]

private def L_g8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
    ![420, 0, 0, 0, 0, 0, 0, 0],
    ![-210, 420, 0, 0, 0, 0, 0, 0],
    ![0, -280, 420, 0, 0, 0, 0, 0],
    ![0, 0, -315, 420, 0, 0, 0, 0],
    ![0, 0, 0, -336, 420, 0, 0, 0],
    ![0, 0, 0, 0, -350, 420, 0, 0],
    ![0, 0, 0, 0, -350, -300, 420, 0],
    ![0, 0, 0, 0, 0, 0, -735, 420]
  ]

private def U_g8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
    ![840, -420, 0, 0, 0, 0, 0, 0],
    ![0, 630, -420, 0, 0, 0, 0, 0],
    ![0, 0, 560, -420, 0, 0, 0, 0],
    ![0, 0, 0, 525, -420, 0, 0, 0],
    ![0, 0, 0, 0, 504, -420, -420, 0],
    ![0, 0, 0, 0, 0, 490, -350, 0],
    ![0, 0, 0, 0, 0, 0, 240, -420],
    ![0, 0, 0, 0, 0, 0, 0, 105]
  ]

private def L_g4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![
    ![6, 0, 0, 0],
    ![-3, 6, 0, 0],
    ![0, -4, 6, 0],
    ![0, -4, -3, 6]
  ]

private def U_g4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![
    ![12, -6, 0, 0],
    ![0, 9, -6, -6],
    ![0, 0, 8, -4],
    ![0, 0, 0, 6]
  ]

private def L_g12B : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of ![
    ![60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-30, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-30, 20, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-30, 20, 15, 60, 0, 0, 0, 0, 0, 0, 0, 0],
    ![30, -20, 30, -24, 60, 0, 0, 0, 0, 0, 0, 0],
    ![-30, 20, 15, 12, -30, 60, 0, 0, 0, 0, 0, 0],
    ![-30, 20, 15, 12, -30, 0, 60, 0, 0, 0, 0, 0],
    ![30, 20, 15, 12, -30, 0, 0, 60, 0, 0, 0, 0],
    ![-30, -20, -15, -12, 30, 0, 0, 0, 60, 0, 0, 0],
    ![-30, -20, -15, -12, 30, 0, 0, 0, 0, 60, 0, 0],
    ![30, 20, 15, 12, -30, 0, 0, 0, 0, 0, 60, 0],
    ![30, 20, 15, 12, -30, 0, 0, 0, 0, 0, 0, 60]
  ]

private def U_g12B : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of ![
    ![120, -60, -60, -60, 60, -60, -60, 60, -60, -60, 60, 60],
    ![0, 90, 30, 30, -30, 30, 30, 30, -30, -30, 30, 30],
    ![0, 0, 80, 20, 40, 20, 20, 20, -20, -20, 20, 20],
    ![0, 0, 0, 75, -30, 15, 15, 15, -15, -15, 15, 15],
    ![0, 0, 0, 0, 48, -24, -24, -24, 24, 24, -24, -24],
    ![0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]
  ]

private def L_M14 : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 4, 14, -4, 24, 12, 4, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 4, 0, 8, 4, 1, 4, 0, 0, 0, 0, 0, 0],
    ![-2, 4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
    ![-2, 4, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    ![2, -4, -2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0],
    ![2, -4, -2, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0],
    ![-2, 4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0],
    ![-4, 0, -4, 0, -8, -4, -1, 4, -2, 0, 0, 0, 0, 4]
  ]

private def U_M14 : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of ![
    ![16, 16, 8, 8, 0, 0, 0, 0, 16, 16, 8, 8, 16, -16],
    ![0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 32, 16, -8, -8, -4, -4, -8, 8],
    ![0, 0, 0, 0, 0, 0, 0, -4, 2, 2, 1, 1, 2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 4, 4, 8, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 4, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -8],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
  ]

private def perm14 : Equiv.Perm (Fin 14) :=
  Equiv.swap 0 4 * Equiv.swap 1 4 * Equiv.swap 3 4 * Equiv.swap 7 12 * Equiv.swap 8 10 * Equiv.swap 9 12 * Equiv.swap 11 12

private def zeroAbove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i < j then 0 else M i j

private def zeroBelow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j < i then 0 else M i j

private lemma zeroAbove_isLower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (zeroAbove M).IsLowerTriangular := by
  intro i j hij
  have h : i < j := hij
  simp [zeroAbove, h]

private lemma zeroBelow_isUpper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (zeroBelow M).IsUpperTriangular := by
  intro i j hij
  have h : j < i := hij
  simp [zeroBelow, h]

theorem lorentzian_M14_invertible :
    M14 * M14_inv = 1 ∧ M14_inv * M14 = 1 := by
  decide

theorem lorentzian_E8_D4_U_isom_D12_U :
    M14 * G_lor14 * M14.transpose = G_wb14 := by
  decide

theorem gram_even_symmetric_invariants :
    (G_E8.transpose = G_E8 ∧ ∀ i : Fin 8, G_E8 i i = 2) ∧
    (G_D4.transpose = G_D4 ∧ ∀ i : Fin 4, G_D4 i i = 2) ∧
    (G_12B.transpose = G_12B ∧ ∀ i : Fin 12, G_12B i i = 2) := by
  decide

theorem gram_E8_det_one : G_E8.det = 1 := by
  have hLU : zeroAbove L_g8 * zeroBelow U_g8 = (176400 : ℤ) • G_E8 := by decide
  have hL_det : (zeroAbove L_g8).det = 420 ^ 8 := by
    rw [Matrix.det_of_isLowerTriangular _ (zeroAbove_isLower L_g8)]
    decide
  have hU_det : (zeroBelow U_g8).det = 420 ^ 8 := by
    rw [Matrix.det_of_isUpperTriangular (zeroBelow_isUpper U_g8)]
    decide
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, Matrix.det_smul, hL_det, hU_det, Fintype.card_fin] at hdet
  have hsc : (420 : ℤ) ^ 8 * 420 ^ 8 = (176400 : ℤ) ^ 8 * 1 := by decide
  rw [hsc] at hdet
  exact (mul_left_cancel₀ (by decide : (176400 : ℤ) ^ 8 ≠ 0) hdet).symm

theorem gram_D4_det_four : G_D4.det = 4 := by
  have hLU : zeroAbove L_g4 * zeroBelow U_g4 = (36 : ℤ) • G_D4 := by decide
  have hL_det : (zeroAbove L_g4).det = 6 ^ 4 := by
    rw [Matrix.det_of_isLowerTriangular _ (zeroAbove_isLower L_g4)]
    decide
  have hU_det : (zeroBelow U_g4).det = 4 * 6 ^ 4 := by
    rw [Matrix.det_of_isUpperTriangular (zeroBelow_isUpper U_g4)]
    decide
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, Matrix.det_smul, hL_det, hU_det, Fintype.card_fin] at hdet
  have hsc : (6 : ℤ) ^ 4 * (4 * 6 ^ 4) = (36 : ℤ) ^ 4 * 4 := by decide
  rw [hsc] at hdet
  exact (mul_left_cancel₀ (by decide : (36 : ℤ) ^ 4 ≠ 0) hdet).symm

theorem gram_D12B_det_four : G_12B.det = 4 := by
  have hLU : zeroAbove L_g12B * zeroBelow U_g12B = (3600 : ℤ) • G_12B := by decide
  have hL_det : (zeroAbove L_g12B).det = 60 ^ 12 := by
    rw [Matrix.det_of_isLowerTriangular _ (zeroAbove_isLower L_g12B)]
    decide
  have hU_det : (zeroBelow U_g12B).det = 4 * 60 ^ 12 := by
    rw [Matrix.det_of_isUpperTriangular (zeroBelow_isUpper U_g12B)]
    decide
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, Matrix.det_smul, hL_det, hU_det, Fintype.card_fin] at hdet
  have hsc : (60 : ℤ) ^ 12 * (4 * 60 ^ 12) = (3600 : ℤ) ^ 12 * 4 := by decide
  rw [hsc] at hdet
  exact (mul_left_cancel₀ (by decide : (3600 : ℤ) ^ 12 ≠ 0) hdet).symm

theorem lorentzian_M14_det_one : M14.det = 1 := by
  have hLU : zeroAbove L_M14 * zeroBelow U_M14 = (32 : ℤ) • (M14.submatrix perm14 id) := by decide
  have hL_det : (zeroAbove L_M14).det = 4 ^ 14 := by
    rw [Matrix.det_of_isLowerTriangular _ (zeroAbove_isLower L_M14)]
    decide
  have hU_det : (zeroBelow U_M14).det = -(8 ^ 14) := by
    rw [Matrix.det_of_isUpperTriangular (zeroBelow_isUpper U_M14)]
    decide
  have hsign : (Equiv.Perm.sign perm14 : ℤ) = -1 := by
    unfold perm14
    simp only [map_mul, Units.val_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 14) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 14) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 14) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (7 : Fin 14) ≠ 12),
      Equiv.Perm.sign_swap (by decide : (8 : Fin 14) ≠ 10),
      Equiv.Perm.sign_swap (by decide : (9 : Fin 14) ≠ 12),
      Equiv.Perm.sign_swap (by decide : (11 : Fin 14) ≠ 12)]
    norm_num
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_permute, hL_det, hU_det, hsign, Fintype.card_fin] at hdet
  have hsc : (4 : ℤ) ^ 14 * -(8 ^ 14) = (32 : ℤ) ^ 14 * (-1 * 1) := by
    have h48 : (4 : ℤ) * 8 = 32 := by norm_num
    calc (4 : ℤ) ^ 14 * -(8 ^ 14) = -((4 : ℤ) * 8) ^ 14 := by ring
      _ = -(32 : ℤ) ^ 14 := by rw [h48]
      _ = (32 : ℤ) ^ 14 * (-1 * 1) := by ring
  rw [hsc] at hdet
  have hne : (32 : ℤ) ^ 14 ≠ 0 := by norm_num
  have hneg : (-1 : ℤ) * 1 = (-1 : ℤ) * M14.det :=
    mul_left_cancel₀ hne hdet
  exact (mul_left_cancel₀ (by decide : (-1 : ℤ) ≠ 0) hneg).symm

/-! ## 2. Binary Tetrahedral Group `2T = SL(2, 3)` (`C77-A/B`) -/

/-- Explicit `24` Hurwitz unit quaternions in `×2` integer coordinates (`|q|^2 = 4`). -/
def hurwitz24 : List (Fin 4 → ℤ) :=
  [ ![ 2,  0,  0,  0], ![-2,  0,  0,  0],
    ![ 0,  2,  0,  0], ![ 0, -2,  0,  0],
    ![ 0,  0,  2,  0], ![ 0,  0, -2,  0],
    ![ 0,  0,  0,  2], ![ 0,  0,  0, -2],
    ![ 1,  1,  1,  1], ![ 1,  1,  1, -1],
    ![ 1,  1, -1,  1], ![ 1,  1, -1, -1],
    ![ 1, -1,  1,  1], ![ 1, -1,  1, -1],
    ![ 1, -1, -1,  1], ![ 1, -1, -1, -1],
    ![-1,  1,  1,  1], ![-1,  1,  1, -1],
    ![-1,  1, -1,  1], ![-1,  1, -1, -1],
    ![-1, -1,  1,  1], ![-1, -1,  1, -1],
    ![-1, -1, -1,  1], ![-1, -1, -1, -1] ]

/-- Unscaled Hamilton product of `×2` integer quaternions (needs `/ 2`). -/
def qmulRaw (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![ a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
     a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
     a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
     a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0 ]

/-- Normalized `2T` group product on `×2` integer Hurwitz coordinates. -/
def qmul2 (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun μ => qmulRaw a b μ / 2

def qnorm2 (a : Fin 4 → ℤ) : ℤ :=
  a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

def qconj (a : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0, -a 1, -a 2, -a 3]

def qid : Fin 4 → ℤ := ![2, 0, 0, 0]
def qnegid : Fin 4 → ℤ := ![-2, 0, 0, 0]

def qpow (a : Fin 4 → ℤ) : ℕ → (Fin 4 → ℤ)
  | 0 => qid
  | n + 1 => qmul2 a (qpow a n)

def qorder (a : Fin 4 → ℤ) : ℕ :=
  if qpow a 1 = qid then 1
  else if qpow a 2 = qid then 2
  else if qpow a 3 = qid then 3
  else if qpow a 4 = qid then 4
  else if qpow a 6 = qid then 6
  else 0

theorem binary_tetrahedral_card :
    hurwitz24.length = 24 ∧ hurwitz24.Nodup := by
  decide

theorem binary_tetrahedral_closure_and_unit_norm :
    (∀ a ∈ hurwitz24, qnorm2 a = 4) ∧
    (qid ∈ hurwitz24 ∧ qnegid ∈ hurwitz24) ∧
    (∀ a ∈ hurwitz24, ∀ b ∈ hurwitz24,
      (∀ μ : Fin 4, qmulRaw a b μ % 2 = 0) ∧ qmul2 a b ∈ hurwitz24) ∧
    (∀ a ∈ hurwitz24,
      qmul2 qid a = a ∧ qmul2 a qid = a ∧
      qconj a ∈ hurwitz24 ∧ qmul2 a (qconj a) = qid ∧ qmul2 (qconj a) a = qid) := by
  decide

private lemma qmulRaw_assoc (a b c : Fin 4 → ℤ) :
    qmulRaw (qmulRaw a b) c = qmulRaw a (qmulRaw b c) := by
  ext μ
  fin_cases μ <;> simp [qmulRaw] <;> ring

private lemma qmulRaw_ediv_two_left (a b : Fin 4 → ℤ)
    (ha : ∀ μ : Fin 4, a μ % 2 = 0) :
    qmulRaw (fun μ => a μ / 2) b = fun μ => qmulRaw a b μ / 2 := by
  ext μ
  have h0 : 2 ∣ a 0 := Int.dvd_of_emod_eq_zero (ha 0)
  have h1 : 2 ∣ a 1 := Int.dvd_of_emod_eq_zero (ha 1)
  have h2 : 2 ∣ a 2 := Int.dvd_of_emod_eq_zero (ha 2)
  have h3 : 2 ∣ a 3 := Int.dvd_of_emod_eq_zero (ha 3)
  rcases h0 with ⟨x0, hx0⟩; rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩; rcases h3 with ⟨x3, hx3⟩
  fin_cases μ <;>
    simp [qmulRaw, hx0, hx1, hx2, hx3] <;>
    ring_nf <;> omega

private lemma qmulRaw_ediv_two_right (a b : Fin 4 → ℤ)
    (hb : ∀ μ : Fin 4, b μ % 2 = 0) :
    qmulRaw a (fun μ => b μ / 2) = fun μ => qmulRaw a b μ / 2 := by
  ext μ
  have h0 : 2 ∣ b 0 := Int.dvd_of_emod_eq_zero (hb 0)
  have h1 : 2 ∣ b 1 := Int.dvd_of_emod_eq_zero (hb 1)
  have h2 : 2 ∣ b 2 := Int.dvd_of_emod_eq_zero (hb 2)
  have h3 : 2 ∣ b 3 := Int.dvd_of_emod_eq_zero (hb 3)
  rcases h0 with ⟨y0, hy0⟩; rcases h1 with ⟨y1, hy1⟩
  rcases h2 with ⟨y2, hy2⟩; rcases h3 with ⟨y3, hy3⟩
  fin_cases μ <;>
    simp [qmulRaw, hy0, hy1, hy2, hy3] <;>
    ring_nf <;> omega

theorem binary_tetrahedral_associative :
    ∀ a ∈ hurwitz24, ∀ b ∈ hurwitz24, ∀ c ∈ hurwitz24,
      qmul2 (qmul2 a b) c = qmul2 a (qmul2 b c) := by
  intro a ha b hb c hc
  have hcl := binary_tetrahedral_closure_and_unit_norm.2.2.1
  have hab : ∀ μ : Fin 4, qmulRaw a b μ % 2 = 0 := (hcl a ha b hb).1
  have hbc : ∀ μ : Fin 4, qmulRaw b c μ % 2 = 0 := (hcl b hb c hc).1
  ext μ
  unfold qmul2
  rw [qmulRaw_ediv_two_left _ c hab, qmulRaw_ediv_two_right a _ hbc, qmulRaw_assoc]

theorem binary_tetrahedral_center_card_two :
    (hurwitz24.filter (fun z => hurwitz24.all (fun x => decide (qmul2 z x = qmul2 x z)))).length = 2 ∧
    ∀ z ∈ hurwitz24,
      (∀ x ∈ hurwitz24, qmul2 z x = qmul2 x z) ↔ (z = qid ∨ z = qnegid) := by
  decide

theorem binary_tetrahedral_order_histogram :
    (∀ a ∈ hurwitz24,
      qorder a ∈ ([1, 2, 3, 4, 6] : List ℕ) ∧
      (∀ k : ℕ, 0 < k → k < qorder a → qpow a k ≠ qid) ∧
      qpow a (qorder a) = qid) ∧
    (hurwitz24.countP (fun a => qorder a == 1),
     hurwitz24.countP (fun a => qorder a == 2),
     hurwitz24.countP (fun a => qorder a == 3),
     hurwitz24.countP (fun a => qorder a == 4),
     hurwitz24.countP (fun a => qorder a == 6)) = (1, 1, 8, 6, 8) := by
  have hfin :
      (∀ a ∈ hurwitz24,
        qorder a ∈ ([1, 2, 3, 4, 6] : List ℕ) ∧
        (∀ k ∈ ([1, 2, 3, 4, 5] : List ℕ), k < qorder a → qpow a k ≠ qid) ∧
        qpow a (qorder a) = qid) ∧
      (hurwitz24.countP (fun a => qorder a == 1),
       hurwitz24.countP (fun a => qorder a == 2),
       hurwitz24.countP (fun a => qorder a == 3),
       hurwitz24.countP (fun a => qorder a == 4),
       hurwitz24.countP (fun a => qorder a == 6)) = (1, 1, 8, 6, 8) := by
    decide
  refine ⟨fun a ha => ?_, hfin.2⟩
  obtain ⟨hmem, hmin, hpow⟩ := hfin.1 a ha
  refine ⟨hmem, fun k hk0 hklt => ?_, hpow⟩
  have hord6 : qorder a ≤ 6 := by
    rcases List.mem_cons.mp hmem with h1 | hrest
    · omega
    · rcases List.mem_cons.mp hrest with h2 | hrest
      · omega
      · rcases List.mem_cons.mp hrest with h3 | hrest
        · omega
        · rcases List.mem_cons.mp hrest with h4 | h6
          · omega
          · rw [List.mem_singleton.mp h6]
  have hkmem : k ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
  exact hmin k hkmem hklt

/-! ## 3. `D_4` Local `96` Triangles & `32` `120°` Y-Junctions (`su2-4d-d4-lattice-ym`) -/

def d4Roots24 : List (Fin 4 → ℤ) :=
  [ ![ 1,  1,  0,  0], ![ 1, -1,  0,  0], ![-1,  1,  0,  0], ![-1, -1,  0,  0],
    ![ 1,  0,  1,  0], ![ 1,  0, -1,  0], ![-1,  0,  1,  0], ![-1,  0, -1,  0],
    ![ 1,  0,  0,  1], ![ 1,  0,  0, -1], ![-1,  0,  0,  1], ![-1,  0,  0, -1],
    ![ 0,  1,  1,  0], ![ 0,  1, -1,  0], ![ 0, -1,  1,  0], ![ 0, -1, -1,  0],
    ![ 0,  1,  0,  1], ![ 0,  1,  0, -1], ![ 0, -1,  0,  1], ![ 0, -1,  0, -1],
    ![ 0,  0,  1,  1], ![ 0,  0,  1, -1], ![ 0,  0, -1,  1], ![ 0,  0, -1, -1] ]

def d4Dot (r1 r2 : Fin 4 → ℤ) : ℤ :=
  r1 0 * r2 0 + r1 1 * r2 1 + r1 2 * r2 2 + r1 3 * r2 3

def d4PairCount (cond : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Bool) : ℕ :=
  let rec go : List (Fin 4 → ℤ) → ℕ
    | [] => 0
    | r :: rs => rs.countP (fun r2 => cond r r2) + go rs
  go d4Roots24

def d4YCount : ℕ :=
  let rec goPairs : (Fin 4 → ℤ) → List (Fin 4 → ℤ) → ℕ
    | _, [] => 0
    | r1, r2 :: rs =>
        (if (d4Dot r1 r2 == -1) && rs.any (fun r3 => decide (r1 + r2 + r3 = 0)) then 1 else 0) +
        goPairs r1 rs
  let rec go : List (Fin 4 → ℤ) → ℕ
    | [] => 0
    | r1 :: rs => goPairs r1 rs + go rs
  go d4Roots24

theorem d4_roots24_valid :
    d4Roots24.length = 24 ∧ d4Roots24.Nodup ∧
    ∀ r ∈ d4Roots24, (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) = 2 := by
  decide

theorem d4_incident_triangles_96 :
    d4PairCount (fun r1 r2 => decide (d4Dot r1 r2 = 1)) = 96 := by
  decide

theorem d4_y_junction_120deg_32 :
    d4YCount = 32 := by
  decide

end

end TauCore.Pillar7

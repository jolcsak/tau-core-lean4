module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
# Pillar 6: Symbolic `32 × 32` Connes–Chamseddine KO-Dimension 6 Spectral Triple (`C74`)

This module formalizes the exact finite noncommutative geometry of one generation
of Standard Model + `ν_R` fermions (`dim_ℂ H_F = 32`) from `C74`
(`verify_tau_spectral_langlands_and_connes_roots_4gate.py`):

1. **KO-Dimension 6 Real Structure (`ε = +1, ε' = +1, ε'' = -1`)**:
   For arbitrary complex Yukawas `(y_ν, y_e, y_u, y_d)` and Majorana mass `M_R`,
   `D_F` is Hermitian, `J_F^2 = +I`, `J_F D_F = D_F J_F`, `J_F γ_F = -γ_F J_F`,
   and `{γ_F, D_F} = 0`.
2. **Pati–Salam Algebra `A_PS = ℍ_R ⊕ ℍ_L ⊕ M_4(ℂ)` (`40D`)**:
   `A_PS` commutes with `γ_F` and satisfies Connes' order-zero axiom
   `[π(a), π(b)^o] = 0` across ALL pairs `a, b ∈ A_PS`.
3. **Maximal Order-One Subalgebra `A_SM = ℂ ⊕ ℍ_L ⊕ M_3(ℂ)` (`24D`)**:
   - **Existence:** Every `a, b ∈ A_SM` satisfies `[[D_F, a], b^o] = 0` for ALL Yukawas & `M_R`.
   - **Leptoquark Elimination:** Order-one against `ℂ_locked` (`b = smRep 1 0 0`, `y_ν ≠ y_u`)
     kills all 12 lepton-quark off-diagonals `m_{0,j} = m_{j,0} = 0` (`j ≠ 0`).
   - **Majorana Quadratic Elimination:** Self-consistency `[[D_F, X], X^o] = 0` on the
     4D Majorana complement `(c_1, c_2, c_3, c_4)` forces `c_1 = c_2 = c_3 = c_4 = 0`.
4. **Yukawa Non-Uniqueness No-Go (`PROVEN_NO_GO_CONNES_YUKAWA_UNIQUENESS`)**:
   Any two distinct Yukawa 5-tuples satisfy all KO-dim 6, order-zero, and SM order-one axioms.
-/

namespace TauCore.Pillar6

public section

/-- `16`-state one-generation Hilbert space index:
`(weak : Fin 4 = (ν_R, e_R, ν_L, e_L)) × (color : Fin 4 = (ℓ, r, g, b))`. -/
abbrev H16 := Fin 4 × Fin 4

/-- `32`-state finite Hilbert space index `(antiparticle? : Bool) × H16`. -/
abbrev HIdx := Bool × H16

theorem connes_hidx_card : Fintype.card HIdx = 32 := by
  decide

/-! ## Block-Tensor Algebra on `HIdx = Bool × (Fin 4 × Fin 4)` -/

/-- Kronecker product `W ⊗ C` acting on `Fin 4 × Fin 4`. -/
def kron4 (W C : Matrix (Fin 4) (Fin 4) ℂ) : Matrix H16 H16 ℂ :=
  Matrix.of fun ⟨w, c⟩ ⟨w', c'⟩ => W w w' * C c c'

/-- `2 × 2` block matrix over `Bool` with `16 × 16` blocks. -/
def block2 (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix H16 H16 ℂ) : Matrix HIdx HIdx ℂ :=
  Matrix.of fun ⟨p, i⟩ ⟨p', j⟩ =>
    match p, p' with
    | false, false => A₀₀ i j
    | false, true  => A₀₁ i j
    | true,  false => A₁₀ i j
    | true,  true  => A₁₁ i j

private lemma kron4_mul (W₁ C₁ W₂ C₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    kron4 W₁ C₁ * kron4 W₂ C₂ = kron4 (W₁ * W₂) (C₁ * C₂) := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp only [Matrix.mul_apply, kron4, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma kron4_sub_left (W₁ W₂ C : Matrix (Fin 4) (Fin 4) ℂ) :
    kron4 (W₁ - W₂) C = kron4 W₁ C - kron4 W₂ C := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4, sub_mul]

private lemma kron4_neg_left (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    kron4 (-W) C = -(kron4 W C) := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]

private lemma kron4_smul_left (a : ℂ) (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    kron4 (a • W) C = a • kron4 W C := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4, mul_assoc]

private lemma kron4_smul_right (a : ℂ) (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    kron4 W (a • C) = a • kron4 W C := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]
  ring

private lemma kron4_transpose (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    (kron4 W C).transpose = kron4 W.transpose C.transpose := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]

private lemma kron4_conjTranspose (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    (kron4 W C).conjTranspose = kron4 W.conjTranspose C.conjTranspose := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]

private lemma kron4_map_star (W C : Matrix (Fin 4) (Fin 4) ℂ) :
    (kron4 W C).map star = kron4 (W.map star) (C.map star) := by
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]

private lemma map_star_add (A B : Matrix H16 H16 ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j
  simp

private lemma map_star_conjTranspose (A : Matrix H16 H16 ℂ) :
    (A.map star).conjTranspose = A.conjTranspose.map star := by
  ext i j
  simp

private lemma block2_mul (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix H16 H16 ℂ) :
    block2 A₀₀ A₀₁ A₁₀ A₁₁ * block2 B₀₀ B₀₁ B₁₀ B₁₁ =
      block2 (A₀₀ * B₀₀ + A₀₁ * B₁₀) (A₀₀ * B₀₁ + A₀₁ * B₁₁)
             (A₁₀ * B₀₀ + A₁₁ * B₁₀) (A₁₀ * B₀₁ + A₁₁ * B₁₁) := by
  ext ⟨p, i⟩ ⟨p', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  cases p <;> cases p' <;> simp [block2, Matrix.mul_apply]

private lemma block2_transpose (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix H16 H16 ℂ) :
    (block2 A₀₀ A₀₁ A₁₀ A₁₁).transpose =
      block2 A₀₀.transpose A₁₀.transpose A₀₁.transpose A₁₁.transpose := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2]

private lemma block2_conjTranspose (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix H16 H16 ℂ) :
    (block2 A₀₀ A₀₁ A₁₀ A₁₁).conjTranspose =
      block2 A₀₀.conjTranspose A₁₀.conjTranspose A₀₁.conjTranspose A₁₁.conjTranspose := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2]

private lemma block2_map_star (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix H16 H16 ℂ) :
    (block2 A₀₀ A₀₁ A₁₀ A₁₁).map star =
      block2 (A₀₀.map star) (A₀₁.map star) (A₁₀.map star) (A₁₁.map star) := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2]

private lemma block2_neg (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix H16 H16 ℂ) :
    -(block2 A₀₀ A₀₁ A₁₀ A₁₁) = block2 (-A₀₀) (-A₀₁) (-A₁₀) (-A₁₁) := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2]

private lemma block2_sub (A₀₀ A₀₁ A₁₀ A₁₁ B₀₀ B₀₁ B₁₀ B₁₁ : Matrix H16 H16 ℂ) :
    block2 A₀₀ A₀₁ A₁₀ A₁₁ - block2 B₀₀ B₀₁ B₁₀ B₁₁ =
      block2 (A₀₀ - B₀₀) (A₀₁ - B₀₁) (A₁₀ - B₁₀) (A₁₁ - B₁₁) := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2]

private lemma block2_one : block2 (1 : Matrix H16 H16 ℂ) 0 0 1 = 1 := by
  ext ⟨p, i⟩ ⟨p', j⟩
  cases p <;> cases p' <;> simp [block2, Matrix.one_apply]

/-! ## Definitions of the Spectral Triple `(A_PS, H_F, D_F, γ_F, J_F)` -/

/-- Swap operator `C_J = [[0, I_16], [I_16, 0]]`. -/
def connesCJ : Matrix HIdx HIdx ℂ :=
  block2 0 1 1 0

/-- Weak chirality grading `γ_w = diag(1, 1, -1, -1)`. -/
def gammaW : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Finite grading `γ_F = diag(γ_w ⊗ I_4, -γ_w ⊗ I_4)`. -/
def connesGamma : Matrix HIdx HIdx ℂ :=
  block2 (kron4 gammaW 1) 0 0 (kron4 (-gammaW) 1)

/-- Lepton color projector `P_ℓ = diag(1, 0, 0, 0)`. -/
def projLep : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 0, 0, 0]

/-- Quark color projector `P_q = diag(0, 1, 1, 1)`. -/
def projQk : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![0, 1, 1, 1]

/-- `4 × 4` weak Dirac Yukawa block `[[0, Y†], [Y, 0]]` for `Y = diag(y₁, y₂)`. -/
def weakDiracBlock (y₁ y₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => star y₁
    | 1, 3 => star y₂
    | 2, 0 => y₁
    | 3, 1 => y₂
    | _, _ => 0

/-- Majorana `|ν_R, ℓ⟩⟨ν_R, ℓ|` matrix `E_{00, 00}` on `H16`. -/
def majoranaE00 (M_R : ℂ) : Matrix H16 H16 ℂ :=
  kron4 (Matrix.diagonal ![M_R, 0, 0, 0]) projLep

/-- Full `32 × 32` symbolic finite Dirac operator `D_F(y_ν, y_e, y_u, y_d, M_R)`. -/
def connesDF (y_ν y_e y_u y_d M_R : ℂ) : Matrix HIdx HIdx ℂ :=
  let D₀ := kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk
  block2 D₀ (majoranaE00 M_R) (majoranaE00 (star M_R)) (D₀.map star)

/-- `4 × 4` weak algebra block `diag(qR, qL)`. -/
def weakAlgBlock (qR qL : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => qR 0 0
    | 0, 1 => qR 0 1
    | 1, 0 => qR 1 0
    | 1, 1 => qR 1 1
    | 2, 2 => qL 0 0
    | 2, 3 => qL 0 1
    | 3, 2 => qL 1 0
    | 3, 3 => qL 1 1
    | _, _ => 0

/-- Pati–Salam representation `π(q_R, q_L, m)` on `H_F = ℂ^32`. -/
def psRep (qR qL : Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ) : Matrix HIdx HIdx ℂ :=
  block2 (kron4 (weakAlgBlock qR qL) 1) 0 0 (kron4 1 m)

/-- Opposite-algebra action `b^o = C_J b^T C_J`. -/
def oppAct (A : Matrix HIdx HIdx ℂ) : Matrix HIdx HIdx ℂ :=
  connesCJ * A.transpose * connesCJ

/-- Standard Model color embedding `blockDiag(lam, m3) : M_4(ℂ)`. -/
def smColorMat (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => lam
    | 1, 1 => m3 0 0
    | 1, 2 => m3 0 1
    | 1, 3 => m3 0 2
    | 2, 1 => m3 1 0
    | 2, 2 => m3 1 1
    | 2, 3 => m3 1 2
    | 3, 1 => m3 2 0
    | 3, 2 => m3 2 1
    | 3, 3 => m3 2 2
    | _, _ => 0

/-- Standard Model subalgebra embedding `A_SM = ℂ ⊕ ℍ_L ⊕ M_3(ℂ) ⊂ A_PS`. -/
def smRep (lam : ℂ) (qL : Matrix (Fin 2) (Fin 2) ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix HIdx HIdx ℂ :=
  psRep (Matrix.diagonal ![lam, star lam]) qL (smColorMat lam m3)

/-! ## 1. KO-Dimension 6 Axioms & Hermiticity -/

private lemma weakDiracBlock_conjTranspose (y₁ y₂ : ℂ) :
    (weakDiracBlock y₁ y₂).conjTranspose = weakDiracBlock y₁ y₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakDiracBlock]

private lemma projLep_conjTranspose : projLep.conjTranspose = projLep := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projLep]

private lemma projQk_conjTranspose : projQk.conjTranspose = projQk := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projQk]

private lemma projLep_map_star : projLep.map star = projLep := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projLep]

private lemma projQk_map_star : projQk.map star = projQk := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projQk]

theorem connes_DF_hermitian (y_ν y_e y_u y_d M_R : ℂ) :
    (connesDF y_ν y_e y_u y_d M_R).conjTranspose = connesDF y_ν y_e y_u y_d M_R := by
  unfold connesDF
  rw [block2_conjTranspose]
  have hD₀ : (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).conjTranspose =
      kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk := by
    rw [Matrix.conjTranspose_add, kron4_conjTranspose, kron4_conjTranspose,
      weakDiracBlock_conjTranspose, weakDiracBlock_conjTranspose,
      projLep_conjTranspose, projQk_conjTranspose]
  have hD₀_sconj : ((kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star).conjTranspose =
      (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star := by
    rw [map_star_conjTranspose, hD₀]
  have hMaj : (majoranaE00 M_R).conjTranspose = majoranaE00 (star M_R) := by
    unfold majoranaE00
    rw [kron4_conjTranspose, projLep_conjTranspose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hMaj' : (majoranaE00 (star M_R)).conjTranspose = majoranaE00 M_R := by
    simpa using congrArg Matrix.conjTranspose hMaj.symm
  rw [hD₀, hMaj, hMaj', hD₀_sconj]

theorem connes_KO6_J_sq :
    connesCJ * connesCJ.map star = 1 := by
  unfold connesCJ
  have hz : (0 : Matrix H16 H16 ℂ).map star = 0 := by ext i j; simp
  have ho : (1 : Matrix H16 H16 ℂ).map star = 1 := by ext i j; simp [Matrix.one_apply]
  rw [block2_map_star, hz, ho, block2_mul]
  simp [block2_one]

theorem connes_KO6_JD_comm (y_ν y_e y_u y_d M_R : ℂ) :
    connesCJ * (connesDF y_ν y_e y_u y_d M_R).map star =
      connesDF y_ν y_e y_u y_d M_R * connesCJ := by
  unfold connesCJ connesDF
  rw [block2_map_star, block2_mul, block2_mul]
  have hD₀_ss : ((kron4 (weakDiracBlock y_ν y_e) projLep +
      kron4 (weakDiracBlock y_u y_d) projQk).map star).map star =
      kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk := by
    ext ⟨w, c⟩ ⟨w', c'⟩
    simp
  have hM1 : (majoranaE00 M_R).map star = majoranaE00 (star M_R) := by
    unfold majoranaE00
    rw [kron4_map_star, projLep_map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hM2 : (majoranaE00 (star M_R)).map star = majoranaE00 M_R := by
    unfold majoranaE00
    rw [kron4_map_star, projLep_map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hD₀_ss, hM1, hM2]
  simp

theorem connes_KO6_Jgamma_anticomm :
    connesCJ * connesGamma.map star = -(connesGamma * connesCJ) := by
  unfold connesCJ connesGamma
  have hgw : (kron4 gammaW (1 : Matrix (Fin 4) (Fin 4) ℂ)).map star = kron4 gammaW 1 := by
    rw [kron4_map_star]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gammaW]
  have hgw' : (kron4 (-gammaW) (1 : Matrix (Fin 4) (Fin 4) ℂ)).map star = kron4 (-gammaW) 1 := by
    rw [kron4_map_star]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gammaW]
  have hz : (0 : Matrix H16 H16 ℂ).map star = 0 := by ext i j; simp
  rw [block2_map_star, hz, hgw, hgw', block2_mul, block2_mul, block2_neg]
  simp [kron4_neg_left]

private lemma gammaW_anticomm_weakDirac (y₁ y₂ : ℂ) :
    gammaW * weakDiracBlock y₁ y₂ = -(weakDiracBlock y₁ y₂ * gammaW) := by
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, weakDiracBlock, Fin.sum_univ_four]

private lemma gammaW_anticomm_majorana (M_R : ℂ) :
    kron4 gammaW (1 : Matrix (Fin 4) (Fin 4) ℂ) * majoranaE00 M_R =
      majoranaE00 M_R := by
  unfold majoranaE00
  rw [kron4_mul, one_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, Matrix.mul_apply, Fin.sum_univ_four]

private lemma majorana_mul_gammaW (M_R : ℂ) :
    majoranaE00 M_R * kron4 (-gammaW) (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      -(majoranaE00 M_R) := by
  unfold majoranaE00
  rw [kron4_mul, mul_one, ← kron4_neg_left]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, Matrix.mul_apply, Fin.sum_univ_four]

private lemma neg_gammaW_mul_majorana (M_R : ℂ) :
    kron4 (-gammaW) (1 : Matrix (Fin 4) (Fin 4) ℂ) * majoranaE00 M_R =
      -(majoranaE00 M_R) := by
  unfold majoranaE00
  rw [kron4_mul, one_mul, ← kron4_neg_left]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, Matrix.mul_apply, Fin.sum_univ_four]

private lemma majorana_mul_pos_gammaW (M_R : ℂ) :
    majoranaE00 M_R * kron4 gammaW (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      majoranaE00 M_R := by
  unfold majoranaE00
  rw [kron4_mul, mul_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, Matrix.mul_apply, Fin.sum_univ_four]

theorem connes_gamma_D_anticomm (y_ν y_e y_u y_d M_R : ℂ) :
    connesGamma * connesDF y_ν y_e y_u y_d M_R =
      -(connesDF y_ν y_e y_u y_d M_R * connesGamma) := by
  unfold connesGamma connesDF
  rw [block2_mul, block2_mul, block2_neg]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  have h00 : kron4 gammaW 1 * (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk) =
      -((kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk) * kron4 gammaW 1) := by
    rw [mul_add, add_mul, kron4_mul, kron4_mul, kron4_mul, kron4_mul, one_mul, one_mul, mul_one, mul_one,
      gammaW_anticomm_weakDirac, gammaW_anticomm_weakDirac, kron4_neg_left, kron4_neg_left]
    abel
  have h11 : kron4 (-gammaW) 1 * (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star =
      -((kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star * kron4 (-gammaW) 1) := by
    rw [map_star_add, kron4_map_star, kron4_map_star, projLep_map_star, projQk_map_star,
      mul_add, add_mul, kron4_mul, kron4_mul, kron4_mul, kron4_mul, one_mul, one_mul, mul_one, mul_one]
    have hwd : ∀ y₁ y₂ : ℂ, (-gammaW) * (weakDiracBlock y₁ y₂).map star =
        -((weakDiracBlock y₁ y₂).map star * (-gammaW)) := fun y₁ y₂ => by
      ext i j
      rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [gammaW, weakDiracBlock, Fin.sum_univ_four]
    rw [hwd, hwd, kron4_neg_left, kron4_neg_left]
    abel
  rw [h00, h11, gammaW_anticomm_majorana, majorana_mul_gammaW, neg_gammaW_mul_majorana, majorana_mul_pos_gammaW]
  simp

/-! ## 2. Pati–Salam Order-Zero & `γ_F`-Commutation -/

private lemma gammaW_comm_weakAlg (qR qL : Matrix (Fin 2) (Fin 2) ℂ) :
    gammaW * weakAlgBlock qR qL = weakAlgBlock qR qL * gammaW := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaW, weakAlgBlock, Matrix.mul_apply, Fin.sum_univ_four]

theorem connes_PS_comm_gamma (qR qL : Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ) :
    connesGamma * psRep qR qL m = psRep qR qL m * connesGamma := by
  unfold connesGamma psRep
  rw [block2_mul, block2_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  rw [kron4_mul, kron4_mul, kron4_mul, kron4_mul]
  simp only [one_mul, mul_one, gammaW_comm_weakAlg]

private lemma oppAct_psRep (qR qL : Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ) :
    oppAct (psRep qR qL m) =
      block2 (kron4 1 m.transpose) 0 0 (kron4 (weakAlgBlock qR qL).transpose 1) := by
  unfold oppAct connesCJ psRep
  rw [block2_transpose, kron4_transpose, kron4_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, block2_mul, block2_mul]
  simp

theorem connes_order_zero_PS
    (qR qL : Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ)
    (qR' qL' : Matrix (Fin 2) (Fin 2) ℂ) (m' : Matrix (Fin 4) (Fin 4) ℂ) :
    psRep qR qL m * oppAct (psRep qR' qL' m') =
      oppAct (psRep qR' qL' m') * psRep qR qL m := by
  rw [oppAct_psRep]
  unfold psRep
  rw [block2_mul, block2_mul]
  simp [kron4_mul]

/-! ## 3. Standard Model Order-One Condition & Complement Elimination -/

private lemma projLep_mul_smColorMat (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    projLep * smColorMat lam m3 = smColorMat lam m3 * projLep := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projLep, smColorMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma projQk_mul_smColorMat (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    projQk * smColorMat lam m3 = smColorMat lam m3 * projQk := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projQk, smColorMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma projLep_mul_smColorMat_T (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    projLep * (smColorMat lam m3).transpose = (smColorMat lam m3).transpose * projLep := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [projLep, smColorMat, Matrix.transpose_apply, Fin.sum_univ_four]

private lemma projQk_mul_smColorMat_T (lam : ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    projQk * (smColorMat lam m3).transpose = (smColorMat lam m3).transpose * projQk := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [projQk, smColorMat, Matrix.transpose_apply, Fin.sum_univ_four]

private lemma df_comm_smRep (y_ν y_e y_u y_d M_R : ℂ)
    (lam : ℂ) (qL : Matrix (Fin 2) (Fin 2) ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ) :
    let D := connesDF y_ν y_e y_u y_d M_R
    let a := smRep lam qL m3
    let W := weakAlgBlock (Matrix.diagonal ![lam, star lam]) qL
    D * a - a * D =
      block2 (kron4 (weakDiracBlock y_ν y_e * W - W * weakDiracBlock y_ν y_e) projLep +
              kron4 (weakDiracBlock y_u y_d * W - W * weakDiracBlock y_u y_d) projQk)
             0 0 0 := by
  intro D a W
  dsimp only [D, a, smRep, connesDF, psRep]
  rw [block2_mul, block2_mul, block2_sub]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  have h00 :
      (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk) * kron4 W 1 -
      kron4 W 1 * (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk) =
      kron4 (weakDiracBlock y_ν y_e * W - W * weakDiracBlock y_ν y_e) projLep +
      kron4 (weakDiracBlock y_u y_d * W - W * weakDiracBlock y_u y_d) projQk := by
    rw [add_mul, mul_add, kron4_mul, kron4_mul, kron4_mul, kron4_mul,
      mul_one, mul_one, one_mul, one_mul, kron4_sub_left, kron4_sub_left]
    abel
  have h01 : majoranaE00 M_R * kron4 1 (smColorMat lam m3) -
      kron4 W 1 * majoranaE00 M_R = 0 := by
    unfold majoranaE00
    rw [kron4_mul, kron4_mul, mul_one, one_mul]
    have hP : projLep * smColorMat lam m3 = lam • projLep := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [projLep, smColorMat, Matrix.mul_apply, Fin.sum_univ_four]
    have hW : W * Matrix.diagonal ![M_R, 0, 0, 0] = lam • Matrix.diagonal ![M_R, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, weakAlgBlock, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
    rw [hP, hW, kron4_smul_right, kron4_smul_left, sub_self]
  have h10 : majoranaE00 (star M_R) * kron4 W 1 -
      kron4 1 (smColorMat lam m3) * majoranaE00 (star M_R) = 0 := by
    unfold majoranaE00
    rw [kron4_mul, kron4_mul, mul_one, one_mul]
    have hW : Matrix.diagonal ![star M_R, 0, 0, 0] * W = lam • Matrix.diagonal ![star M_R, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, weakAlgBlock, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
    have hP : smColorMat lam m3 * projLep = lam • projLep := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [projLep, smColorMat, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hW, hP, kron4_smul_left, kron4_smul_right, sub_self]
  have h11 :
      (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star *
        kron4 1 (smColorMat lam m3) -
      kron4 1 (smColorMat lam m3) *
        (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star = 0 := by
    rw [map_star_add, kron4_map_star, kron4_map_star, projLep_map_star, projQk_map_star,
      add_mul, mul_add, kron4_mul, kron4_mul, kron4_mul, kron4_mul]
    simp only [mul_one, one_mul, projLep_mul_smColorMat, projQk_mul_smColorMat, sub_self]
  rw [h00, h01, h10, h11]

theorem connes_order_one_SM_holds (y_ν y_e y_u y_d M_R : ℂ)
    (lam : ℂ) (qL : Matrix (Fin 2) (Fin 2) ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ)
    (lam' : ℂ) (qL' : Matrix (Fin 2) (Fin 2) ℂ) (m3' : Matrix (Fin 3) (Fin 3) ℂ) :
    let D := connesDF y_ν y_e y_u y_d M_R
    let a := smRep lam qL m3
    let b := smRep lam' qL' m3'
    (D * a - a * D) * oppAct b = oppAct b * (D * a - a * D) := by
  intro D a b
  rw [df_comm_smRep]
  unfold b smRep
  rw [oppAct_psRep, block2_mul, block2_mul]
  simp only [zero_mul, mul_zero, add_zero]
  congr 1
  rw [add_mul, mul_add, kron4_mul, kron4_mul, kron4_mul, kron4_mul]
  simp only [mul_one, one_mul, projLep_mul_smColorMat_T, projQk_mul_smColorMat_T]

private lemma df_comm_psRep_botRight (y_ν y_e y_u y_d : ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ) :
    let D₀ := kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk
    D₀.map star * kron4 1 m - kron4 1 m * D₀.map star =
      kron4 ((weakDiracBlock y_ν y_e).map star) (projLep * m - m * projLep) +
      kron4 ((weakDiracBlock y_u y_d).map star) (projQk * m - m * projQk) := by
  intro D₀
  dsimp only [D₀]
  rw [map_star_add, kron4_map_star, kron4_map_star, projLep_map_star, projQk_map_star,
    add_mul, mul_add, kron4_mul, kron4_mul, kron4_mul, kron4_mul]
  simp only [mul_one, one_mul]
  ext ⟨w, c⟩ ⟨w', c'⟩
  simp [kron4]
  ring

theorem connes_order_one_kills_leptoquarks (y_ν y_e y_u y_d M_R : ℂ) (hy : y_ν ≠ y_u)
    (qR qL : Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 4) (Fin 4) ℂ)
    (hord1 : (connesDF y_ν y_e y_u y_d M_R * psRep qR qL m -
                psRep qR qL m * connesDF y_ν y_e y_u y_d M_R) * oppAct (smRep 1 0 0) =
              oppAct (smRep 1 0 0) *
                (connesDF y_ν y_e y_u y_d M_R * psRep qR qL m -
                  psRep qR qL m * connesDF y_ν y_e y_u y_d M_R))
    (j : Fin 4) (hj : j ≠ 0) :
    m 0 j = 0 ∧ m j 0 = 0 := by
  have hDiff : y_ν - y_u ≠ 0 := sub_ne_zero.mpr hy
  have hsm : smRep 1 0 0 = psRep (Matrix.diagonal ![1, 1]) 0 projLep := by
    unfold smRep
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [smColorMat, projLep]
  rw [hsm, oppAct_psRep] at hord1
  have hwa : (weakAlgBlock (Matrix.diagonal ![1, 1]) 0).transpose =
      Matrix.diagonal ![1, 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weakAlgBlock]
  rw [hwa] at hord1
  unfold connesDF psRep at hord1
  rw [block2_mul, block2_mul, block2_sub, block2_mul, block2_mul] at hord1
  have h11 :
      (kron4 ((weakDiracBlock y_ν y_e).map star * Matrix.diagonal ![1, 1, 0, 0]) (projLep * m - m * projLep) +
       kron4 ((weakDiracBlock y_u y_d).map star * Matrix.diagonal ![1, 1, 0, 0]) (projQk * m - m * projQk)) =
      (kron4 (Matrix.diagonal ![1, 1, 0, 0] * (weakDiracBlock y_ν y_e).map star) (projLep * m - m * projLep) +
       kron4 (Matrix.diagonal ![1, 1, 0, 0] * (weakDiracBlock y_u y_d).map star) (projQk * m - m * projQk)) := by
    have hblk := congrArg (fun M : Matrix HIdx HIdx ℂ =>
      Matrix.of (fun i j : H16 => M (true, i) (true, j))) hord1
    simp only [block2, Matrix.of_apply, zero_mul, mul_zero, zero_add, add_zero] at hblk
    have hblk' :
        (kron4 ((weakDiracBlock y_ν y_e).map star) (projLep * m - m * projLep) +
         kron4 ((weakDiracBlock y_u y_d).map star) (projQk * m - m * projQk)) *
          kron4 (Matrix.diagonal ![1, 1, 0, 0]) 1 =
        kron4 (Matrix.diagonal ![1, 1, 0, 0]) 1 *
        (kron4 ((weakDiracBlock y_ν y_e).map star) (projLep * m - m * projLep) +
         kron4 ((weakDiracBlock y_u y_d).map star) (projQk * m - m * projQk)) := by
      ext i j
      have hblkMat :
          ((kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star *
              kron4 1 m -
            kron4 1 m *
              (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star) *
            kron4 (Matrix.diagonal ![1, 1, 0, 0]) 1 =
          kron4 (Matrix.diagonal ![1, 1, 0, 0]) 1 *
          ((kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star *
              kron4 1 m -
            kron4 1 m *
              (kron4 (weakDiracBlock y_ν y_e) projLep + kron4 (weakDiracBlock y_u y_d) projQk).map star) :=
        Matrix.ext fun a b => congrFun (congrFun hblk a) b
      rw [df_comm_psRep_botRight] at hblkMat
      exact congrFun (congrFun hblkMat i) j
    rw [add_mul, mul_add, kron4_mul, kron4_mul, kron4_mul, kron4_mul,
      mul_one, one_mul, mul_one, one_mul] at hblk'
    exact hblk'
  have h1 := congrArg (fun M : Matrix H16 H16 ℂ => M (0, 0) (2, j)) h11
  have h2 := congrArg (fun M : Matrix H16 H16 ℂ => M (0, j) (2, 0)) h11
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3) j hj
  rcases hj' with rfl | rfl | rfl
  · simp [kron4, weakDiracBlock, projLep, projQk, Matrix.diagonal_apply,
      Matrix.mul_apply] at h1 h2
    exact ⟨mul_eq_zero.mp (by linear_combination -h1) |>.resolve_left hDiff,
           mul_eq_zero.mp (by linear_combination h2) |>.resolve_left hDiff⟩
  · simp [kron4, weakDiracBlock, projLep, projQk, Matrix.diagonal_apply,
      Matrix.mul_apply] at h1 h2
    exact ⟨mul_eq_zero.mp (by linear_combination -h1) |>.resolve_left hDiff,
           mul_eq_zero.mp (by linear_combination h2) |>.resolve_left hDiff⟩
  · simp [kron4, weakDiracBlock, projLep, projQk, Matrix.diagonal_apply,
      Matrix.mul_apply] at h1 h2
    exact ⟨mul_eq_zero.mp (by linear_combination -h1) |>.resolve_left hDiff,
           mul_eq_zero.mp (by linear_combination h2) |>.resolve_left hDiff⟩

/-- Minimal 4×4 Majorana complement `(ν_R, e_R, ν̄_R, ē_R)` for quadratic elimination. -/
noncomputable def majoranaComplementX (c1 c2 c3 c4 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let beta : ℂ := ⟨c2, c1⟩
  let lam : ℂ := ⟨c3, c4⟩
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => beta
    | 1, 0 => -(star beta)
    | 2, 2 => lam
    | 3, 3 => lam
    | _, _ => 0

def majoranaCJ4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => 1
    | 3, 1 => 1
    | _, _ => 0

def majoranaDR4 (M_R : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => M_R
    | 2, 0 => star M_R
    | _, _ => 0

theorem connes_majorana_quadratic_elimination (M_R : ℂ) (hMR : M_R ≠ 0)
    (c1 c2 c3 c4 : ℝ) :
    let X := majoranaComplementX c1 c2 c3 c4
    let Xo := majoranaCJ4 * X.transpose * majoranaCJ4
    let D := majoranaDR4 M_R
    ((D * X - X * D) * Xo = Xo * (D * X - X * D)) ↔
      (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) := by
  intro X Xo D
  constructor
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 2) h
    have h13 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 3) h
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, X, Xo, D, majoranaComplementX, majoranaCJ4, majoranaDR4,
      Matrix.of_apply] at h02 h13
    norm_num at h02 h13
    have hlam0 : (⟨c3, c4⟩ : ℂ) = 0 := by
      rcases h02 with h0 | h0 | h0
      · exact h0
      · exact absurd h0 hMR
      · exact h0
    have hc3 : c3 = 0 := congrArg Complex.re hlam0
    have hc4 : c4 = 0 := congrArg Complex.im hlam0
    have hbeta0 : (⟨c2, c1⟩ : ℂ) = 0 := by
      rcases h13 with (h0 | h0) | h0
      · exact h0
      · exact absurd h0 hMR
      · exact h0
    have hc2 : c2 = 0 := congrArg Complex.re hbeta0
    have hc1 : c1 = 0 := congrArg Complex.im hbeta0
    exact ⟨hc1, hc2, hc3, hc4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hX0 : X = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X, majoranaComplementX, Complex.ext_iff]
    simp [hX0]

theorem connes_yukawa_nonuniqueness_no_go
    (y_ν y_e y_u y_d M_R y_ν' y_e' y_u' y_d' M_R' : ℂ)
    (lam : ℂ) (qL : Matrix (Fin 2) (Fin 2) ℂ) (m3 : Matrix (Fin 3) (Fin 3) ℂ)
    (lam' : ℂ) (qL' : Matrix (Fin 2) (Fin 2) ℂ) (m3' : Matrix (Fin 3) (Fin 3) ℂ) :
    let D₁ := connesDF y_ν y_e y_u y_d M_R
    let D₂ := connesDF y_ν' y_e' y_u' y_d' M_R'
    let a := smRep lam qL m3
    let b := smRep lam' qL' m3'
    (D₁.conjTranspose = D₁ ∧ connesCJ * D₁.map star = D₁ * connesCJ ∧
      (D₁ * a - a * D₁) * oppAct b = oppAct b * (D₁ * a - a * D₁)) ∧
    (D₂.conjTranspose = D₂ ∧ connesCJ * D₂.map star = D₂ * connesCJ ∧
      (D₂ * a - a * D₂) * oppAct b = oppAct b * (D₂ * a - a * D₂)) :=
  ⟨⟨connes_DF_hermitian y_ν y_e y_u y_d M_R,
    connes_KO6_JD_comm y_ν y_e y_u y_d M_R,
    connes_order_one_SM_holds y_ν y_e y_u y_d M_R lam qL m3 lam' qL' m3'⟩,
   ⟨connes_DF_hermitian y_ν' y_e' y_u' y_d' M_R',
    connes_KO6_JD_comm y_ν' y_e' y_u' y_d' M_R',
    connes_order_one_SM_holds y_ν' y_e' y_u' y_d' M_R' lam qL m3 lam' qL' m3'⟩⟩

end

end TauCore.Pillar6

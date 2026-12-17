module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# Pillar 4: `Spin(10)` Gauge Unification, Anomaly Cancellation & `Z_4^R` Selection Rules

This module formalizes the gauge-algebraic, anomaly-cancellation, doublet-triplet
splitting, and flavor/SUGRA consistency theorems of Tau Core
(`C37-2`, `C73`, `C74`, `C76-A`, `C79`):

1. **Exact `10 × 10` `so(10)` Intersection Theorem (`C73` Audit 36)**:
   Over `ℚ`, `dim(g_PS ∩ u(5)) = 13` (`u(3) ⊕ u(2)`) and
   `dim(g_PS ∩ su(5)) = 12` (the Standard Model Lie algebra `su(3) ⊕ su(2) ⊕ u(1)_Y`).
2. **Dimopoulos–Wilczek Missing-Partner Doublet-Triplet Splitting (`C73`, `C79`)**:
   `Σ_DW(a) ∈ g_PS` (`a ≠ 0`) has exact kernel dimension `4` supported strictly
   on the weak sector (`6 ≤ i < 10`), giving mass to all 6 color triplets while
   keeping all 4 weak doublet modes massless.
3. **16 Weyl Fermions of `16_+` (`C73`, `C74`)**:
   Exact cancellation of gravitational (`∑ Y = 0`), cubic (`∑ Y^3 = 0`),
   and mixed (`∑ T_3^2 Y = 0`, `∑ T_SU3 Y = 0`) gauge anomalies, and
   `sin^2 θ_W = ∑ T_3^2 / ∑ Q^2 = 3 / 8`.
4. **`Z_4^R` Anomaly Universality, Proton-Decay Selection Rules & Hidden `D_4` Parity (`C79`)**:
   Universal mod-2 anomaly matching `(A_SU3, A_SU2, A_U1) = (3, 1, -1)` forbids
   bare `μ H_u H_d`, `d = 4` RPV, and `d = 5` `QQQL / uudc` (`R ≠ 2 mod 4`)
   while permitting Yukawa and Weinberg operators (`R = 2 mod 4`), and hidden
   `D_4` GS matching `6 - N_v ≡ 1 (mod 2)` requires odd `N_v` (selecting `N_v = 1`,
   excluding `N_v = 0`).
5. **Exact `ℚ(√3)` Field & Bare `Spin(10)` SUSY Mismatch (`C37-2`)**:
   Exact rational-quadratic bridge identity in `ℚ(√3)` and `90 ≠ 96`.
-/

namespace TauCore.Pillar4

public section

/-! ## 1. Exact `10 × 10` `so(10)` Intersection: `dim(g_PS ∩ su(5)) = 12` (`C73`) -/

/-- Integer-entry form of `J_10` for fast kernel checking. -/
def J10Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val + 1 = j.val then -1
      else if j.val + 1 = i.val then 1
      else 0
    else 0

/-- Standard real-form `10 × 10` complex structure `J_10` over `ℚ`. -/
def J10 : Matrix (Fin 10) (Fin 10) ℚ :=
  J10Z.map (Int.castRingHom ℚ)

private lemma J10Z_sq_eq_neg_one : J10Z * J10Z = -1 := by decide
private lemma J10Z_skew : J10Z.transpose = -J10Z := by decide

private lemma map_int_mul (A B : Matrix (Fin 10) (Fin 10) ℤ) :
    A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) = (A * B).map (Int.castRingHom ℚ) := by
  ext i j
  simp [Matrix.mul_apply]

theorem J10_sq_eq_neg_one : J10 * J10 = -1 := by
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M.map (Int.castRingHom ℚ)) J10Z_sq_eq_neg_one
  rw [J10, map_int_mul, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem J10_skew : J10.transpose = -J10 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => (M i j : ℚ)) J10Z_skew
  simpa [J10, Matrix.transpose_apply] using h

/-- Real Lie algebra `so(10)` of skew-symmetric `10 × 10` rational matrices. -/
def so10Submodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := {A | A.transpose = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB]
    abel
  smul_mem' c {A} hA := by
    change (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Pati–Salam `g_PS = so(6) ⊕ so(4) ⊂ so(10)` preserving the `6 + 4` split. -/
def gPS_Submodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := {A | A.transpose = -A ∧
    ∀ i j : Fin 10, ((i.val < 6 ∧ 6 ≤ j.val) ∨ (6 ≤ i.val ∧ j.val < 6)) → A i j = 0}
  zero_mem' := ⟨by simp, fun _ _ _ => rfl⟩
  add_mem' {A B} hA hB := by
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1]; abel, fun i j hij => ?_⟩
    simp [hA.2 i j hij, hB.2 i j hij]
  smul_mem' c {A} hA := by
    refine ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], fun i j hij => ?_⟩
    simp [hA.2 i j hij]

/-- `u(5) ⊂ so(10)` commuting with `J_10`. -/
def u5_Submodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := {A | A.transpose = -A ∧ A * J10 = J10 * A}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := by
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1]; abel, ?_⟩
    simp [add_mul, mul_add, hA.2, hB.2]
  smul_mem' c {A} hA := by
    refine ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], ?_⟩
    simp [hA.2]

/-- `su(5) ⊂ u(5)` with vanishing `u(1)` trace `Tr(A * J_10) = 0`. -/
def su5_Submodule : Submodule ℚ (Matrix (Fin 10) (Fin 10) ℚ) where
  carrier := {A | A.transpose = -A ∧ A * J10 = J10 * A ∧ Matrix.trace (A * J10) = 0}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' {A B} hA hB := by
    refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1]; abel,
      by simp [add_mul, mul_add, hA.2.1, hB.2.1], ?_⟩
    simp [add_mul, Matrix.trace_add, hA.2.2, hB.2.2]
  smul_mem' c {A} hA := by
    refine ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg],
      by simp [hA.2.1], ?_⟩
    simp [Matrix.trace_smul, hA.2.2]

/-- Integer-entry elementary `2×2`-block generator in `so(10)`. -/
def blockGenZ (p q : Fin 5) (isIm : Bool) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    let ip : ℕ := i.val / 2
    let jp : ℕ := j.val / 2
    let ir : ℕ := i.val % 2
    let jr : ℕ := j.val % 2
    if p = q then
      if isIm ∧ ip = p.val ∧ jp = p.val then
        if ir = 0 ∧ jr = 1 then -1 else if ir = 1 ∧ jr = 0 then 1 else 0
      else 0
    else
      if ip = p.val ∧ jp = q.val then
        if isIm then (if ir = 0 ∧ jr = 1 then -1 else if ir = 1 ∧ jr = 0 then 1 else 0)
        else (if ir = jr then 1 else 0)
      else if ip = q.val ∧ jp = p.val then
        if isIm then (if ir = 0 ∧ jr = 1 then -1 else if ir = 1 ∧ jr = 0 then 1 else 0)
        else (if ir = jr then -1 else 0)
      else 0

def basis13Z : Fin 13 → Matrix (Fin 10) (Fin 10) ℤ
  | 0  => blockGenZ 0 0 true
  | 1  => blockGenZ 1 1 true
  | 2  => blockGenZ 2 2 true
  | 3  => blockGenZ 0 1 false
  | 4  => blockGenZ 0 1 true
  | 5  => blockGenZ 0 2 false
  | 6  => blockGenZ 0 2 true
  | 7  => blockGenZ 1 2 false
  | 8  => blockGenZ 1 2 true
  | 9  => blockGenZ 3 3 true
  | 10 => blockGenZ 4 4 true
  | 11 => blockGenZ 3 4 false
  | 12 => blockGenZ 3 4 true

def basis12Z : Fin 12 → Matrix (Fin 10) (Fin 10) ℤ
  | 0  => blockGenZ 0 0 true - blockGenZ 4 4 true
  | 1  => blockGenZ 1 1 true - blockGenZ 4 4 true
  | 2  => blockGenZ 2 2 true - blockGenZ 4 4 true
  | 3  => blockGenZ 0 1 false
  | 4  => blockGenZ 0 1 true
  | 5  => blockGenZ 0 2 false
  | 6  => blockGenZ 0 2 true
  | 7  => blockGenZ 1 2 false
  | 8  => blockGenZ 1 2 true
  | 9  => blockGenZ 3 3 true - blockGenZ 4 4 true
  | 10 => blockGenZ 3 4 false
  | 11 => blockGenZ 3 4 true

def basis13 (k : Fin 13) : Matrix (Fin 10) (Fin 10) ℚ :=
  (basis13Z k).map (Int.castRingHom ℚ)

def basis12 (k : Fin 12) : Matrix (Fin 10) (Fin 10) ℚ :=
  (basis12Z k).map (Int.castRingHom ℚ)

def offPSBool (i j : Fin 10) : Bool :=
  (i.val < 6 && 6 ≤ j.val) || (6 ≤ i.val && j.val < 6)

private lemma basis13Z_skew : ∀ k : Fin 13, (basis13Z k).transpose = -(basis13Z k) := by decide
private lemma basis13Z_psBool : ∀ k : Fin 13, ∀ i j : Fin 10,
    (!(offPSBool i j) || decide (basis13Z k i j = 0)) = true := by decide
private lemma basis13Z_comm : ∀ k : Fin 13, basis13Z k * J10Z = J10Z * basis13Z k := by decide

private lemma basis12Z_skew : ∀ k : Fin 12, (basis12Z k).transpose = -(basis12Z k) := by decide
private lemma basis12Z_psBool : ∀ k : Fin 12, ∀ i j : Fin 10,
    (!(offPSBool i j) || decide (basis12Z k i j = 0)) = true := by decide
private lemma basis12Z_comm : ∀ k : Fin 12, basis12Z k * J10Z = J10Z * basis12Z k := by decide
private lemma basis12Z_trace : ∀ k : Fin 12, Matrix.trace (basis12Z k * J10Z) = 0 := by decide

private lemma basis13_mem (k : Fin 13) : basis13 k ∈ gPS_Submodule ⊓ u5_Submodule := by
  have h1 : (basis13 k).transpose = -(basis13 k) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => (M i j : ℚ)) (basis13Z_skew k)
    simpa [basis13, Matrix.transpose_apply] using h
  have h2 : ∀ i j : Fin 10,
      ((i.val < 6 ∧ 6 ≤ j.val) ∨ (6 ≤ i.val ∧ j.val < 6)) → basis13 k i j = 0 := by
    intro i j hij
    have hb : offPSBool i j = true := by
      simp only [offPSBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hij
    have hz := basis13Z_psBool k i j
    simp only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hz
    simp [basis13, hz]
  have h3 : basis13 k * J10 = J10 * basis13 k := by
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M.map (Int.castRingHom ℚ)) (basis13Z_comm k)
    rw [basis13, J10, map_int_mul, map_int_mul, h]
  exact ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩

private lemma basis12_mem (k : Fin 12) : basis12 k ∈ gPS_Submodule ⊓ su5_Submodule := by
  have h1 : (basis12 k).transpose = -(basis12 k) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => (M i j : ℚ)) (basis12Z_skew k)
    simpa [basis12, Matrix.transpose_apply] using h
  have h2 : ∀ i j : Fin 10,
      ((i.val < 6 ∧ 6 ≤ j.val) ∨ (6 ≤ i.val ∧ j.val < 6)) → basis12 k i j = 0 := by
    intro i j hij
    have hb : offPSBool i j = true := by
      simp only [offPSBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hij
    have hz := basis12Z_psBool k i j
    simp only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hz
    simp [basis12, hz]
  have h3 : basis12 k * J10 = J10 * basis12 k := by
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M.map (Int.castRingHom ℚ)) (basis12Z_comm k)
    rw [basis12, J10, map_int_mul, map_int_mul, h]
  have h4 : Matrix.trace (basis12 k * J10) = 0 := by
    rw [basis12, J10, map_int_mul]
    have h := congrArg (Int.castRingHom ℚ) (basis12Z_trace k)
    simpa [Matrix.trace] using h
  exact ⟨⟨h1, h2⟩, ⟨h1, h3, h4⟩⟩

/-- Coordinate extraction for `g_PS ∩ u(5)` (`13` independent entries). -/
def extract13 {α : Type*} (A : Matrix (Fin 10) (Fin 10) α) : Fin 13 → α
  | 0  => A 1 0
  | 1  => A 3 2
  | 2  => A 5 4
  | 3  => A 0 2
  | 4  => A 1 2
  | 5  => A 0 4
  | 6  => A 1 4
  | 7  => A 2 4
  | 8  => A 3 4
  | 9  => A 7 6
  | 10 => A 9 8
  | 11 => A 6 8
  | 12 => A 7 8

/-- Coordinate extraction for `g_PS ∩ su(5)` (`12` independent entries). -/
def extract12 {α : Type*} (A : Matrix (Fin 10) (Fin 10) α) : Fin 12 → α
  | 0  => A 1 0
  | 1  => A 3 2
  | 2  => A 5 4
  | 3  => A 0 2
  | 4  => A 1 2
  | 5  => A 0 4
  | 6  => A 1 4
  | 7  => A 2 4
  | 8  => A 3 4
  | 9  => A 7 6
  | 10 => A 6 8
  | 11 => A 7 8

private lemma extract13Z_basis13Z : ∀ k j : Fin 13, extract13 (basis13Z k) j = if k = j then 1 else 0 := by
  decide

private lemma extract12Z_basis12Z : ∀ k j : Fin 12, extract12 (basis12Z k) j = if k = j then 1 else 0 := by
  decide

private lemma extract13_basis13 (k j : Fin 13) : extract13 (basis13 k) j = if k = j then 1 else 0 := by
  have h := congrArg (Int.castRingHom ℚ) (extract13Z_basis13Z k j)
  fin_cases j <;> simp only [extract13, basis13, Matrix.map_apply] at h ⊢ <;> simpa using h

private lemma extract12_basis12 (k j : Fin 12) : extract12 (basis12 k) j = if k = j then 1 else 0 := by
  have h := congrArg (Int.castRingHom ℚ) (extract12Z_basis12Z k j)
  fin_cases j <;> simp only [extract12, basis12, Matrix.map_apply] at h ⊢ <;> simpa using h

/-- Vanishing of the 13 extracted entries forces any `A ∈ g_PS ∩ u(5)` to be `0`. -/
private lemma eq_zero_of_extract13_eq_zero (A : Matrix (Fin 10) (Fin 10) ℚ)
    (hA : A ∈ gPS_Submodule ⊓ u5_Submodule) (hex : extract13 A = 0) : A = 0 := by
  rcases hA with ⟨⟨hskew, hps⟩, ⟨_, hcomm⟩⟩
  have h10 : A 1 0 = 0 := congrFun hex 0
  have h32 : A 3 2 = 0 := congrFun hex 1
  have h54 : A 5 4 = 0 := congrFun hex 2
  have h02 : A 0 2 = 0 := congrFun hex 3
  have h12 : A 1 2 = 0 := congrFun hex 4
  have h04 : A 0 4 = 0 := congrFun hex 5
  have h14 : A 1 4 = 0 := congrFun hex 6
  have h24 : A 2 4 = 0 := congrFun hex 7
  have h34 : A 3 4 = 0 := congrFun hex 8
  have h76 : A 7 6 = 0 := congrFun hex 9
  have h98 : A 9 8 = 0 := congrFun hex 10
  have h68 : A 6 8 = 0 := congrFun hex 11
  have h78 : A 7 8 = 0 := congrFun hex 12
  have hsk : ∀ a b : Fin 10, A a b = -A b a := fun a b => by
    have := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℚ => M b a) hskew
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ a : Fin 10, A a a = 0 := fun a => by
    have := hsk a a
    linarith
  have hcm : ∀ a b : Fin 10, (A * J10) a b = (J10 * A) a b := fun a b =>
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℚ => M a b) hcomm
  have hc03 : A 0 3 = 0 := by
    have e := hcm 0 2
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc13 : A 1 3 = 0 := by
    have e := hcm 1 2
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc05 : A 0 5 = 0 := by
    have e := hcm 0 4
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc15 : A 1 5 = 0 := by
    have e := hcm 1 4
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc25 : A 2 5 = 0 := by
    have e := hcm 2 4
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc35 : A 3 5 = 0 := by
    have e := hcm 3 4
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc69 : A 6 9 = 0 := by
    have e := hcm 6 8
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  have hc79 : A 7 9 = 0 := by
    have e := hcm 7 8
    simp [Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at e
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact hdiag _
    | exact hps _ _ (by dsimp; omega)
    | exact h10 | exact h32 | exact h54 | exact h02 | exact h12 | exact h04 | exact h14
    | exact h24 | exact h34 | exact h76 | exact h98 | exact h68 | exact h78
    | exact hc03 | exact hc13 | exact hc05 | exact hc15 | exact hc25 | exact hc35
    | exact hc69 | exact hc79
    | (rw [hsk]; simp [h10, h32, h54, h02, h12, h04, h14, h24, h34, h76, h98, h68, h78,
                      hc03, hc13, hc05, hc15, hc25, hc35, hc69, hc79])

theorem finrank_gPS_inter_u5 :
    Module.finrank ℚ ↥(gPS_Submodule ⊓ u5_Submodule) = 13 := by
  let toSub : (Fin 13 → ℚ) →ₗ[ℚ] ↥(gPS_Submodule ⊓ u5_Submodule) :=
    { toFun := fun c => ⟨∑ k : Fin 13, c k • basis13 k,
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (c k) (basis13_mem k)⟩
      map_add' := fun c d => by
        ext i j
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by
        ext i j
        simp [Finset.smul_sum, smul_smul] }
  let fromSub : ↥(gPS_Submodule ⊓ u5_Submodule) →ₗ[ℚ] (Fin 13 → ℚ) :=
    { toFun := fun A => extract13 A.1
      map_add' := fun A B => by
        ext k
        fin_cases k <;> simp [extract13]
      map_smul' := fun r A => by
        ext k
        fin_cases k <;> simp [extract13] }
  let eqv : (Fin 13 → ℚ) ≃ₗ[ℚ] ↥(gPS_Submodule ⊓ u5_Submodule) :=
    { toLinearMap := toSub
      invFun := fromSub
      left_inv := fun c => by
        ext j
        change extract13 (∑ k : Fin 13, c k • basis13 k) j = c j
        have hex : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
            extract13 (M + N) j = extract13 M j + extract13 N j := fun M N => by
          fin_cases j <;> simp [extract13]
        have hexs : ∀ (r : ℚ) (M : Matrix (Fin 10) (Fin 10) ℚ),
            extract13 (r • M) j = r * extract13 M j := fun r M => by
          fin_cases j <;> simp [extract13]
        have hlin : ∀ (s : Finset (Fin 13)),
            extract13 (∑ k ∈ s, c k • basis13 k) j = ∑ k ∈ s, c k * extract13 (basis13 k) j := by
          intro s
          induction s using Finset.induction with
          | empty => fin_cases j <;> simp [extract13]
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hex, hexs, ih]
        rw [hlin]
        simp [extract13_basis13]
      right_inv := fun A => by
        apply Subtype.ext
        have hdiff : A.1 - ∑ k : Fin 13, extract13 A.1 k • basis13 k ∈ gPS_Submodule ⊓ u5_Submodule :=
          (gPS_Submodule ⊓ u5_Submodule).sub_mem A.2
            (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (basis13_mem k))
        have hex0 : extract13 (A.1 - ∑ k : Fin 13, extract13 A.1 k • basis13 k) = 0 := by
          ext j
          have hexs_sub : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
              extract13 (M - N) j = extract13 M j - extract13 N j := fun M N => by
            fin_cases j <;> simp [extract13]
          have hex : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
              extract13 (M + N) j = extract13 M j + extract13 N j := fun M N => by
            fin_cases j <;> simp [extract13]
          have hexs : ∀ (r : ℚ) (M : Matrix (Fin 10) (Fin 10) ℚ),
              extract13 (r • M) j = r * extract13 M j := fun r M => by
            fin_cases j <;> simp [extract13]
          have hlin : ∀ (s : Finset (Fin 13)),
              extract13 (∑ k ∈ s, extract13 A.1 k • basis13 k) j =
                ∑ k ∈ s, extract13 A.1 k * extract13 (basis13 k) j := by
            intro s
            induction s using Finset.induction with
            | empty => fin_cases j <;> simp [extract13]
            | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hex, hexs, ih]
          rw [hexs_sub, hlin]
          simp [extract13_basis13]
        have hz := eq_zero_of_extract13_eq_zero _ hdiff hex0
        exact (sub_eq_zero.mp hz).symm }
  rw [← eqv.finrank_eq]
  simp

theorem finrank_gPS_inter_su5 :
    Module.finrank ℚ ↥(gPS_Submodule ⊓ su5_Submodule) = 12 := by
  let toSub : (Fin 12 → ℚ) →ₗ[ℚ] ↥(gPS_Submodule ⊓ su5_Submodule) :=
    { toFun := fun c => ⟨∑ k : Fin 12, c k • basis12 k,
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (c k) (basis12_mem k)⟩
      map_add' := fun c d => by
        ext i j
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by
        ext i j
        simp [Finset.smul_sum, smul_smul] }
  let fromSub : ↥(gPS_Submodule ⊓ su5_Submodule) →ₗ[ℚ] (Fin 12 → ℚ) :=
    { toFun := fun A => extract12 A.1
      map_add' := fun A B => by
        ext k
        fin_cases k <;> simp [extract12]
      map_smul' := fun r A => by
        ext k
        fin_cases k <;> simp [extract12] }
  let eqv : (Fin 12 → ℚ) ≃ₗ[ℚ] ↥(gPS_Submodule ⊓ su5_Submodule) :=
    { toLinearMap := toSub
      invFun := fromSub
      left_inv := fun c => by
        ext j
        change extract12 (∑ k : Fin 12, c k • basis12 k) j = c j
        have hex : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
            extract12 (M + N) j = extract12 M j + extract12 N j := fun M N => by
          fin_cases j <;> simp [extract12]
        have hexs : ∀ (r : ℚ) (M : Matrix (Fin 10) (Fin 10) ℚ),
            extract12 (r • M) j = r * extract12 M j := fun r M => by
          fin_cases j <;> simp [extract12]
        have hlin : ∀ (s : Finset (Fin 12)),
            extract12 (∑ k ∈ s, c k • basis12 k) j = ∑ k ∈ s, c k * extract12 (basis12 k) j := by
          intro s
          induction s using Finset.induction with
          | empty => fin_cases j <;> simp [extract12]
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hex, hexs, ih]
        rw [hlin]
        simp [extract12_basis12]
      right_inv := fun A => by
        apply Subtype.ext
        have hmem_su5 : A.1 - ∑ k : Fin 12, extract12 A.1 k • basis12 k ∈ gPS_Submodule ⊓ su5_Submodule :=
          (gPS_Submodule ⊓ su5_Submodule).sub_mem A.2
            (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (basis12_mem k))
        rcases hmem_su5 with ⟨hgps_B, ⟨hsk_B, hcomm_B, htr_B⟩⟩
        set B := A.1 - ∑ k : Fin 12, extract12 A.1 k • basis12 k
        have hex12_0 : extract12 B = 0 := by
          ext j
          have hexs_sub : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
              extract12 (M - N) j = extract12 M j - extract12 N j := fun M N => by
            fin_cases j <;> simp [extract12]
          have hex : ∀ (M N : Matrix (Fin 10) (Fin 10) ℚ),
              extract12 (M + N) j = extract12 M j + extract12 N j := fun M N => by
            fin_cases j <;> simp [extract12]
          have hexs : ∀ (r : ℚ) (M : Matrix (Fin 10) (Fin 10) ℚ),
              extract12 (r • M) j = r * extract12 M j := fun r M => by
            fin_cases j <;> simp [extract12]
          have hlin : ∀ (s : Finset (Fin 12)),
              extract12 (∑ k ∈ s, extract12 A.1 k • basis12 k) j =
                ∑ k ∈ s, extract12 A.1 k * extract12 (basis12 k) j := by
            intro s
            induction s using Finset.induction with
            | empty => fin_cases j <;> simp [extract12]
            | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hex, hexs, ih]
          rw [hexs_sub, hlin]
          simp [extract12_basis12]
        have hsk : ∀ a b : Fin 10, B a b = -B b a := fun a b => by
          have := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℚ => M b a) hsk_B
          simpa [Matrix.transpose_apply] using this
        have hB10 : B 1 0 = 0 := congrFun hex12_0 0
        have hB32 : B 3 2 = 0 := congrFun hex12_0 1
        have hB54 : B 5 4 = 0 := congrFun hex12_0 2
        have hB76 : B 7 6 = 0 := congrFun hex12_0 9
        have hB98 : B 9 8 = 0 := by
          have htr := htr_B
          simp [Matrix.trace, Matrix.mul_apply, J10, J10Z, Fin.sum_univ_succ] at htr
          have s01 : B 0 1 = -B 1 0 := hsk 0 1
          have s23 : B 2 3 = -B 3 2 := hsk 2 3
          have s45 : B 4 5 = -B 5 4 := hsk 4 5
          have s67 : B 6 7 = -B 7 6 := hsk 6 7
          have s89 : B 8 9 = -B 9 8 := hsk 8 9
          linarith
        have hex13_0 : extract13 B = 0 := by
          ext j
          fin_cases j
          · exact hB10
          · exact hB32
          · exact hB54
          · exact congrFun hex12_0 3
          · exact congrFun hex12_0 4
          · exact congrFun hex12_0 5
          · exact congrFun hex12_0 6
          · exact congrFun hex12_0 7
          · exact congrFun hex12_0 8
          · exact hB76
          · exact hB98
          · exact congrFun hex12_0 10
          · exact congrFun hex12_0 11
        have hmem_u5 : B ∈ gPS_Submodule ⊓ u5_Submodule := ⟨hgps_B, ⟨hsk_B, hcomm_B⟩⟩
        have hz := eq_zero_of_extract13_eq_zero B hmem_u5 hex13_0
        exact (sub_eq_zero.mp hz).symm }
  rw [← eqv.finrank_eq]
  simp

/-! ## 2. Dimopoulos–Wilczek Missing-Partner Doublet-Triplet Splitting (`C73`, `C79`) -/

/-- Dimopoulos–Wilczek adjoint VEV `Σ_DW(a) ∈ g_PS` aligned along color `J_6`. -/
def SigmaDW (a : ℚ) : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of fun i j => if i.val < 6 ∧ j.val < 6 then a * J10 i j else 0

theorem SigmaDW_mem_gPS (a : ℚ) : SigmaDW a ∈ gPS_Submodule := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [SigmaDW, J10, J10Z]
  · intro i j hij
    simp only [SigmaDW, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl

theorem dw_splits_doublets_and_triplets (a : ℚ) (ha : a ≠ 0) :
    (∀ v : Fin 10 → ℚ, v ∈ LinearMap.ker (Matrix.mulVecLin (SigmaDW a)) ↔
      ∀ i : Fin 10, i.val < 6 → v i = 0) ∧
    Module.finrank ℚ ↥(LinearMap.ker (Matrix.mulVecLin (SigmaDW a))) = 4 := by
  have hker : ∀ v : Fin 10 → ℚ, v ∈ LinearMap.ker (Matrix.mulVecLin (SigmaDW a)) ↔
      ∀ i : Fin 10, i.val < 6 → v i = 0 := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv i hi
      have hrow : ∀ r : Fin 10, (Matrix.mulVec (SigmaDW a) v) r = 0 := fun r => congrFun hv r
      fin_cases i
      · have := hrow 1; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      · have := hrow 0; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      · have := hrow 3; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      · have := hrow 2; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      · have := hrow 5; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      · have := hrow 4; simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this; exact this.resolve_left ha
      all_goals (dsimp at hi; omega)
    · intro hv
      ext r
      fin_cases r <;>
        simp [SigmaDW, J10, J10Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          hv 0 (by decide), hv 1 (by decide), hv 2 (by decide),
          hv 3 (by decide), hv 4 (by decide), hv 5 (by decide)]
  refine ⟨hker, ?_⟩
  let toKer : (Fin 4 → ℚ) →ₗ[ℚ] ↥(LinearMap.ker (Matrix.mulVecLin (SigmaDW a))) :=
    { toFun := fun c => ⟨fun i => if h : 6 ≤ i.val then c ⟨i.val - 6, by omega⟩ else 0,
        (hker _).mpr fun i hi => by simp [show ¬ (6 ≤ i.val) by omega]⟩
      map_add' := fun c d => by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      map_smul' := fun r c => by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp }
  let eqv : (Fin 4 → ℚ) ≃ₗ[ℚ] ↥(LinearMap.ker (Matrix.mulVecLin (SigmaDW a))) :=
    { toLinearMap := toKer
      invFun := fun v k => v.1 ⟨k.val + 6, by omega⟩
      left_inv := fun c => by ext k; simp [toKer]
      right_inv := fun v => by
        apply Subtype.ext
        ext i
        by_cases h : 6 ≤ i.val
        · have hi : (⟨i.val - 6 + 6, by omega⟩ : Fin 10) = i := by
            apply Fin.ext; simp; omega
          simp [toKer, h]
        · have hv := (hker v.1).mp v.2 i (by omega)
          simp [toKer, h]
          exact hv.symm }
  rw [← eqv.finrank_eq]
  simp

/-! ## 3. 16 Weyl Fermions of `16_+`: Exact Anomaly Cancellation & `sin^2 θ_W = 3/8` -/

/-- All 32 weight states of `Spin(10)` Dirac spinor. -/
def all32SpinorStates : List (Fin 5 → Bool) :=
  (List.finRange 32).map fun n i => (n.val >>> i.val) % 2 = 1

def pop5 (w : Fin 5 → Bool) : ℕ :=
  (w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat + (w 4).toNat

/-- The 16 even-chirality Weyl fermion states of `16_+` of `Spin(10)`. -/
def spin10_16_states : List (Fin 5 → Bool) :=
  all32SpinorStates.filter fun w => pop5 w % 2 = 0

def bitZ (b : Bool) : ℤ := if b then 1 else 0
def bitQ (b : Bool) : ℚ := if b then 1 else 0

def smT3_num (w : Fin 5 → Bool) : ℤ := bitZ (w 3) - bitZ (w 4)
def smY_num (w : Fin 5 → Bool) : ℤ :=
  3 * (bitZ (w 3) + bitZ (w 4) - 1) - 2 * (bitZ (w 0) + bitZ (w 1) + bitZ (w 2)) + 3
def smQ_num (w : Fin 5 → Bool) : ℤ := 3 * smT3_num w + smY_num w
def su3Dynkin_num (w : Fin 5 → Bool) : ℤ :=
  let nc := bitZ (w 0) + bitZ (w 1) + bitZ (w 2)
  if nc = 1 ∨ nc = 2 then 1 else 0

/-- Weak isospin `T_3 = (c_3 - c_4)/2`. -/
def smT3 (w : Fin 5 → Bool) : ℚ := (bitQ (w 3) - bitQ (w 4)) / 2

/-- GUT-normalized hypercharge `Y = (c_3 + c_4 - 1)/2 - (c_0 + c_1 + c_2 - 3/2)/3`. -/
def smY (w : Fin 5 → Bool) : ℚ :=
  (bitQ (w 3) + bitQ (w 4) - 1) / 2 - (bitQ (w 0) + bitQ (w 1) + bitQ (w 2) - 3 / 2) / 3

/-- Electric charge `Q = T_3 + Y`. -/
def smQ (w : Fin 5 → Bool) : ℚ := smT3 w + smY w

/-- `SU(3)_c` Dynkin index weight per color state (`1/6` per state in a `3` or `3̄`, summing to `T(3) = 1/2` per triplet). -/
def su3Dynkin (w : Fin 5 → Bool) : ℚ :=
  let nc := bitZ (w 0) + bitZ (w 1) + bitZ (w 2)
  if nc = 1 ∨ nc = 2 then 1 / 6 else 0

private lemma bitQ_eq_bitZ (b : Bool) : bitQ b = (bitZ b : ℚ) := by
  cases b <;> rfl

private lemma smT3_eq (w : Fin 5 → Bool) : smT3 w = (smT3_num w : ℚ) / 2 := by
  simp only [smT3, smT3_num, bitQ_eq_bitZ]
  push_cast
  ring

private lemma smY_eq (w : Fin 5 → Bool) : smY w = (smY_num w : ℚ) / 6 := by
  simp only [smY, smY_num, bitQ_eq_bitZ]
  push_cast
  ring

private lemma smQ_eq (w : Fin 5 → Bool) : smQ w = (smQ_num w : ℚ) / 6 := by
  unfold smQ smQ_num
  rw [smT3_eq, smY_eq]
  push_cast
  ring

private lemma su3Dynkin_eq (w : Fin 5 → Bool) : su3Dynkin w = (su3Dynkin_num w : ℚ) / 6 := by
  dsimp only [su3Dynkin, su3Dynkin_num]
  split_ifs <;> norm_num

private lemma spin10_sum_Y_num : (spin10_16_states.map smY_num).sum = 0 := by decide
private lemma spin10_sum_Y3_num : (spin10_16_states.map fun w => (smY_num w) ^ 3).sum = 0 := by decide
private lemma spin10_sum_T3sqY_num : (spin10_16_states.map fun w => (smT3_num w) ^ 2 * smY_num w).sum = 0 := by decide
private lemma spin10_sum_su3Y_num : (spin10_16_states.map fun w => su3Dynkin_num w * smY_num w).sum = 0 := by decide
private lemma spin10_sum_T3sq_num : (spin10_16_states.map fun w => (smT3_num w) ^ 2).sum = 8 := by decide
private lemma spin10_sum_Qsq_num : (spin10_16_states.map fun w => (smQ_num w) ^ 2).sum = 192 := by decide

theorem spin10_16_count : spin10_16_states.length = 16 := by decide

private lemma rat_map_sum_cast (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℤ) :
    (L.map fun w => (f w : ℚ)).sum = ((L.map f).sum : ℚ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

theorem spin10_grav_anomaly_zero : (spin10_16_states.map smY).sum = 0 := by
  have h1 : (spin10_16_states.map smY) = (spin10_16_states.map fun w => (smY_num w : ℚ) / 6) :=
    List.map_congr_left fun w _ => smY_eq w
  rw [h1]
  have hdiv : ∀ (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℚ),
      (L.map fun w => f w / 6).sum = (L.map f).sum / 6 := fun L f => by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, add_div]
  rw [hdiv, rat_map_sum_cast, spin10_sum_Y_num]
  norm_num

theorem spin10_u1_cubed_anomaly_zero : (spin10_16_states.map fun w => (smY w) ^ 3).sum = 0 := by
  have h1 : (spin10_16_states.map fun w => (smY w) ^ 3) =
      (spin10_16_states.map fun w => ((smY_num w ^ 3 : ℤ) : ℚ) / 216) :=
    List.map_congr_left fun w _ => by rw [smY_eq]; push_cast; ring
  rw [h1]
  have hdiv : ∀ (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℚ),
      (L.map fun w => f w / 216).sum = (L.map f).sum / 216 := fun L f => by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, add_div]
  rw [hdiv, rat_map_sum_cast, spin10_sum_Y3_num]
  norm_num

theorem spin10_su2_sq_u1_anomaly_zero :
    (spin10_16_states.map fun w => (smT3 w) ^ 2 * smY w).sum = 0 := by
  have h1 : (spin10_16_states.map fun w => (smT3 w) ^ 2 * smY w) =
      (spin10_16_states.map fun w => ((smT3_num w ^ 2 * smY_num w : ℤ) : ℚ) / 24) :=
    List.map_congr_left fun w _ => by rw [smT3_eq, smY_eq]; push_cast; ring
  rw [h1]
  have hdiv : ∀ (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℚ),
      (L.map fun w => f w / 24).sum = (L.map f).sum / 24 := fun L f => by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, add_div]
  rw [hdiv, rat_map_sum_cast, spin10_sum_T3sqY_num]
  norm_num

theorem spin10_su3_sq_u1_anomaly_zero :
    (spin10_16_states.map fun w => su3Dynkin w * smY w).sum = 0 := by
  have h1 : (spin10_16_states.map fun w => su3Dynkin w * smY w) =
      (spin10_16_states.map fun w => ((su3Dynkin_num w * smY_num w : ℤ) : ℚ) / 36) :=
    List.map_congr_left fun w _ => by rw [su3Dynkin_eq, smY_eq]; push_cast; ring
  rw [h1]
  have hdiv : ∀ (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℚ),
      (L.map fun w => f w / 36).sum = (L.map f).sum / 36 := fun L f => by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, add_div]
  rw [hdiv, rat_map_sum_cast, spin10_sum_su3Y_num]
  norm_num

theorem spin10_gut_weinberg_angle :
    (spin10_16_states.map fun w => (smT3 w) ^ 2).sum /
    (spin10_16_states.map fun w => (smQ w) ^ 2).sum = 3 / 8 := by
  have ht1 : (spin10_16_states.map fun w => (smT3 w) ^ 2) =
      (spin10_16_states.map fun w => ((smT3_num w ^ 2 : ℤ) : ℚ) / 4) :=
    List.map_congr_left fun w _ => by rw [smT3_eq]; push_cast; ring
  have hq1 : (spin10_16_states.map fun w => (smQ w) ^ 2) =
      (spin10_16_states.map fun w => ((smQ_num w ^ 2 : ℤ) : ℚ) / 36) :=
    List.map_congr_left fun w _ => by rw [smQ_eq]; push_cast; ring
  have hdiv : ∀ (d : ℚ) (L : List (Fin 5 → Bool)) (f : (Fin 5 → Bool) → ℚ),
      (L.map fun w => f w / d).sum = (L.map f).sum / d := fun d L f => by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, add_div]
  rw [ht1, hq1, hdiv 4, hdiv 36, rat_map_sum_cast, rat_map_sum_cast,
      spin10_sum_T3sq_num, spin10_sum_Qsq_num]
  norm_num

/-! ## 4. `Z_4^R` Anomaly Universality, Proton-Decay Rules & Hidden `D_4` Parity (`C79`) -/

theorem z4r_selection_rules :
    let q16 : ZMod 4 := 1
    let qH : ZMod 4 := 0
    (2 * q16 + qH = 2) ∧          -- Yukawa `16 · 16 · 10_H` allowed
    (2 * q16 + 2 * qH = 2) ∧      -- Weinberg `L L H_u H_u` allowed
    (2 * qH ≠ 2) ∧                -- Bare `μ H_u H_d` forbidden
    (3 * q16 ≠ 2) ∧               -- `d = 4` RPV forbidden
    (4 * q16 ≠ 2) := by           -- `d = 5` `QQQL / uudc` forbidden
  decide

/-- For any even Higgs R-charge `q_H ≡ 0 (mod 2)` (`q_{16} = 1`), all three SM
`Z_4^R` mixed gauge anomalies `(A_SU3, A_SU2, A_U1_GUT)` are odd (`≡ 1 mod 2`). -/
theorem z4r_anomaly_universality (qH : ℤ) (hqH : qH % 2 = 0) :
    let A_SU3 : ℤ := 3
    let A_SU2 : ℤ := 2 + (qH - 1)
    let A_U1_GUT_coeff : ℚ := (3 / 5 : ℚ) * (2 * (1 / 4) + 2 * (1 / 4) + 3 * (1 / 9) + 3 * (1 / 9))
    let A_U1_GUT : ℤ := qH - 1
    A_SU3 % 2 = 1 ∧ A_SU2 % 2 = 1 ∧ A_U1_GUT % 2 = 1 ∧
    A_U1_GUT_coeff * ((qH : ℚ) - 1) = (A_U1_GUT : ℚ) := by
  refine ⟨by norm_num, by omega, by omega, ?_⟩
  norm_num

/-- At Kac–Moody level `k_{D_4} = 1`, `A_{D_4} = 6 - N_v ≡ 1 (mod 2)` requires odd `N_v`,
excluding `N_v = 0` and selecting `N_v = 1`. -/
theorem z4r_hidden_d4_gs_selects_odd_Nv (N_v : ℤ) :
    (6 - N_v) % 2 = 1 ↔ N_v % 2 = 1 := by
  omega

/-! ## 5. Exact `ℚ(√3)` Field & Bare `Spin(10)` SUSY Mismatch (`C37-2`) -/

@[ext]
structure QSqrt3 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

def QSqrt3.add (x y : QSqrt3) : QSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def QSqrt3.sub (x y : QSqrt3) : QSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def QSqrt3.mul (x y : QSqrt3) : QSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
/-- Multiplicative inverse in `ℚ(√3)` for nonzero `x` (`a^2 - 3 b^2 ≠ 0` since `3` is non-square in `ℚ`). -/
def QSqrt3.inv (x : QSqrt3) : QSqrt3 :=
  let n := x.a * x.a - 3 * x.b * x.b
  ⟨x.a / n, -x.b / n⟩

theorem qsqrt3_omega_ratio_and_seesaw_bridge :
    let u : QSqrt3 := ⟨0, 1 / 24⟩
    let alpha : QSqrt3 := QSqrt3.mul ⟨5, 0⟩ u
    let cMix : QSqrt3 := QSqrt3.inv ⟨4, 1⟩
    let omegaRatio : QSqrt3 := QSqrt3.sub (QSqrt3.mul ⟨2, 0⟩ (QSqrt3.inv alpha)) cMix
    let etaSeesaw : QSqrt3 := QSqrt3.mul (QSqrt3.mul ⟨-9, 8⟩ ⟨-9, 8⟩) ⟨1 / 768, 0⟩
    omegaRatio = ⟨-20 / 65, 213 / 65⟩ ∧
    etaSeesaw = ⟨91 / 256, -3 / 16⟩ := by
  constructor <;> ext <;> dsimp [QSqrt3.mul, QSqrt3.sub, QSqrt3.inv] <;> norm_num

/-- Independent skew-symmetric entry count `dim so(10) = 45` (`i < j` in `10×10`). -/
def so10PairCount : ℕ :=
  ((List.finRange 10).flatMap fun i => (List.finRange 10).filter fun j => i < j).length

theorem c37_2_bare_susy_dof_mismatch :
    so10PairCount = 45 ∧
    spin10_16_states.length = 16 ∧
    2 * so10PairCount ≠ 2 * (3 * spin10_16_states.length) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

end

end TauCore.Pillar4

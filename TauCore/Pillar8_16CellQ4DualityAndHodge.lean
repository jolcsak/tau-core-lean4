module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

/-!
# Pillar 8: Exact 4D `16-cell ↔ Q_4` Cochain Duality, MacWilliams Expansion, and Kramers–Wannier Identity (`C97`, `C101`)

This module formalizes the exact 4D combinatorial Hodge and dual-lattice framework of `su2-4d-d4-lattice-ym`:

1. **Exact `16-cell ↔ Q_4` Cochain Complex over `𝔽_2` (`8, 24, 32, 16`)**:
   - Coboundary/boundary operators `d1_16cell (24×8)`, `d2_16cell (32×24)`, `d3_16cell (16×32)`,
     and dual hypercube graph incidence `dQ4 (32×16)` satisfying `d2 * d1 = 0` and `d3 * d2 = 0`.
   - Exact vanishing cohomology `H^1(16-cell; 𝔽_2) = 0`: `d2 u = 0 ↔ ∃ v, d1 v = u`.
   - Exact Hodge-dual complement `ker(d2ᵀ) = im(dQ4)` via constructive `2`-to-`1` tree-path
     bijection `{w : Fin 32 → ZMod 2 // d2ᵀ w = 0} × Bool ≃ (Fin 16 → ZMod 2)`.
2. **General `𝔽_2^m` MacWilliams / High-Temperature Duality & Exact `16-cell ↔ Q_4` Partition Function (`∀ K : ℝ`)**:
   - For ANY `G : Matrix (Fin m) (Fin k) (ZMod 2)` and ANY `K : ℝ`:
     `∑ x, ∏ p, exp(K * z2Sign (G x)_p) = 2^k * (cosh K)^m * ∑_{w ∈ ker(Gᵀ)} (tanh K)^(wt w)`.
   - Instantiated to the exact `16-cell` `Z_2` gauge ↔ `Q_4` Ising partition duality for ALL `K : ℝ`.
3. **Dirac-String Path Invariance & Kramers–Wannier Hyperbolic Identities**:
   - Explicit antipodal paths `diracPathA, diracPathB` on `Q_4` share endpoints `d3(pathA) = d3(pathB)`
     and differ by an exact `16-cell` coboundary `d2 diracDeltaU = diracPathA + diracPathB`, preserving
     defect partition sums for ALL `K : ℝ`.
   - Exact Kramers–Wannier duality `exp(-2 K*) = tanh K` implies `sinh(2 K) * sinh(2 K*) = 1`
     and `tanh K* = exp(-2 K)`.
-/

namespace TauCore.Pillar8

public section

/-! ## 1. Exact Sparse `16-cell` and `Q_4` Incidence Operators over `ZMod 2` -/

private def e16Pairs : Vector (Fin 8 × Fin 8) 24 := #v[
  (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)
]

private def d2Lists : Vector (List (Fin 24)) 32 := #v[
  [0, 2, 12], [0, 3, 13], [0, 4, 14], [0, 5, 15], [1, 2, 16], [1, 3, 17], [1, 4, 18], [1, 5, 19], [2, 4, 20], [2, 5, 21], [3, 4, 22], [3, 5, 23], [6, 8, 12], [6, 9, 13], [6, 10, 14], [6, 11, 15], [7, 8, 16], [7, 9, 17], [7, 10, 18], [7, 11, 19], [8, 10, 20], [8, 11, 21], [9, 10, 22], [9, 11, 23], [12, 14, 20], [12, 15, 21], [13, 14, 22], [13, 15, 23], [16, 18, 20], [16, 19, 21], [17, 18, 22], [17, 19, 23]
]

private def d2TLists : Vector (List (Fin 32)) 24 := #v[
  [0, 1, 2, 3], [4, 5, 6, 7], [0, 4, 8, 9], [1, 5, 10, 11], [2, 6, 8, 10], [3, 7, 9, 11], [12, 13, 14, 15], [16, 17, 18, 19], [12, 16, 20, 21], [13, 17, 22, 23], [14, 18, 20, 22], [15, 19, 21, 23], [0, 12, 24, 25], [1, 13, 26, 27], [2, 14, 24, 26], [3, 15, 25, 27], [4, 16, 28, 29], [5, 17, 30, 31], [6, 18, 28, 30], [7, 19, 29, 31], [8, 20, 24, 28], [9, 21, 25, 29], [10, 22, 26, 30], [11, 23, 27, 31]
]

private def q4Pairs : Vector (Fin 16 × Fin 16) 32 := #v[
  (0, 1), (2, 3), (0, 2), (1, 3), (4, 5), (6, 7), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7), (8, 9), (10, 11), (8, 10), (9, 11), (12, 13), (14, 15), (12, 14), (13, 15), (8, 12), (9, 13), (10, 14), (11, 15), (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)
]

private def d3Lists : Vector (List (Fin 32)) 16 := #v[
  [0, 2, 8, 24], [0, 3, 9, 25], [1, 2, 10, 26], [1, 3, 11, 27], [4, 6, 8, 28], [4, 7, 9, 29], [5, 6, 10, 30], [5, 7, 11, 31], [12, 14, 20, 24], [12, 15, 21, 25], [13, 14, 22, 26], [13, 15, 23, 27], [16, 18, 20, 28], [16, 19, 21, 29], [17, 18, 22, 30], [17, 19, 23, 31]
]

private def l1Lists : Vector (List (Fin 24)) 8 := #v[
  [], [0, 6], [0], [1], [2], [3], [4], [5]
]

private def k1Lists : Vector (List (Fin 32)) 24 := #v[
  [], [], [], [], [], [], [], [0, 4, 12, 16], [0, 12], [1, 13], [2, 14], [3, 15], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11]
]

private def lqLists : Vector (List (Fin 32)) 16 := #v[
  [], [0], [2], [1, 2], [8], [4, 8], [6, 8], [5, 6, 8], [24], [12, 24], [14, 24], [13, 14, 24], [20, 24], [16, 20, 24], [18, 20, 24], [17, 18, 20, 24]
]

private def sLists : Vector (List (Fin 24)) 32 := #v[
  [], [], [], [0], [], [], [], [1], [], [2], [4], [3, 4], [], [], [], [6], [], [], [], [7], [], [8], [10], [9, 10], [], [12], [14], [13, 14], [20], [16, 20], [18, 20], [17, 18, 20]
]

/-- `16-cell` `0`-cochain to `1`-cochain incidence `d_1 : (Fin 8 → ZMod 2) → (Fin 24 → ZMod 2)`. -/
def d1_16cell : Matrix (Fin 24) (Fin 8) (ZMod 2) :=
  Matrix.of fun e v => let p := e16Pairs[e.val]; if v = p.1 ∨ v = p.2 then 1 else 0

/-- `16-cell` `1`-cochain to `2`-cochain coboundary `d_2 : (Fin 24 → ZMod 2) → (Fin 32 → ZMod 2)`. -/
def d2_16cell : Matrix (Fin 32) (Fin 24) (ZMod 2) :=
  Matrix.of fun p e => if e ∈ d2Lists[p.val] then 1 else 0

/-- `16-cell` `2`-chain to `3`-chain boundary `d_3 : (Fin 32 → ZMod 2) → (Fin 16 → ZMod 2)`. -/
def d3_16cell : Matrix (Fin 16) (Fin 32) (ZMod 2) :=
  Matrix.of fun t p => let q := q4Pairs[p.val]; if t = q.1 ∨ t = q.2 then 1 else 0

/-- Dual hypercube `Q_4` incidence matrix `d_Q4 = d_3ᵀ : (Fin 16 → ZMod 2) → (Fin 32 → ZMod 2)`. -/
def dQ4 : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  d3_16cell.transpose

/-- Spanning-tree potential map `L_1 : (Fin 24 → ZMod 2) → (Fin 8 → ZMod 2)` on `16-cell`. -/
private def treeL1 : Matrix (Fin 8) (Fin 24) (ZMod 2) :=
  Matrix.of fun v e => if e ∈ l1Lists[v.val] then 1 else 0

/-- Sparse homotopy `K_1 : (Fin 32 → ZMod 2) → (Fin 24 → ZMod 2)` for `H^1 = 0`. -/
private def homotopyK1 : Matrix (Fin 24) (Fin 32) (ZMod 2) :=
  Matrix.of fun e p => if p ∈ k1Lists[e.val] then 1 else 0

/-- Dual `Q_4` spanning-tree potential map `L_Q : (Fin 32 → ZMod 2) → (Fin 16 → ZMod 2)`. -/
private def treeLQ : Matrix (Fin 16) (Fin 32) (ZMod 2) :=
  Matrix.of fun v p => if p ∈ lqLists[v.val] then 1 else 0

/-- Sparse cycle-filling homotopy `S : (Fin 24 → ZMod 2) → (Fin 32 → ZMod 2)` for `ker(d2ᵀ) = im(dQ4)`. -/
private def homotopyS : Matrix (Fin 32) (Fin 24) (ZMod 2) :=
  Matrix.of fun p e => if e ∈ sLists[p.val] then 1 else 0

/-! ### Sparse Matrix-Vector & Double-Sum Helpers -/

private lemma sparse_sum_nodup {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) (x : Fin n → ZMod 2) :
    (∑ j : Fin n, (if j ∈ L then (1 : ZMod 2) else 0) * x j) = (L.map x).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have hnd' : as.Nodup := (List.nodup_cons.mp hnd).2
      have hsplit : ∀ j : Fin n,
          (if j ∈ a :: as then (1 : ZMod 2) else 0) * x j =
            (if j = a then x a else 0) + (if j ∈ as then (1 : ZMod 2) else 0) * x j := by
        intro j
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        List.map_cons, List.sum_cons, ih hnd']

private lemma pair_sum_ne {n : ℕ} (p₁ p₂ : Fin n) (hne : p₁ ≠ p₂) (x : Fin n → ZMod 2) :
    (∑ j : Fin n, (if j = p₁ ∨ j = p₂ then (1 : ZMod 2) else 0) * x j) = x p₁ + x p₂ := by
  have hsplit : ∀ j : Fin n,
      (if j = p₁ ∨ j = p₂ then (1 : ZMod 2) else 0) * x j =
        (if j = p₁ then x p₁ else 0) + (if j = p₂ then x p₂ else 0) := by
    intro j
    by_cases h1 : j = p₁
    · subst h1; simp [hne]
    · by_cases h2 : j = p₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sparse_double_sum {α : Type} {m : ℕ}
    (L : List α) (M : α → List (Fin m)) (hnd : ∀ a, (M a).Nodup) (w : Fin m → ZMod 2) :
    (L.map fun a => ((M a).map w).sum).sum =
      ∑ k : Fin m, (L.map fun a => if k ∈ M a then (1 : ZMod 2) else 0).sum * w k := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← sparse_sum_nodup (M a) (hnd a) w, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

private lemma d2_nodup : ∀ p : Fin 32, d2Lists[p.val].Nodup := by decide
private lemma d2T_nodup : ∀ e : Fin 24, d2TLists[e.val].Nodup := by decide
private lemma d3_nodup : ∀ t : Fin 16, d3Lists[t.val].Nodup := by decide
private lemma l1_nodup : ∀ v : Fin 8, l1Lists[v.val].Nodup := by decide
private lemma k1_nodup : ∀ e : Fin 24, k1Lists[e.val].Nodup := by decide
private lemma lq_nodup : ∀ v : Fin 16, lqLists[v.val].Nodup := by decide
private lemma s_nodup : ∀ p : Fin 32, sLists[p.val].Nodup := by decide
private lemma e16_ne : ∀ e : Fin 24, e16Pairs[e.val].1 ≠ e16Pairs[e.val].2 := by decide
private lemma q4_ne : ∀ p : Fin 32, q4Pairs[p.val].1 ≠ q4Pairs[p.val].2 := by decide

private lemma d2_transpose_equiv :
    ∀ p : Fin 32, ∀ e : Fin 24, e ∈ d2Lists[p.val] ↔ p ∈ d2TLists[e.val] := by decide

private lemma d3_list_equiv :
    ∀ t : Fin 16, ∀ p : Fin 32, p ∈ d3Lists[t.val] ↔ t = q4Pairs[p.val].1 ∨ t = q4Pairs[p.val].2 := by
  decide

private lemma d1_mulVec_eq (v : Fin 8 → ZMod 2) (e : Fin 24) :
    d1_16cell.mulVec v e = v e16Pairs[e.val].1 + v e16Pairs[e.val].2 := by
  simpa [d1_16cell, Matrix.mulVec, dotProduct] using
    pair_sum_ne e16Pairs[e.val].1 e16Pairs[e.val].2 (e16_ne e) v

private lemma d2_mulVec_eq (u : Fin 24 → ZMod 2) (p : Fin 32) :
    d2_16cell.mulVec u p = (d2Lists[p.val].map u).sum := by
  simpa [d2_16cell, Matrix.mulVec, dotProduct] using
    sparse_sum_nodup d2Lists[p.val] (d2_nodup p) u

private lemma d2T_mulVec_eq (w : Fin 32 → ZMod 2) (e : Fin 24) :
    d2_16cell.transpose.mulVec w e = (d2TLists[e.val].map w).sum := by
  have hfn : ∀ p : Fin 32, d2_16cell.transpose e p = if p ∈ d2TLists[e.val] then 1 else 0 := by
    intro p
    simp [d2_16cell, d2_transpose_equiv p e]
  simp only [Matrix.mulVec, dotProduct, hfn]
  exact sparse_sum_nodup d2TLists[e.val] (d2T_nodup e) w

private lemma d3_mulVec_eq (w : Fin 32 → ZMod 2) (t : Fin 16) :
    d3_16cell.mulVec w t = (d3Lists[t.val].map w).sum := by
  have hfn : ∀ p : Fin 32, d3_16cell t p = if p ∈ d3Lists[t.val] then 1 else 0 := by
    intro p
    simp [d3_16cell, d3_list_equiv t p]
  simp only [Matrix.mulVec, dotProduct, hfn]
  exact sparse_sum_nodup d3Lists[t.val] (d3_nodup t) w

private lemma dQ4_mulVec_eq (σ : Fin 16 → ZMod 2) (p : Fin 32) :
    dQ4.mulVec σ p = σ q4Pairs[p.val].1 + σ q4Pairs[p.val].2 := by
  simpa [dQ4, d3_16cell, Matrix.mulVec, dotProduct] using
    pair_sum_ne q4Pairs[p.val].1 q4Pairs[p.val].2 (q4_ne p) σ

private lemma treeL1_mulVec_eq (u : Fin 24 → ZMod 2) (v : Fin 8) :
    treeL1.mulVec u v = (l1Lists[v.val].map u).sum := by
  simpa [treeL1, Matrix.mulVec, dotProduct] using
    sparse_sum_nodup l1Lists[v.val] (l1_nodup v) u

private lemma homotopyK1_mulVec_eq (y : Fin 32 → ZMod 2) (e : Fin 24) :
    homotopyK1.mulVec y e = (k1Lists[e.val].map y).sum := by
  simpa [homotopyK1, Matrix.mulVec, dotProduct] using
    sparse_sum_nodup k1Lists[e.val] (k1_nodup e) y

private lemma treeLQ_mulVec_eq (w : Fin 32 → ZMod 2) (v : Fin 16) :
    treeLQ.mulVec w v = (lqLists[v.val].map w).sum := by
  simpa [treeLQ, Matrix.mulVec, dotProduct] using
    sparse_sum_nodup lqLists[v.val] (lq_nodup v) w

private lemma homotopyS_mulVec_eq (y : Fin 24 → ZMod 2) (p : Fin 32) :
    homotopyS.mulVec y p = (sLists[p.val].map y).sum := by
  simpa [homotopyS, Matrix.mulVec, dotProduct] using
    sparse_sum_nodup sLists[p.val] (s_nodup p) y

/-! ### `ZMod 2` Chain Identities & Constructive Hodge Complement -/

private lemma d2_d1_sparse :
    ∀ p : Fin 32, ∀ v : Fin 8,
      (d2Lists[p.val].map fun e =>
        let pr := e16Pairs[e.val]; if v = pr.1 ∨ v = pr.2 then (1 : ZMod 2) else 0).sum = 0 := by
  decide

private lemma d3_d2_sparse :
    ∀ t : Fin 16, ∀ e : Fin 24,
      (d3Lists[t.val].map fun p => if e ∈ d2Lists[p.val] then (1 : ZMod 2) else 0).sum = 0 := by
  decide

theorem cell16_cochain_nilpotency :
    d2_16cell * d1_16cell = 0 ∧ d3_16cell * d2_16cell = 0 := by
  constructor
  · ext p v
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hsp : (∑ e : Fin 24, d2_16cell p e * d1_16cell e v) =
        d2_16cell.mulVec (fun e => d1_16cell e v) p := rfl
    rw [hsp, d2_mulVec_eq]
    simpa [d1_16cell] using d2_d1_sparse p v
  · ext t e
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have hsp : (∑ p : Fin 32, d3_16cell t p * d2_16cell p e) =
        d3_16cell.mulVec (fun p => d2_16cell p e) t := rfl
    rw [hsp, d3_mulVec_eq]
    simpa [d2_16cell] using d3_d2_sparse t e

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by
  decide

private lemma k1_d2_coeff :
    ∀ e k : Fin 24,
      (k1Lists[e.val].map fun p => if k ∈ d2Lists[p.val] then (1 : ZMod 2) else 0).sum =
        (if e = k then (1 : ZMod 2) else 0) +
        (let pr := e16Pairs[e.val]
         (if k ∈ l1Lists[pr.1.val] then (1 : ZMod 2) else 0) +
         (if k ∈ l1Lists[pr.2.val] then (1 : ZMod 2) else 0)) := by
  decide

private lemma k1_d2_homotopy (u : Fin 24 → ZMod 2) :
    homotopyK1.mulVec (d2_16cell.mulVec u) = u + d1_16cell.mulVec (treeL1.mulVec u) := by
  ext e
  rw [homotopyK1_mulVec_eq, funext (d2_mulVec_eq u)]
  rw [sparse_double_sum k1Lists[e.val] (fun p => d2Lists[p.val]) d2_nodup u]
  simp_rw [k1_d2_coeff e]
  simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply, d1_mulVec_eq, treeL1_mulVec_eq]
  have h0 : (∑ k : Fin 24, (if e = k then (1 : ZMod 2) else 0) * u k) = u e := by
    have h1 : ∀ k : Fin 24, (if e = k then (1 : ZMod 2) else 0) * u k = if k = e then u e else 0 := by
      intro k; by_cases h : k = e
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h0, sparse_sum_nodup l1Lists[e16Pairs[e.val].1.val] (l1_nodup _),
      sparse_sum_nodup l1Lists[e16Pairs[e.val].2.val] (l1_nodup _)]

theorem cell16_h1_trivial :
    ∀ u : Fin 24 → ZMod 2,
      d2_16cell.mulVec u = 0 ↔ ∃ v : Fin 8 → ZMod 2, d1_16cell.mulVec v = u := by
  intro u
  constructor
  · intro hu
    refine ⟨treeL1.mulVec u, ?_⟩
    have hh := k1_d2_homotopy u
    rw [hu, Matrix.mulVec_zero] at hh
    ext e
    have he := congrFun hh e
    simp only [Pi.zero_apply, Pi.add_apply] at he
    calc d1_16cell.mulVec (treeL1.mulVec u) e
        = (u e + u e) + d1_16cell.mulVec (treeL1.mulVec u) e := by rw [zmod2_add_self, zero_add]
      _ = u e + (u e + d1_16cell.mulVec (treeL1.mulVec u) e) := by ring
      _ = u e + 0 := by rw [← he]
      _ = u e := by ring
  · rintro ⟨v, rfl⟩
    rw [Matrix.mulVec_mulVec, cell16_cochain_nilpotency.1, Matrix.zero_mulVec]

private lemma s_d2T_coeff :
    ∀ p w : Fin 32,
      (sLists[p.val].map fun e => if w ∈ d2TLists[e.val] then (1 : ZMod 2) else 0).sum =
        (if p = w then (1 : ZMod 2) else 0) +
        (let pr := q4Pairs[p.val]
         (if w ∈ lqLists[pr.1.val] then (1 : ZMod 2) else 0) +
         (if w ∈ lqLists[pr.2.val] then (1 : ZMod 2) else 0)) := by
  decide

private lemma s_d2T_homotopy (w : Fin 32 → ZMod 2) :
    homotopyS.mulVec (d2_16cell.transpose.mulVec w) = w + dQ4.mulVec (treeLQ.mulVec w) := by
  ext p
  rw [homotopyS_mulVec_eq, funext (d2T_mulVec_eq w)]
  rw [sparse_double_sum sLists[p.val] (fun e => d2TLists[e.val]) d2T_nodup w]
  simp_rw [s_d2T_coeff p]
  simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply, dQ4_mulVec_eq, treeLQ_mulVec_eq]
  have h0 : (∑ k : Fin 32, (if p = k then (1 : ZMod 2) else 0) * w k) = w p := by
    have h1 : ∀ k : Fin 32, (if p = k then (1 : ZMod 2) else 0) * w k = if k = p then w p else 0 := by
      intro k; by_cases h : k = p
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h0, sparse_sum_nodup lqLists[q4Pairs[p.val].1.val] (lq_nodup _),
      sparse_sum_nodup lqLists[q4Pairs[p.val].2.val] (lq_nodup _)]

private lemma d2T_dQ4_zero :
    d2_16cell.transpose * dQ4 = 0 := by
  have hT : (d3_16cell * d2_16cell).transpose = 0 := by
    rw [cell16_cochain_nilpotency.2, Matrix.transpose_zero]
  simpa [dQ4, Matrix.transpose_mul] using hT

private lemma dQ4_const_zero (c : ZMod 2) :
    dQ4.mulVec (fun _ => c) = 0 := by
  ext p
  rw [dQ4_mulVec_eq, zmod2_add_self]
  rfl

private lemma lq_dQ4_coeff :
    ∀ v u : Fin 16,
      (lqLists[v.val].map fun p =>
        let pr := q4Pairs[p.val]; if u = pr.1 ∨ u = pr.2 then (1 : ZMod 2) else 0).sum =
        (if u = v then (1 : ZMod 2) else 0) + (if u = 0 then (1 : ZMod 2) else 0) := by
  decide

private lemma lq_root_empty : lqLists[0] = [] := by decide

private lemma treeLQ_dQ4 (σ : Fin 16 → ZMod 2) (v : Fin 16) :
    treeLQ.mulVec (dQ4.mulVec σ) v = σ v + σ 0 := by
  rw [treeLQ_mulVec_eq, funext (dQ4_mulVec_eq σ)]
  have hpt : (lqLists[v.val].map fun p => σ q4Pairs[p.val].1 + σ q4Pairs[p.val].2).sum =
      ∑ u : Fin 16, (lqLists[v.val].map fun p =>
        let pr := q4Pairs[p.val]; if u = pr.1 ∨ u = pr.2 then (1 : ZMod 2) else 0).sum * σ u := by
    induction lqLists[v.val] with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [← pair_sum_ne q4Pairs[p.val].1 q4Pairs[p.val].2 (q4_ne p) σ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
  rw [hpt]
  simp_rw [lq_dQ4_coeff v, add_mul, Finset.sum_add_distrib]
  have hv : (∑ u : Fin 16, (if u = v then (1 : ZMod 2) else 0) * σ u) = σ v := by
    have h1 : ∀ u : Fin 16, (if u = v then (1 : ZMod 2) else 0) * σ u = if u = v then σ v else 0 := by
      intro u; by_cases h : u = v <;> simp [h]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h0 : (∑ u : Fin 16, (if u = 0 then (1 : ZMod 2) else 0) * σ u) = σ 0 := by
    have h1 : ∀ u : Fin 16, (if u = 0 then (1 : ZMod 2) else 0) * σ u = if u = 0 then σ 0 else 0 := by
      intro u; by_cases h : u = 0 <;> simp [h]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hv, h0]

private lemma treeLQ_root_zero (w : Fin 32 → ZMod 2) :
    treeLQ.mulVec w 0 = 0 := by
  rw [treeLQ_mulVec_eq]
  change (lqLists[0].map w).sum = 0
  rw [lq_root_empty]
  simp

theorem cell16_q4_kernel_eq_im :
    ∀ w : Fin 32 → ZMod 2,
      d2_16cell.transpose.mulVec w = 0 ↔ ∃ σ : Fin 16 → ZMod 2, dQ4.mulVec σ = w := by
  intro w
  constructor
  · intro hw
    refine ⟨treeLQ.mulVec w, ?_⟩
    have hh := s_d2T_homotopy w
    rw [hw, Matrix.mulVec_zero] at hh
    ext p
    have hp := congrFun hh p
    simp only [Pi.zero_apply, Pi.add_apply] at hp
    calc dQ4.mulVec (treeLQ.mulVec w) p
        = (w p + w p) + dQ4.mulVec (treeLQ.mulVec w) p := by rw [zmod2_add_self, zero_add]
      _ = w p + (w p + dQ4.mulVec (treeLQ.mulVec w) p) := by ring
      _ = w p + 0 := by rw [← hp]
      _ = w p := by ring
  · rintro ⟨σ, rfl⟩
    rw [Matrix.mulVec_mulVec, d2T_dQ4_zero, Matrix.zero_mulVec]

/-- Explicit `2`-to-`1` equivalence `{w // d2ᵀ w = 0} × Bool ≃ (Fin 16 → ZMod 2)`. -/
def cell16KernelEquiv :
    {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0} × Bool ≃ (Fin 16 → ZMod 2) where
  toFun
    | (⟨w, _⟩, false) => treeLQ.mulVec w
    | (⟨w, _⟩, true)  => treeLQ.mulVec w + fun _ => 1
  invFun σ :=
    (⟨dQ4.mulVec σ, (cell16_q4_kernel_eq_im _).mpr ⟨σ, rfl⟩⟩, decide (σ 0 = 1))
  left_inv := by
    rintro ⟨⟨w, hw⟩, b⟩
    have hw_eq : dQ4.mulVec (treeLQ.mulVec w) = w := by
      have hh := s_d2T_homotopy w
      rw [hw, Matrix.mulVec_zero] at hh
      ext p
      have hp := congrFun hh p
      simp only [Pi.zero_apply, Pi.add_apply] at hp
      calc dQ4.mulVec (treeLQ.mulVec w) p
          = (w p + w p) + dQ4.mulVec (treeLQ.mulVec w) p := by rw [zmod2_add_self, zero_add]
        _ = w p + (w p + dQ4.mulVec (treeLQ.mulVec w) p) := by ring
        _ = w p + 0 := by rw [← hp]
        _ = w p := by ring
    cases b
    · have h0 : dQ4.mulVec (treeLQ.mulVec w) 0 = w 0 := congrFun hw_eq 0
      simp [treeLQ_root_zero, hw_eq]
    · have hroot : (treeLQ.mulVec w + fun _ : Fin 16 => (1 : ZMod 2)) 0 = 1 := by
        simp [treeLQ_root_zero]
      have hdq : dQ4.mulVec (treeLQ.mulVec w + fun _ : Fin 16 => (1 : ZMod 2)) = w := by
        rw [Matrix.mulVec_add, dQ4_const_zero, add_zero, hw_eq]
      simp [hroot, hdq]
  right_inv := by
    intro σ
    rcases zmod2_eq_zero_or_one (σ 0) with h0 | h1
    · ext v
      simp [h0, treeLQ_dQ4]
    · ext v
      simp only [h1, decide_true, Pi.add_apply, treeLQ_dQ4]
      calc (σ v + 1) + 1 = σ v + (1 + 1) := by ring
        _ = σ v + 0 := by rw [zmod2_add_self]
        _ = σ v := by ring

private lemma cell16KernelEquiv_false
    (w : {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0}) :
    cell16KernelEquiv (w, false) = treeLQ.mulVec w.1 := by
  rcases w with ⟨w, hw⟩; rfl

private lemma cell16KernelEquiv_true
    (w : {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0}) :
    cell16KernelEquiv (w, true) = treeLQ.mulVec w.1 + fun _ => 1 := by
  rcases w with ⟨w, hw⟩; rfl

theorem cell16_q4_sum_over_kernel (f : (Fin 32 → ZMod 2) → ℝ) :
    (∑ σ : Fin 16 → ZMod 2, f (dQ4.mulVec σ)) =
      2 * ∑ w : {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0}, f w.1 := by
  have heq := Fintype.sum_equiv cell16KernelEquiv
    (fun x => f (dQ4.mulVec (cell16KernelEquiv x)))
    (fun σ => f (dQ4.mulVec σ))
    (fun _ => rfl)
  rw [← heq, Fintype.sum_prod_type]
  have hterm : ∀ w : {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0},
      (∑ b : Bool, f (dQ4.mulVec (cell16KernelEquiv (w, b)))) = 2 * f w.1 := by
    intro w
    have hw_eq : dQ4.mulVec (treeLQ.mulVec w.1) = w.1 := by
      have hh := s_d2T_homotopy w.1
      rw [w.2, Matrix.mulVec_zero] at hh
      ext p
      have hp := congrFun hh p
      simp only [Pi.zero_apply, Pi.add_apply] at hp
      calc dQ4.mulVec (treeLQ.mulVec w.1) p
          = (w.1 p + w.1 p) + dQ4.mulVec (treeLQ.mulVec w.1) p := by rw [zmod2_add_self, zero_add]
        _ = w.1 p + (w.1 p + dQ4.mulVec (treeLQ.mulVec w.1) p) := by ring
        _ = w.1 p + 0 := by rw [← hp]
        _ = w.1 p := by ring
    rw [Fintype.sum_bool, cell16KernelEquiv_true, cell16KernelEquiv_false,
      Matrix.mulVec_add, dQ4_const_zero, add_zero, hw_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-! ## 2. General `𝔽_2^m` MacWilliams High-Temperature Expansion & `16-cell ↔ Q_4` Duality -/

/-- Spin map `ZMod 2 → {+1, -1} ⊂ ℝ`. -/
def z2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Hamming weight `|{i | w i ≠ 0}|` of a binary vector. -/
def hammingWt {m : ℕ} (w : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => w i ≠ 0).card

private lemma z2Sign_zero : z2Sign 0 = 1 := by simp [z2Sign]
private lemma z2Sign_one : z2Sign 1 = -1 := by simp [z2Sign]

private lemma z2Sign_add (a b : ZMod 2) :
    z2Sign (a + b) = z2Sign a * z2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [z2Sign]
  · simp [z2Sign]
  · simp [z2Sign]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [z2Sign, h11]

private lemma z2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    z2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, z2Sign (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [z2Sign_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, z2Sign_add, ih]

private lemma exp_mul_z2Sign (K : ℝ) (b : ZMod 2) :
    Real.exp (K * z2Sign b) = z2Sign b * Real.sinh K + Real.cosh K := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [z2Sign_zero, mul_one, one_mul, Real.sinh_add_cosh]
  · rw [z2Sign_one, mul_neg_one, neg_one_mul, ← Real.cosh_sub_sinh K]
    ring

theorem z2_character_orthogonality {k : ℕ} (u : Fin k → ZMod 2) :
    (∑ x : Fin k → ZMod 2, z2Sign (∑ i : Fin k, u i * x i)) =
      if u = 0 then (2 ^ k : ℝ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, z2Sign_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
      ite_true]
    norm_num
  · simp only [hu, ite_false]
    have hex : ∃ i₀ : Fin k, u i₀ = 1 := by
      by_contra hnone
      push Not at hnone
      apply hu
      ext i
      rcases zmod2_eq_zero_or_one (u i) with hi0 | hi1
      · exact hi0
      · exact absurd hi1 (hnone i)
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun x i => if i = i₀ then x i + 1 else x i
    have hinv : Function.Involutive flip := by
      intro x; ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [flip, ite_true]
        calc (x i + 1) + 1 = x i + (1 + 1) := by ring
          _ = x i + 0 := by rw [zmod2_add_self]
          _ = x i := by ring
      · simp [flip, hi]
    have heq : (∑ x : Fin k → ZMod 2, z2Sign (∑ i : Fin k, u i * flip x i)) =
        ∑ x : Fin k → ZMod 2, z2Sign (∑ i : Fin k, u i * x i) :=
      Fintype.sum_equiv (Function.Involutive.toPerm flip hinv) _ _ (fun _ => rfl)
    have hneg : ∀ x : Fin k → ZMod 2,
        z2Sign (∑ i : Fin k, u i * flip x i) = -z2Sign (∑ i : Fin k, u i * x i) := by
      intro x
      have hsum : (∑ i : Fin k, u i * flip x i) = (∑ i : Fin k, u i * x i) + 1 := by
        have hsplit : ∀ i : Fin k, u i * flip x i = u i * x i + (if i = i₀ then 1 else 0) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [flip, hi₀, mul_add]
          · simp [flip, hi]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, z2Sign_add, z2Sign_one]
      ring
    simp_rw [hneg, Finset.sum_neg_distrib] at heq
    linarith

private def finsetToZ2 {m : ℕ} (t : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun p => if p ∈ t then 1 else 0

private def z2ToFinset {m : ℕ} (w : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun p => w p ≠ 0)

private def finsetZ2Equiv (m : ℕ) : Finset (Fin m) ≃ (Fin m → ZMod 2) where
  toFun := finsetToZ2
  invFun := z2ToFinset
  left_inv t := by
    ext p
    simp [finsetToZ2, z2ToFinset]
  right_inv w := by
    ext p
    rcases zmod2_eq_zero_or_one (w p) with hp0 | hp1
    · simp [finsetToZ2, z2ToFinset, hp0]
    · simp [finsetToZ2, z2ToFinset, hp1]

theorem macwilliams_z2_high_temp_expansion {m k : ℕ}
    (G : Matrix (Fin m) (Fin k) (ZMod 2)) (K : ℝ) :
    (∑ x : Fin k → ZMod 2, ∏ p : Fin m, Real.exp (K * z2Sign (G.mulVec x p))) =
      (2 ^ k : ℝ) * (Real.cosh K) ^ m *
        ∑ w : {w : Fin m → ZMod 2 // G.transpose.mulVec w = 0}, (Real.tanh K) ^ (hammingWt w.1) := by
  have hexp : ∀ x : Fin k → ZMod 2,
      (∏ p : Fin m, Real.exp (K * z2Sign (G.mulVec x p))) =
        ∑ t : Finset (Fin m),
          (Real.cosh K ^ m * Real.tanh K ^ t.card) *
            z2Sign (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) := by
    intro x
    simp_rw [exp_mul_z2Sign]
    rw [Finset.prod_add (fun p => z2Sign (G.mulVec x p) * Real.sinh K) (fun _ => Real.cosh K)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcard : (Finset.univ \ t).card + t.card = m := by
      have htSub : t ⊆ Finset.univ := Finset.subset_univ t
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr htSub,
        Finset.card_univ, Fintype.card_fin]
    have hcosh : Real.cosh K ^ (Finset.univ \ t).card * Real.sinh K ^ t.card =
        Real.cosh K ^ m * Real.tanh K ^ t.card := by
      have hc : Real.cosh K ≠ 0 := ne_of_gt (Real.cosh_pos K)
      calc Real.cosh K ^ (Finset.univ \ t).card * Real.sinh K ^ t.card
          = Real.cosh K ^ (Finset.univ \ t).card * Real.cosh K ^ t.card *
              (Real.sinh K / Real.cosh K) ^ t.card := by rw [div_pow]; field_simp [hc]
        _ = Real.cosh K ^ ((Finset.univ \ t).card + t.card) * Real.tanh K ^ t.card := by
            rw [pow_add, Real.tanh_eq_sinh_div_cosh]
        _ = Real.cosh K ^ m * Real.tanh K ^ t.card := by rw [hcard]
    have hprod : (∏ p ∈ t, z2Sign (G.mulVec x p) * Real.sinh K) =
        z2Sign (∑ p ∈ t, G.mulVec x p) * Real.sinh K ^ t.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, z2Sign_sum]
    have hdot : (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) = ∑ p ∈ t, G.mulVec x p := by
      have hite : ∀ p : Fin m, finsetToZ2 t p * G.mulVec x p = if p ∈ t then G.mulVec x p else 0 := by
        intro p; by_cases hp : p ∈ t <;> simp [finsetToZ2, hp]
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hprod, Finset.prod_const, ← hdot]
    calc z2Sign (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) * Real.sinh K ^ t.card *
          Real.cosh K ^ (Finset.univ \ t).card
        = (Real.cosh K ^ (Finset.univ \ t).card * Real.sinh K ^ t.card) *
            z2Sign (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) := by ring
      _ = (Real.cosh K ^ m * Real.tanh K ^ t.card) *
            z2Sign (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) := by rw [hcosh]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ t : Finset (Fin m),
      (∑ x : Fin k → ZMod 2, (Real.cosh K ^ m * Real.tanh K ^ t.card) *
          z2Sign (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p)) =
        (Real.cosh K ^ m * Real.tanh K ^ t.card) *
          if G.transpose.mulVec (finsetToZ2 t) = 0 then (2 ^ k : ℝ) else 0 := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have hdotT : ∀ x : Fin k → ZMod 2,
        (∑ p : Fin m, finsetToZ2 t p * G.mulVec x p) =
          ∑ i : Fin k, (G.transpose.mulVec (finsetToZ2 t) i) * x i := by
      intro x
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    simp_rw [hdotT]
    exact z2_character_orthogonality (G.transpose.mulVec (finsetToZ2 t))
  simp_rw [hswap]
  have hwt : ∀ t : Finset (Fin m), hammingWt (finsetToZ2 t) = t.card := by
    intro t
    have hfilt : (Finset.univ.filter fun p => finsetToZ2 t p ≠ 0) = t := by
      ext p; simp [finsetToZ2]
    simp [hammingWt, hfilt]
  have heqSum :
      (∑ t : Finset (Fin m), (Real.cosh K ^ m * Real.tanh K ^ t.card) *
          if G.transpose.mulVec (finsetToZ2 t) = 0 then (2 ^ k : ℝ) else 0) =
        ∑ w : Fin m → ZMod 2,
          if G.transpose.mulVec w = 0 then
            (2 ^ k : ℝ) * Real.cosh K ^ m * Real.tanh K ^ hammingWt w
          else 0 := by
    refine Fintype.sum_equiv (finsetZ2Equiv m)
      (fun t => (Real.cosh K ^ m * Real.tanh K ^ t.card) *
        if G.transpose.mulVec (finsetToZ2 t) = 0 then (2 ^ k : ℝ) else 0)
      (fun w => if G.transpose.mulVec w = 0 then
        (2 ^ k : ℝ) * Real.cosh K ^ m * Real.tanh K ^ hammingWt w else 0)
      (fun t => by
        simp only [finsetZ2Equiv, Equiv.coe_fn_mk, hwt t]
        split_ifs <;> ring)
  rw [heqSum, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun _ _ => by ring)

theorem cell16_q4_exact_partition_duality (K : ℝ) :
    (1 / (2 ^ 24 : ℝ)) *
      (∑ u : Fin 24 → ZMod 2, ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p))) =
    (1 / 2 : ℝ) * (Real.cosh K) ^ 32 *
      ∑ σ : Fin 16 → ZMod 2, (Real.tanh K) ^ (hammingWt (dQ4.mulVec σ)) := by
  have hmw := macwilliams_z2_high_temp_expansion d2_16cell K
  have hsum := (cell16_q4_sum_over_kernel (fun w => (Real.tanh K) ^ (hammingWt w))).symm
  rw [hmw]
  have hk :
      (∑ w : {w : Fin 32 → ZMod 2 // d2_16cell.transpose.mulVec w = 0},
          (Real.tanh K) ^ (hammingWt w.1)) =
        (1 / 2 : ℝ) * ∑ σ : Fin 16 → ZMod 2, (Real.tanh K) ^ (hammingWt (dQ4.mulVec σ)) := by
    linarith [hsum]
  rw [hk]
  ring

theorem cell16_q4_ising_duality (K Kstar : ℝ) (hKW : Real.exp (-2 * Kstar) = Real.tanh K) :
    (1 / (2 ^ 24 : ℝ)) *
      (∑ u : Fin 24 → ZMod 2, ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p))) =
    (1 / 2 : ℝ) * (Real.cosh K * Real.exp (-Kstar)) ^ 32 *
      ∑ σ : Fin 16 → ZMod 2, ∏ e : Fin 32, Real.exp (Kstar * z2Sign (dQ4.mulVec σ e)) := by
  rw [cell16_q4_exact_partition_duality K]
  have hising : ∀ σ : Fin 16 → ZMod 2,
      (Real.tanh K) ^ (hammingWt (dQ4.mulVec σ)) =
        (Real.exp (-Kstar)) ^ 32 *
          ∏ e : Fin 32, Real.exp (Kstar * z2Sign (dQ4.mulVec σ e)) := by
    intro σ
    have hexp_prod :
        (Real.exp (-Kstar)) ^ 32 * ∏ e : Fin 32, Real.exp (Kstar * z2Sign (dQ4.mulVec σ e)) =
          ∏ e : Fin 32, (Real.exp (-Kstar) * Real.exp (Kstar * z2Sign (dQ4.mulVec σ e))) := by
      have hc : (Real.exp (-Kstar)) ^ 32 = ∏ _e : Fin 32, Real.exp (-Kstar) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hc, ← Finset.prod_mul_distrib]
    rw [hexp_prod]
    have hfactor : ∀ e : Fin 32,
        Real.exp (-Kstar) * Real.exp (Kstar * z2Sign (dQ4.mulVec σ e)) =
          if dQ4.mulVec σ e ≠ 0 then Real.tanh K else 1 := by
      intro e
      rcases zmod2_eq_zero_or_one (dQ4.mulVec σ e) with h0 | h1
      · simp [h0, z2Sign_zero, ← Real.exp_add]
      · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, ite_true, z2Sign_one,
          ← Real.exp_add, ← hKW]
        congr 1; ring
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  simp_rw [hising, ← Finset.mul_sum]
  ring

/-! ## 3. Dirac-String Path Invariance & Kramers–Wannier Hyperbolic Identities -/

def diracPathA : Fin 32 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

def diracPathB : Fin 32 → ZMod 2 := ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def diracDeltaU : Fin 24 → ZMod 2 := ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0]

theorem cell16_dirac_string_path_invariance (K : ℝ) :
    d3_16cell.mulVec diracPathA = d3_16cell.mulVec diracPathB ∧
    d2_16cell.mulVec diracDeltaU = diracPathA + diracPathB ∧
    (∑ u : Fin 24 → ZMod 2, ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p + diracPathA p))) =
    (∑ u : Fin 24 → ZMod 2, ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p + diracPathB p))) := by
  have hbnd : d3_16cell.mulVec diracPathA = d3_16cell.mulVec diracPathB := by
    ext t
    simp_rw [d3_mulVec_eq]
    revert t
    decide
  have hcob : d2_16cell.mulVec diracDeltaU = diracPathA + diracPathB := by
    ext p
    simp_rw [d2_mulVec_eq]
    revert p
    decide
  refine ⟨hbnd, hcob, ?_⟩
  let shift : (Fin 24 → ZMod 2) → (Fin 24 → ZMod 2) := fun u => u + diracDeltaU
  have hinv : Function.Involutive shift := by
    intro u; ext e
    simp only [shift, Pi.add_apply]
    calc (u e + diracDeltaU e) + diracDeltaU e
        = u e + (diracDeltaU e + diracDeltaU e) := by ring
      _ = u e + 0 := by rw [zmod2_add_self]
      _ = u e := by ring
  have heq := (Fintype.sum_equiv (Function.Involutive.toPerm shift hinv)
      (fun u => ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p + diracPathB p)))
      (fun u => ∏ p : Fin 32, Real.exp (K * z2Sign (d2_16cell.mulVec u p + diracPathA p)))
      (fun u => by
        refine Finset.prod_congr rfl fun p _ => ?_
        have hp : d2_16cell.mulVec u p + diracPathB p =
            d2_16cell.mulVec (shift u) p + diracPathA p := by
          have hlin : d2_16cell.mulVec (u + diracDeltaU) p =
              d2_16cell.mulVec u p + d2_16cell.mulVec diracDeltaU p := by
            rw [Matrix.mulVec_add, Pi.add_apply]
          have hcp := congrFun hcob p
          change d2_16cell.mulVec u p + diracPathB p =
            d2_16cell.mulVec (u + diracDeltaU) p + diracPathA p
          rw [hlin, hcp]
          simp only [Pi.add_apply]
          calc d2_16cell.mulVec u p + diracPathB p
              = d2_16cell.mulVec u p + diracPathB p + 0 := by ring
            _ = d2_16cell.mulVec u p + diracPathB p + (diracPathA p + diracPathA p) := by
                rw [zmod2_add_self]
            _ = d2_16cell.mulVec u p + (diracPathA p + diracPathB p) + diracPathA p := by ring
        rw [hp]; rfl)).symm
  exact heq

theorem kramers_wannier_hyperbolic_duality (K Kstar : ℝ) (hK : 0 < K)
    (hKW : Real.exp (-2 * Kstar) = Real.tanh K) :
    Real.sinh (2 * K) * Real.sinh (2 * Kstar) = 1 ∧
    Real.tanh Kstar = Real.exp (-2 * K) := by
  have hsh : Real.sinh K ≠ 0 := by
    apply ne_of_gt
    rw [Real.sinh_eq]
    have hlt : Real.exp (-K) < Real.exp K := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hch : Real.cosh K ≠ 0 := ne_of_gt (Real.cosh_pos K)
  have h2sh : 2 * Real.sinh (2 * Kstar) = Real.exp (2 * Kstar) - Real.exp (-2 * Kstar) := by
    rw [Real.sinh_eq, neg_mul]
    ring
  have h2ch_ks : Real.cosh K + Real.sinh K = Real.exp K := Real.cosh_add_sinh K
  have h2ch_mks : Real.cosh K - Real.sinh K = Real.exp (-K) := Real.cosh_sub_sinh K
  have heneg : Real.exp (-2 * Kstar) = (Real.exp (2 * Kstar))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hep : Real.exp (2 * Kstar) = Real.cosh K / Real.sinh K := by
    rw [← inv_inv (Real.exp (2 * Kstar)), ← heneg, hKW, Real.tanh_eq_sinh_div_cosh, inv_div]
  have hss : Real.sinh (2 * K) * Real.sinh (2 * Kstar) = 1 := by
    have hmul : 2 * (Real.sinh (2 * K) * Real.sinh (2 * Kstar)) = 2 := by
      calc 2 * (Real.sinh (2 * K) * Real.sinh (2 * Kstar))
          = Real.sinh (2 * K) * (2 * Real.sinh (2 * Kstar)) := by ring
        _ = (2 * Real.sinh K * Real.cosh K) * (Real.exp (2 * Kstar) - Real.exp (-2 * Kstar)) := by
            rw [Real.sinh_two_mul, h2sh]
        _ = (2 * Real.sinh K * Real.cosh K) * (Real.cosh K / Real.sinh K - Real.sinh K / Real.cosh K) := by
            rw [hep, hKW, Real.tanh_eq_sinh_div_cosh]
        _ = 2 * (Real.cosh K ^ 2 - Real.sinh K ^ 2) := by
            field_simp [hsh, hch]
        _ = 2 * 1 := by rw [Real.cosh_sq_sub_sinh_sq]
        _ = 2 := by ring
    linarith
  have hth : Real.tanh Kstar = Real.exp (-2 * K) := by
    have h_ebot : Real.exp Kstar + Real.exp (-Kstar) ≠ 0 := by positivity
    have h_epos : Real.exp (-Kstar) ≠ 0 := Real.exp_ne_zero _
    have h_sum_pos : Real.cosh K + Real.sinh K ≠ 0 := by rw [h2ch_ks]; exact Real.exp_ne_zero _
    have h_exp_prod : Real.exp Kstar * Real.exp (-Kstar) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h_exp2 : Real.exp (-Kstar) * Real.exp (-Kstar) = Real.exp (-2 * Kstar) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_exp2K : Real.exp (-K) / Real.exp K = Real.exp (-2 * K) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc Real.tanh Kstar
        = Real.sinh Kstar / Real.cosh Kstar := Real.tanh_eq_sinh_div_cosh Kstar
      _ = (Real.exp Kstar - Real.exp (-Kstar)) / (Real.exp Kstar + Real.exp (-Kstar)) := by
            rw [Real.sinh_eq, Real.cosh_eq]; field_simp
      _ = (Real.exp Kstar * Real.exp (-Kstar) - Real.exp (-Kstar) * Real.exp (-Kstar)) /
          (Real.exp Kstar * Real.exp (-Kstar) + Real.exp (-Kstar) * Real.exp (-Kstar)) := by
            field_simp [h_epos]
      _ = (1 - Real.tanh K) / (1 + Real.tanh K) := by
            rw [h_exp_prod, h_exp2, hKW]
      _ = (Real.cosh K - Real.sinh K) / (Real.cosh K + Real.sinh K) := by
            rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
      _ = Real.exp (-K) / Real.exp K := by rw [h2ch_mks, h2ch_ks]
      _ = Real.exp (-2 * K) := h_exp2K
  exact ⟨hss, hth⟩

end

end TauCore.Pillar8

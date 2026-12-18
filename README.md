# tau-core-lean4

Machine-checked **Lean 4 / Mathlib4** formalization of the core algebraic, geometric, gauge-theoretic, gravitational, lattice-duality, proton-decay, and quantum-information theorems across all ten pillars of the **Tau Core** research program (`C01–C133`).

- **Toolchain:** `leanprover/lean4:v4.37.0` (`Mathlib4` rev `ec1deb382475afb45e011b2d4ce1bb1be0971186`)
- **Audited Theorems:** `140` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms)
- **Axiom Purity:** Every theorem uses only Lean 4's standard foundational axioms `{propext, Classical.choice, Quot.sound}`
- **Latest Audit Digest:** `audit_report.json` `report_sha256_16 = fea473cbc6f7d06f`
- **Zenodo Archive (`v0.2.0` published; `v0.3.0` local pre-release):** Concept DOI [`10.5281/zenodo.25369950`](https://doi.org/10.5281/zenodo.25369950) · `v0.2.0` Record DOI [`10.5281/zenodo.25369951`](https://doi.org/10.5281/zenodo.25369951)

---

## Epistemic Scope & Limitations

> **IMPORTANT:** A Lean 4 formalization certifies the **mathematical implication** `P → Q` (or structural impossibility `¬ P`) inside standard dependent type theory. It does **NOT** establish physical selection by Nature.

- **What is machine-checked here (`PROVEN` / `PROVEN NO-GO`):**
  1. Finite graph/lattice identities (`K_4` Euler–Pareto minimality, `K_4` Chung normalized Laplacian, Stage `(0)` `H_b(u)` symmetry breaking & `13 ∤ 2^a 3^b`, `24`-root `D_4` 4th-order isotropy and hyperplane non-crossing vs. `Z^4` anisotropy).
  2. Global `SO(3)` covariant edge-operator duality `‖D_R φ‖² + ‖C_R φ‖² = 2 ∑_x deg(x)‖φ_x‖²`, root-averaged Bochner–`Γ_2` formula `2 + (1/d)(1 - L^{-d})` & `N → ∞` limit `9/4`, minimax Schur weight `w_* = (8√2 - 11)/2`, octahedral Wilson staple flatness, and 4-clique FP polynomial identities.
  3. Signature reflection (`β ∈ {0, 2}`), `COV-DIR` ghost-free window `K_B ∈ (0, 2)`, Paper 10 no-phantom-crossing, Extended-Cuscuton exact `K_ψ = -6` cancellation (`2×2` determinant degeneracy) and Hadamard detuning sign-flip, `C45` linearized slip-freedom & PPN identities, polymer LQC bounce maximum `H^2 ≤ H_crit^2 / 4`, and Schwarzschild–de Sitter Nariai horizon `r = ℓ/√3, M = ℓ/(3√3)`.
  4. Explicit `10 × 10` `so(10)` intersection dimensions `dim(g_PS ∩ u(5)) = 13` and `dim(g_PS ∩ su(5)) = 12`, Dimopoulos–Wilczek missing-partner kernel dimension `4`, 16-state `16_+` exact anomaly cancellation and `sin^2 θ_W = 3/8`, universal `Z_4^R` mod-2 parity & proton-decay selection rules, and `ℚ(√3)` bridge arithmetic.
  5. Exact `4 × 4` BMV partial-transpose `256 det(ρ^{T_B})` factorization over `ℂ`, exact PPT threshold `V > √(1 + s^2) - s`, strict suboptimality of `W_2`, non-isometric `64 → 8` kernel lower bound (`dim ker ≥ 56`), mixture Cauchy–Schwarz inequality, and `1/3` tetrahedral `K_4` Lüders Bloch contraction.
  6. Full symbolic `32 × 32` Connes–Chamseddine KO-dim 6 spectral triple (`D_F` Hermiticity, `J^2 = +I`, `JD = DJ`, `Jγ = -γJ`, `{γ, D} = 0`), 40D Pati–Salam order-zero `[π(a), π(b)^o] = 0`, 24D SM maximal order-one axiom `[[D_F, a], b^o] = 0`, elimination of all 12 leptoquark generators (`y_ν ≠ y_u`), 4D Majorana quadratic complement elimination (`M_R ≠ 0`), and the symbolic Yukawa non-uniqueness no-go theorem.
  7. Explicit `14 × 14` unimodular `SL(14, ℤ)` isometry `M_{14}` proving `E_8 ⊕ D_4 ⊕ U ≅ D_{12} ⊕ U` (certifying `M_{14} (G_{E_8} ⊕ G_{D_4} ⊕ U) M_{14}^T = G_{12B} ⊕ U` with integer LU certificates `det(G_{E_8}) = 1`, `det(G_{D_4}) = 4`, `det(G_{12B}) = 4`, `det(M_{14}) = +1`, and symmetric even diagonal `2`, where `G_{12B}` is the `D_{12}` Gram matrix from `C75-B`), 24-element binary tetrahedral group `2T = SL(2, 3)` closure/associativity/center `{±1}`/order histogram `(1, 1, 8, 6, 8)`, and `D_4` local 96 equilateral triangles + 32 exact `120°` Y-junctions.
  8. Exact 4D `16-cell ↔ Q_4` `𝔽_2` cochain complex (`d_2 d_1 = 0`, `d_3 d_2 = 0`, `H^1 = 0`, constructive 2-to-1 Hodge bijection `ker(d_2^T) = im(d_{Q_4})`), general `𝔽_2^m` MacWilliams high-temperature expansion (`∀ G, ∀ K : ℝ`), exact `16-cell` `Z_2` gauge ↔ `Q_4` Ising partition duality for all `K : ℝ`, Dirac-string path invariance, and Kramers–Wannier hyperbolic duality identities (`sinh(2K) sinh(2K^*) = 1`, `tanh K^* = exp(-2K)`).
  9. Full operator-level `SU(2)/SO(3)` lattice orbit-space Bakry–Émery curvature (`symm_psd_cauchy_schwarz`, `loewner_inverse_lower_bound`, `cross_norm_sq_eq_triple_basis_sum`, `per_edge_C_transpose_norm_sq`, `0 ⪯ M_{U,x_0} ⪯ 4d I`, fixed-root `Ric_BE ≥ 2 + 1/(2d)`, root-averaged `Γ_2` lower bound `(2 + (1/d)(1 - 1/N)) ‖X‖^2`), exact rational submersion spectra for the single 2D plaquette (`Ric_BE = 8`) and flat 2D `L = 2` periodic torus (`{7/2, 7/2, 5, 15/2, 15/2}`, global `≥ 7/2 > 19/8`), and exact `4 × 64` Bloch–Nyquist gauge covariance `J_K(w) D_f = (-1/2) 1_{4×16}` & transverse Gram `P_c J_K(w) J_K(w)† P_c = [2(1-2w)^2/(1+6w)^2] P_c`.
  10. Explicit `10 × 10` `SO(10)` orbifold parity projection (`45 = 21_{PS} + 24_{coset}`, exact `ℚ`-basis `dim = 45 → 21`, Lie bracket closure, `10_H = 4 + 6` doublet–triplet splitting), complete 12-operator `Z_4^R` superpotential selection table, hidden `D_4` `N_v = 1` GS uniqueness (`c_{2,eff} = 17/3`), exact 1-loop `SU(5)` beta universality `(-3,-3,-3)` & HMY `(-1,3,-2)` UV cutoff `t_L` cancellation, and exhaustive 32-bipartition `(3,2)` vs `(4,1)` dominance (`20 vs 10`, cut flux `6 vs 4`, Kirchhoff determinants `12 vs 1`, exact Fiedler `λ_2 = 2 vs 1`).

- **What lies outside Lean 4 scope (`CONDITIONAL` / `OPEN` / Empirical):**
  - `NATURE_LEVEL_CLOSURE = false`
  - `CLAY_MILLENNIUM_SOLVED = false` (`(O1)–(O2)` infinite-4D intermediate-coupling mass gap remains `OPEN`)
  - 4D CDT Monte Carlo ensembles, galaxy rotation curve / lensing likelihoods (`SPARC-175`, `KiDS-1000`, `Gaia DR4`), and continuum QFT/Regge `Γ`-convergence.

---

## Repository Structure

| File | Description |
|---|---|
| [`TauCore/Pillar1_Stage0_CarrierAndD4.lean`](TauCore/Pillar1_Stage0_CarrierAndD4.lean) | Pillar 1: `K_4` Euler–Pareto minimality, Chung Laplacian, Stage `(0)` `H_b(u)`, 24-root `D_4` isotropy & OS plane non-crossing (`20` theorems) |
| [`TauCore/Pillar2_YangMillsOrbitSpace.lean`](TauCore/Pillar2_YangMillsOrbitSpace.lean) | Pillar 2: Global covariant edge duality, root-averaged `Γ_2`, minimax `w_*`, octahedral flatness, FP polynomial (`16` theorems) |
| [`TauCore/Pillar3_GravityCuscutonCosmology.lean`](TauCore/Pillar3_GravityCuscutonCosmology.lean) | Pillar 3: Signature reflection, `COV-DIR`, Paper 10, Extended-Cuscuton `K_ψ = -6`, PPN, LQC bounce, SdS Nariai (`18` theorems) |
| [`TauCore/Pillar4_Spin10AndGaugeUnification.lean`](TauCore/Pillar4_Spin10AndGaugeUnification.lean) | Pillar 4: `10×10` `g_PS ∩ su(5)` `dim = 12`, Dimopoulos–Wilczek `ker = 4`, `16_+` anomalies & `sin^2 θ_W = 3/8`, `Z_4^R`, `ℚ(√3)` (`17` theorems) |
| [`TauCore/Pillar5_TerminalReadoutAndQuantum.lean`](TauCore/Pillar5_TerminalReadoutAndQuantum.lean) | Pillar 5: OS two-point capacity, `4×4` BMV `256 det(ρ^{T_B})` & PPT threshold, `64 → 8` no-go, mixture CS, `K_4` Lüders `1/3` (`12` theorems) |
| [`TauCore/Pillar6_ConnesSpectralTriple.lean`](TauCore/Pillar6_ConnesSpectralTriple.lean) | Pillar 6: Full symbolic `32×32` Connes KO-dim 6 spectral triple, Pati–Salam order-0, SM maximal order-1, leptoquark & Majorana elimination, Yukawa no-go (`12` theorems) |
| [`TauCore/Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean`](TauCore/Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean) | Pillar 7: Explicit `SL(14, ℤ)` `E_8 ⊕ D_4 ⊕ U ≅ D_{12} ⊕ U` (`G_{12B}`), integer LU determinants, 24-element `2T = SL(2, 3)` Hurwitz quaternions, `D_4` 96 triangles & 32 Y-junctions (`15` theorems) |
| [`TauCore/Pillar8_16CellQ4DualityAndHodge.lean`](TauCore/Pillar8_16CellQ4DualityAndHodge.lean) | Pillar 8: Exact `16-cell ↔ Q_4` `𝔽_2` cochains (`H^1 = 0`, `ker d_2^T = im d_{Q_4}`), general MacWilliams theorem, `Z_2` ↔ Ising duality (`∀ K`), Dirac-string invariance, Kramers–Wannier (`10` theorems) |
| [`TauCore/Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean`](TauCore/Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean) | Pillar 9: Operator-level Loewner bound, `M_{U,x_0} ⪯ 4d I`, fixed-root & root-averaged `Ric_BE`/`Γ_2`, single plaquette (`8`) & 2D `L=2` flat torus spectrum (`{7/2, 7/2, 5, 15/2, 15/2}`), `4×64` Bloch–Nyquist Schur kernel (`11` theorems) |
| [`TauCore/Pillar10_SO10OrbifoldAndProtonDecayClosure.lean`](TauCore/Pillar10_SO10OrbifoldAndProtonDecayClosure.lean) | Pillar 10: `10×10` `SO(10)` orbifold `45 = 21_{PS} + 24`, Lie closure, `10_H = 4 + 6`, 12-operator `Z_4^R` table, hidden `D_4` `N_v = 1`, HMY cutoff cancellation, 32-bipartition `(3,2)` vs `(4,1)` & Kirchhoff `12:1` (`9` theorems) |
| [`TauCore/AxiomAudit.lean`](TauCore/AxiomAudit.lean) | `#print axioms` audit target covering all `140` theorems |
| [`THEOREM_MAP.md`](THEOREM_MAP.md) | Full 140-row index mapping Lean 4 declarations to Tau Core claim IDs |
| [`scripts/verify_axioms_and_sorry.py`](scripts/verify_axioms_and_sorry.py) | Portable automated audit script emitting `audit_report.json` |

---

## Reproducing Locally

```bash
git clone https://github.com/jolcsak/tau-core-lean4.git
cd tau-core-lean4
lake exe cache get
make verify
```

`make verify` runs `lake build` followed by `python3 -W error -B scripts/verify_axioms_and_sorry.py`.

---

## AI Usage Disclosure

Large language model tooling was used to assist in drafting Lean 4 proof scripts, boilerplate linear equivalences, and documentation. **Zero** proof obligations are delegated to heuristics or unverified assumptions: every theorem statement, hypothesis, and proof is independently checked by the **Lean `v4.37.0` kernel** and audited by `scripts/verify_axioms_and_sorry.py` for zero `sorry`, zero `native_decide`, and standard axioms only.

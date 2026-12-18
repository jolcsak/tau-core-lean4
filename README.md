# tau-core-lean4

Machine-checked **Lean 4 / Mathlib4** formalization of the **77 substantive Core Formalization** algebraic, geometric, gauge-theoretic, gravitational, lattice-duality, proton-decay, and quantum-information theorems across all ten pillars of the **Tau Core** research program (`C01–C133`).

- **Version:** `v0.4.0` (Core Formalization Refactor & Bochner–O'Neill Bridge Closure)
- **Toolchain:** `leanprover/lean4:v4.37.0` (`Mathlib4` rev `ec1deb382475afb45e011b2d4ce1bb1be0971186`)
- **Audited Core Theorems:** `77` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms)
- **Axiom Purity:** Every Core theorem uses only Lean 4's standard foundational axioms `{propext, Classical.choice, Quot.sound}`
- **Latest Audit Digest:** `audit_report.json` `report_sha256_16 = 9506ce840080d8fc`
- **Zenodo Concept Archive:** Concept DOI [`10.5281/zenodo.25369950`](https://doi.org/10.5281/zenodo.25369950) (**Latest `v0.4.0`:** [`10.5281/zenodo.25377311`](https://doi.org/10.5281/zenodo.25377311), prior `v0.3.0`: [`10.5281/zenodo.25371285`](https://doi.org/10.5281/zenodo.25371285))

---

## What Changed in `v0.4.0` (Post-Referee Structural Refactor)

Following an external hostile novelty & mathematical-depth audit:
1. **Closed the Differential-Geometric O'Neill–Bochner–Killing Bridge (`Pillar 9`):** Added three genuine differential-geometric theorems linking the `SO(3)` Rodrigues curve `exp(θ_e \hat n_e)` to covariant derivatives of fundamental Killing fields (`su2_killing_covariant_deriv_from_rodrigues`), the exact Bakry–Émery fiber-volume Hessian block trace identity (`bochner_symmetric_hessian_block_decomposition`), and the full O'Neill horizontal Ricci + fiber-volume `Hess W` lower-bound inequality (`bochner_oneill_ricBE_eq_and_ge_ricBE_lower`), plus explicit non-degeneracy (`∀ k : Fin 5, torus2HBasis k ≠ 0`) on the `2D L=2` flat torus eigenbasis (`torus_2d_L2_flat_exact_RicBE_spectrum`).
2. **Purged Erratum & Padding; Audited `77` Core Theorems Only:** Removed superseded erratum/padding theorems (`pre_en10_misprint_off_by_one` in Pillar 3, `qsqrt3_omega_ratio_and_seesaw_bridge` in Pillar 4), honestly demoted elementary AM–GM / rank–nullity / scalar-arithmetic helpers out of `TauCore/AxiomAudit.lean`, and added an explicit `Novelty Classification` column to [`THEOREM_MAP.md`](THEOREM_MAP.md) distinguishing **Original Orbit-Space / Blocking Bounds** from **Formalization Engineering (Known Results)**.

---

## Epistemic Scope & Limitations

> **IMPORTANT:** A Lean 4 formalization certifies the **mathematical implication** `P → Q` (or structural impossibility `¬ P`) inside standard dependent type theory. It does **NOT** establish physical selection by Nature.

- **Core Machine-Checked Theorems (`77` audited across `10` pillars):**
  1. **Pillar 1 (`6` Core):** `24`-root `D_4` exact 2nd- and 4th-order isotropy vs. `Z^4` anisotropy and OS reflection-positivity hyperplane non-crossing.
  2. **Pillar 2 (`6` Core):** Global `SO(3)` covariant edge duality `‖D_R φ‖² + ‖C_R φ‖² = 2 ∑_x deg(x) ‖φ_x‖²`, uniform upper bound `‖D_R φ‖² ≤ 4d ‖φ‖²`, minimax Schur weight `w_* = (8√2 - 11)/2` (`C_Nyq(w) ≤ 4`), and octahedral quadratic well `2(1 - u_0^2)`.
  3. **Pillar 3 (`2` Core):** Extended-Cuscuton exact `2×2` kinetic determinant degeneracy iff `K_ψ = -6` (`cuscuton_spin0_cancellation_iff`) and Hadamard short-wavelength sign-flip under any detuning `K_ψ + 6 ≠ 0` (`cuscuton_detuned_hadamard_instability`).
  4. **Pillar 4 (`4` Core):** Explicit `10 × 10` `so(10)` intersection dimensions `dim_ℚ(g_PS ∩ u(5)) = 13`, `dim_ℚ(g_PS ∩ su(5)) = 12`, and Dimopoulos–Wilczek missing-partner kernel dimension `4` on weak indices `6..9`.
  5. **Pillar 5 (`4` Core):** Exact `4 × 4` BMV partial-transpose `256 det(ρ^{T_B})` factorization over `ℂ`, exact PPT threshold `V > √(1 + s^2) - s`, strict `W_2` witness suboptimality, and `1/3` tetrahedral `K_4` Lüders Bloch contraction.
  6. **Pillar 6 (`11` Core):** Full symbolic `32 × 32` Connes–Chamseddine KO-dim 6 spectral triple (`D_F` Hermiticity, `J^2 = +I`, `JD = DJ`, `Jγ = -γJ`, `{γ, D} = 0`), 40D Pati–Salam order-zero, 24D SM maximal order-one, leptoquark elimination (`y_ν ≠ y_u`), Majorana quadratic elimination (`M_R ≠ 0`), and Yukawa non-uniqueness no-go.
  7. **Pillar 7 (`14` Core):** Explicit `14 × 14` unimodular `SL(14, ℤ)` isometry `E_8 ⊕ D_4 ⊕ U ≅ D_{12} ⊕ U` via integer LU determinant certificates, `24`-element Hurwitz binary tetrahedral group `2T = SL(2, 3)` closure/associativity/center/order histogram, and `D_4` 96 triangles + 32 `120°` Y-junctions.
  8. **Pillar 8 (`10` Core):** Exact 4D `16-cell ↔ Q_4` `𝔽_2` cochain complex (`H^1 = 0`, constructive 2-to-1 Hodge bijection `ker(d_2^T) = im(d_{Q_4})`), general `𝔽_2^m` MacWilliams theorem, exact `Z_2` ↔ Ising duality for all `K : ℝ`, Dirac-string path invariance, and Kramers–Wannier identities.
  9. **Pillar 9 (`11` Core):** Full `SO(3)` Rodrigues-curve Killing derivative & Bakry–Émery fiber-volume Hessian decomposition (`bochner_oneill_ricBE_eq_and_ge_ricBE_lower`), per-edge `C_{U,x_0}ᵀ` norm identity, uniform `0 ⪯ M_{U,x_0} ⪯ 4d I`, fixed-root `Ric_BE ≥ 2 + 1/(2d)`, root-averaged `Γ_2 ≥ (2 + (1/d)(1 - 1/N)) ‖X‖²`, exact single-plaquette `Ric_BE = 8` & nondegenerate flat 2D `L = 2` torus spectrum `{7/2, 7/2, 5, 15/2, 15/2}`, and exact `4 × 64` Bloch–Nyquist gauge covariance & transverse Schur Gram identity.
  10. **Pillar 10 (`9` Core):** Explicit `10 × 10` `SO(10)` orbifold parity split `45 = 21_{PS} + 24`, Lie closure, `10_H = 4 + 6` doublet–triplet splitting, 12-operator `Z_4^R` table, hidden `D_4` `N_v = 1` GS uniqueness, 1-loop `SU(5)` / HMY UV cutoff cancellation, and exhaustive 32-bipartition `(3,2)` vs. `(4,1)` Kirchhoff `12:1` dominance.

- **What lies outside Lean 4 scope (`CONDITIONAL` / `OPEN` / Empirical):**
  - `NATURE_LEVEL_CLOSURE = false`
  - `CLAY_MILLENNIUM_SOLVED = false` (`(O1)–(O2)` infinite-4D intermediate-coupling mass gap remains `OPEN`)
  - 4D CDT Monte Carlo ensembles, galaxy rotation curve / lensing likelihoods (`SPARC-175`, `KiDS-1000`, `Gaia DR4`), and continuum QFT/Regge `Γ`-convergence.

---

## Repository Structure

| File | Description |
|---|---|
| [`TauCore/Pillar1_Stage0_CarrierAndD4.lean`](TauCore/Pillar1_Stage0_CarrierAndD4.lean) | Pillar 1: `D_4` 4th-order isotropy & hyperplane non-crossing (`6` Core theorems + helper lemmas) |
| [`TauCore/Pillar2_YangMillsOrbitSpace.lean`](TauCore/Pillar2_YangMillsOrbitSpace.lean) | Pillar 2: Covariant edge duality, `C_Nyq(w_*) ≤ 4`, octahedral well (`6` Core theorems + helper lemmas) |
| [`TauCore/Pillar3_GravityCuscutonCosmology.lean`](TauCore/Pillar3_GravityCuscutonCosmology.lean) | Pillar 3: Extended-Cuscuton `K_ψ = -6` & Hadamard instability (`2` Core theorems + helper lemmas) |
| [`TauCore/Pillar4_Spin10AndGaugeUnification.lean`](TauCore/Pillar4_Spin10AndGaugeUnification.lean) | Pillar 4: `10×10` `g_PS ∩ su(5)` `dim = 12` & Dimopoulos–Wilczek `ker = 4` (`4` Core theorems + helper lemmas) |
| [`TauCore/Pillar5_TerminalReadoutAndQuantum.lean`](TauCore/Pillar5_TerminalReadoutAndQuantum.lean) | Pillar 5: `4×4` BMV `256 det(ρ^{T_B})`, PPT threshold, `W_2` gap, `K_4` Lüders `1/3` (`4` Core theorems + auxiliary lemmas) |
| [`TauCore/Pillar6_ConnesSpectralTriple.lean`](TauCore/Pillar6_ConnesSpectralTriple.lean) | Pillar 6: Full symbolic `32×32` Connes KO-dim 6 spectral triple & order-1/no-go (`11` Core theorems) |
| [`TauCore/Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean`](TauCore/Pillar7_LorentzianLatticeAndBinaryTetrahedral.lean) | Pillar 7: Explicit `SL(14, ℤ)` `E_8 ⊕ D_4 ⊕ U ≅ D_{12} ⊕ U`, `2T = SL(2, 3)`, `D_4` triangles & Y-junctions (`14` Core theorems) |
| [`TauCore/Pillar8_16CellQ4DualityAndHodge.lean`](TauCore/Pillar8_16CellQ4DualityAndHodge.lean) | Pillar 8: Exact `16-cell ↔ Q_4` `𝔽_2` Hodge complex, MacWilliams, `Z_2` ↔ Ising duality, Dirac string & KW (`10` Core theorems) |
| [`TauCore/Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean`](TauCore/Pillar9_OrbitSpaceOperatorCurvatureAndBlochNyquist.lean) | Pillar 9: `SO(3)` Rodrigues Killing deriv, Bochner–O'Neill `Ric_BE` bridge, `M_{U,x_0} ⪯ 4d I`, fixed-root/averaged bounds, plaquette/torus spectra, Bloch–Nyquist kernel (`11` Core theorems) |
| [`TauCore/Pillar10_SO10OrbifoldAndProtonDecayClosure.lean`](TauCore/Pillar10_SO10OrbifoldAndProtonDecayClosure.lean) | Pillar 10: `SO(10)` orbifold `45 = 21 + 24`, `10_H = 4 + 6`, `Z_4^R` table, `N_v = 1`, HMY cutoff cancellation, `(3,2)` vs `(4,1)` (`9` Core theorems) |
| [`TauCore/AxiomAudit.lean`](TauCore/AxiomAudit.lean) | `#print axioms` audit target covering all `77` Core theorems |
| [`THEOREM_MAP.md`](THEOREM_MAP.md) | Full 77-row index with `Novelty Classification` mapping Core declarations to Tau Core claim IDs |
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

# tau-core-lean4

Machine-checked **Lean 4 / Mathlib4** formalization of the core algebraic, geometric, gauge-theoretic, gravitational, and quantum-information theorems across all five pillars of the **Tau Core** research program (`C01–C133`).

- **Toolchain:** `leanprover/lean4:v4.37.0` (`Mathlib4` rev `ec1deb382475afb45e011b2d4ce1bb1be0971186`)
- **Audited Theorems:** `83` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms)
- **Axiom Purity:** Every theorem uses only Lean 4's standard foundational axioms `{propext, Classical.choice, Quot.sound}`
- **Latest Audit Digest:** `audit_report.json` `report_sha256_16 = e50c16a49e22214d`

---

## Epistemic Scope & Limitations

> **IMPORTANT:** A Lean 4 formalization certifies the **mathematical implication** `P → Q` (or structural impossibility `¬ P`) inside standard dependent type theory. It does **NOT** establish physical selection by Nature.

- **What is machine-checked here (`PROVEN` / `PROVEN NO-GO`):**
  1. Finite graph/lattice identities (`K_4` Euler–Pareto minimality, `K_4` Chung normalized Laplacian, Stage `(0)` `H_b(u)` symmetry breaking & `13 ∤ 2^a 3^b`, `24`-root `D_4` 4th-order isotropy and hyperplane non-crossing vs. `Z^4` anisotropy).
  2. Global `SO(3)` covariant edge-operator duality `‖D_R φ‖² + ‖C_R φ‖² = 2 ∑_x deg(x)‖φ_x‖²`, root-averaged Bochner–`Γ_2` formula `2 + (1/d)(1 - L^{-d})` & `N → ∞` limit `9/4`, minimax Schur weight `w_* = (8√2 - 11)/2`, octahedral Wilson staple flatness, and 4-clique FP polynomial identities.
  3. Signature reflection (`β ∈ {0, 2}`), `COV-DIR` ghost-free window `K_B ∈ (0, 2)`, Paper 10 no-phantom-crossing, Extended-Cuscuton exact `K_ψ = -6` cancellation (`2×2` determinant degeneracy) and Hadamard detuning sign-flip, `C45` linearized slip-freedom & PPN identities, polymer LQC bounce maximum `H^2 ≤ H_crit^2 / 4`, and Schwarzschild–de Sitter Nariai horizon `r = ℓ/√3, M = ℓ/(3√3)`.
  4. Explicit `10 × 10` `so(10)` intersection dimensions `dim(g_PS ∩ u(5)) = 13` and `dim(g_PS ∩ su(5)) = 12`, Dimopoulos–Wilczek missing-partner kernel dimension `4`, 16-state `16_+` exact anomaly cancellation and `sin^2 θ_W = 3/8`, universal `Z_4^R` mod-2 parity & proton-decay selection rules, and `ℚ(√3)` bridge arithmetic.
  5. Exact `4 × 4` BMV partial-transpose `256 det(ρ^{T_B})` factorization over `ℂ`, exact PPT threshold `V > √(1 + s^2) - s`, strict suboptimality of `W_2`, non-isometric `64 → 8` kernel lower bound (`dim ker ≥ 56`), mixture Cauchy–Schwarz inequality, and `1/3` tetrahedral `K_4` Lüders Bloch contraction.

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
| [`TauCore/AxiomAudit.lean`](TauCore/AxiomAudit.lean) | `#print axioms` audit target covering all `83` theorems |
| [`THEOREM_MAP.md`](THEOREM_MAP.md) | Full 83-row index mapping Lean 4 declarations to Tau Core claim IDs |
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

# Continuous Stratonovich TUR in Lean 4

A focused, sorry-free Lean 4 formalization of the **Continuous-Time Stratonovich Thermodynamic Uncertainty Relation (TUR)** and **TUR–Cantelli Dissipation Floor**, built on `Mathlib`, `BrownianMotion`, and `formal-mathfin` (`v2.1.0`).

Designed to advance formal stochastic thermodynamics beyond discrete Markov-jump TURs (such as `OpenPhysics-Bench`'s `lean-tur-steady-state`) to genuine continuous-time diffusions, quadratic covariation, and bounded-drift Girsanov path-space Cramér–Rao bounds.

## Modules (19 Verified Core Theorems)

| Module | Key Results | Status |
|---|---|---|
| `ContinuousTUR/Cantelli.lean` | `cantelli_tail_bound`, `cantelli_nonpos_le` | `full` |
| `ContinuousTUR/Stratonovich.lean` | `stratonovich_midpoint_eq_ito_add_half_covariation`, `stratonovich_chain_rule_itoProcess`, `stratonovich_expectation_identity` | `full` |
| `ContinuousTUR/GirsanovFisher.lean` | `girsanov_bounded_adapted_brownian`, `girsanov_bounded_predictable_brownian`, `path_kl_nonneg_of_unit_density`, `cramer_rao_of_zero_mean_score`, `ito_score_mean_zero`, `girsanov_cramer_rao_ito_score` | `full` |
| `ContinuousTUR/FokkerPlanckNESS.lean` | `FokkerPlanckNESS1D.current_const`, `FokkerPlanckNESS1D.entropyProdRate_nonneg`, `constantDriftRingNESS_entropyProdRate`, `constantDriftRingNESS_entropyProdRate_pos` | `full` |
| `ContinuousTUR/MainTheorem.lean` | `continuous_stratonovich_tur_of_score`, `continuous_stratonovich_tur_arbitrary_init`, `stratonovich_tur_cantelli_floor`, `ring_ness_tur_saturation` | `full` |
| `Frontier.lean` | `fokker_planck_ness_exists`, `stratonovich_linear_response_from_ness` | `frontier` (`sorry`) |

## Build & Axiom Audit

```bash
lake update
lake exe cache get
lake build ContinuousTUR
lake env lean ContinuousTUR/AxiomAudit.lean
```

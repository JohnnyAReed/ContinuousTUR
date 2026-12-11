# Continuous Stratonovich TUR in Lean 4

A focused, sorry-free Lean 4 formalization of the **Continuous-Time Stratonovich Thermodynamic Uncertainty Relation (TUR)** and **TUR–Cantelli Dissipation Floor**, built on `Mathlib`, `BrownianMotion`, and `formal-mathfin` (`v2.1.0`).

Designed to advance formal stochastic thermodynamics beyond discrete Markov-jump TURs (such as `OpenPhysics-Bench`'s `lean-tur-steady-state`) to genuine continuous-time diffusions, quadratic covariation, and bounded-drift Girsanov path-space Cramér–Rao bounds.

## Modules (26 Audited Core Theorems)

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
lake build ContinuousTURAudit
lake env lean ContinuousTUR/AxiomAudit.lean
bash scripts/negative_control.sh
```

## Audit Architecture &amp; Scope

This repository uses a two-layer verification structure:

1. **Palomar `Comparator` Surface (`ContinuousTURAudit/`):** `Challenge.lean` imports only `Mathlib` (with `sorry` on the six compared target theorems) and `Solution.lean` discharges them from `ContinuousTUR` using only `[propext, Quot.sound, Classical.choice]`, configured via `ContinuousTURAudit/comparator.json` and `formalization.yaml`.
2. **Full Stochastic Calculus Layer (`ContinuousTUR/`):** 26 exported theorems built on `Mathlib`, `BrownianMotion`, and `formal-mathfin` (`v2.1.0`), verified `sorry`-free at build time by `ContinuousTUR/AxiomAudit.lean` and `scripts/negative_control.sh`.

### Scope &amp; Limitations
- **Bounded-drift Girsanov:** `girsanov_bounded_adapted_brownian` and `girsanov_bounded_predictable_brownian` inherit `formal-mathfin`'s bounded predictable drift assumption.
- **1D Unconditional NESS Witnesses:** `constantDriftRingNESS` (with exact TUR saturation `ring_ness_tur_saturation`) and `nonlinearRingNESS` solve the 1D periodic Fokker–Planck equation unconditionally; general multi-dimensional NESS existence (`fokker_planck_ness_exists`) and steady-state linear response (`stratonovich_linear_response_from_ness`) remain isolated in `Frontier.lean` with `sorry`.

## Citation &amp; License

- **License:** Apache-2.0 (see [`LICENSE`](LICENSE)).
- **Citation:** See [`CITATION.cff`](CITATION.cff) or GitHub's **Cite this repository** button.

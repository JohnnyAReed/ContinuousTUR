# Palomar Resubmission Guide (`ContinuousTURAudit` v2)

This kit resolves all four points raised by Palomar's automated review (`codex:gpt-6.2-sol`) while keeping `ContinuousTURAudit/Challenge.lean` strictly `Mathlib`-only.

## 1. Summary of Changes

1. **Removed supporting lemmas from `comparator.json`:** `cantelli_tail_bound`, `cantelli_nonpos_le`, `path_kl_nonneg_of_unit_density`, and `cramer_rao_of_zero_mean_score` remain in `ContinuousTUR`, but are no longer graded as standalone claims.
2. **Replaced `nonlinearRing_periodic_density` with `nonlinearRing_ness_witness`:** Establishes all four stationary Fokker–Planck conditions for any continuous drift `f` on `[0, L]`—strict positivity `0 < p(x)`, differentiability `HasDerivAt p (p' x) x`, unit normalization `∫₀ᴸ p = 1`, stationary PDE `∂_x (f p - D p') = 0`, and periodicity `p(0) = p(L)`.
3. **Replaced `abstract_tur_cantelli_floor` with `driven_ring_diffusion_tur_saturation_and_cantelli`:** Proves exact TUR saturation `2 / (σ_dot * T) = Var(J) / 𝔼[J]²` and the Cantelli dissipation floor `μ.real {J ≤ 0} ≤ η ∧ 2 * (1 - η) / (T * η) ≤ σ_dot` unconditionally for the driven diffusion `dX_t = v dt + √(2D) dB_t`, without assuming Fisher-information or linear-response hypotheses.
4. **Updated Source Provenance:** Changed Barato–Seifert (2015) from `formalizes` to `background` (explaining the jump-process to Girsanov–Itô diffusion passage) and mapped Dechant–Sasa / Hasegawa–Van Vu (`adapts`), Liu–Gong–Ueda (`formalizes`), and Risken (`formalizes`).

## 2. Palomar Source Provenance (`formalization.yaml` / Form Entries)

- **Barato & Seifert (2015)** — *Thermodynamic Uncertainty Relation for Biomolecular Processes*, Phys. Rev. Lett. 114, 158101.
  - **Relationship:** `background`
  - **Note:** Introduces the steady-state TUR for continuous-time Markov jump processes. Passing from the jump-process setting to continuous-time overdamped diffusions replaces jump-rate perturbation with a Girsanov–Itô virtual-drift score on Wiener path space and derives the variance-precision bound via path-space Cramér–Rao.
- **Dechant & Sasa (2018) / Hasegawa & Van Vu (2019)** — *J. Stat. Mech. 063209* / *Phys. Rev. E 99, 062126*.
  - **Relationship:** `adapts`
  - **Note:** Supplies the continuous-time Langevin / path-space Cramér–Rao score formulation adapted in `ContinuousTUR.MainTheorem` and instantiated unconditionally on the driven 1D ring diffusion in `ContinuousTURAudit.driven_ring_diffusion_tur_saturation_and_cantelli`.
- **Liu, Gong, & Ueda (2020)** — *Thermodynamic Uncertainty Relation for Arbitrary Initial States*, Phys. Rev. Lett. 125, 160602 (`arXiv:1912.11797`).
  - **Relationship:** `formalizes`
  - **Note:** Finite-time continuous TUR for arbitrary non-stationary initial states (`ContinuousTUR.continuous_stratonovich_tur_arbitrary_init`).
- **Risken (1996)** — *The Fokker-Planck Equation*, 2nd ed., Springer.
  - **Relationship:** `formalizes`
  - **Note:** Explicit integrating-factor stationary periodic ring solution for arbitrary continuous 1D drift (`ContinuousTUR.nonlinearRingNESS`, audited in `ContinuousTURAudit.nonlinearRing_ness_witness`).

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Palomar Challenge: Nonlinear 1D Periodic Fokker–Planck NESS and Driven-Ring Diffusion TUR

Self-contained formal statement file importing **only `Mathlib`**.
`ContinuousTURAudit.Solution` proves these exact declarations from the
`ContinuousTUR` library (built on `Mathlib`, `BrownianMotion`, and
`formal-mathfin v2.1.0`).

The only `sorry`s in this file are the two capstone theorem proofs listed in
`ContinuousTURAudit/comparator.json`:
1. `nonlinearRing_ness_witness`: full stationary Fokker–Planck NESS witness
   for any continuous drift `f` on `[0, L]` (positivity, differentiability,
   normalization, stationary PDE `∂_x (f p - D p') = 0`, and periodicity
   `p(0) = p(L)`).
2. `driven_ring_diffusion_tur_saturation_and_cantelli`: unconditional driven-ring
   diffusion `dX_t = v dt + √(2D) dB_t` establishing exact TUR saturation
   `2 / (σ_dot * T) = Var(J) / 𝔼[J]²` and the Cantelli dissipation floor
   without assuming Fisher-information or linear-response hypotheses.
-/

namespace ContinuousTURAudit

open MeasureTheory

/-- Integrating-factor potential `Φ(x) = (1 / D) ∫₀ˣ f(y) dy`. -/
@[expose] public noncomputable def ringPotential (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / D) * ∫ y in (0 : ℝ)..x, f y

/-- Integrating-factor antiderivative `A(x) = ∫₀ˣ exp(-Φ(y)) dy`. -/
@[expose] public noncomputable def ringInvExpIntegral (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp (-ringPotential D f y)

/-- Unnormalized periodic steady-state density on `[0, L]`. -/
@[expose] public noncomputable def nonlinearRingDensityRaw (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (ringPotential D f x) *
    (Real.exp (ringPotential D f L) -
      ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L) *
        ringInvExpIntegral D f x)

/-- Derivative of `nonlinearRingDensityRaw`. -/
@[expose] public noncomputable def nonlinearRingDensityRawDeriv (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x * nonlinearRingDensityRaw L D f x -
    D * ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L)) / D

/-- Normalization constant `Z = ∫₀ᴸ q(x) dx`. -/
@[expose] public noncomputable def nonlinearRingNorm (L D : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, nonlinearRingDensityRaw L D f x

/-- **Full Stationary Fokker–Planck NESS Witness on `[0, L]` (Arbitrary Continuous Drift).**
For any circumference `L > 0`, diffusivity `D > 0`, and continuous drift `f : ℝ → ℝ`,
the normalized integrating-factor density `p(x) = q(x) / Z` satisfies:
1. Strict positivity `0 < p(x)` on `[0, L]`,
2. Differentiability `HasDerivAt p (p' x) x` everywhere,
3. Unit normalization `∫₀ᴸ p(x) dx = 1`,
4. The stationary Fokker–Planck equation `∂_x (f p - D p') = 0` everywhere, and
5. Periodic boundary condition `p(0) = p(L)`. -/
public theorem nonlinearRing_ness_witness (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let p : ℝ → ℝ := fun x ↦ nonlinearRingDensityRaw L D f x / nonlinearRingNorm L D f
    let p' : ℝ → ℝ := fun x ↦ nonlinearRingDensityRawDeriv L D f x / nonlinearRingNorm L D f
    (∀ x ∈ Set.Icc 0 L, 0 < p x) ∧
    (∀ x, HasDerivAt p (p' x) x) ∧
    (∫ x in (0 : ℝ)..L, p x = 1) ∧
    (∀ x, HasDerivAt (fun y ↦ f y * p y - D * p' y) 0 x) ∧
    (p 0 = p L) := by
  sorry

/-- **Unconditional Driven-Ring Diffusion TUR Saturation and Cantelli Dissipation Floor.**
For the driven overdamped diffusion `dX_t = v dt + √(2D) dB_t` on a ring of
circumference `L > 0` with `D > 0`, `v > 0`, and Brownian increment `ΔB` over
horizon `T > 0` (`𝔼[ΔB] = 0`, `𝔼[ΔB²] = T`), the displacement current
`J(ω) = v * T + √(2D) * ΔB(ω)` and steady-state entropy production rate
`σ_dot = v² / D` satisfy:
1. Exact TUR saturation `2 / (σ_dot * T) = Var(J) / 𝔼[J]²`, and
2. For any failure tolerance `η ∈ (0, 1)` with `Var(J) / (Var(J) + 𝔼[J]²) ≤ η`,
   `μ.real {ω | J ω ≤ 0} ≤ η` and `2 * (1 - η) / (T * η) ≤ σ_dot`. -/
public theorem driven_ring_diffusion_tur_saturation_and_cantelli
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ΔB : Ω → ℝ} (hΔB_meas : Measurable ΔB) (hΔB_mem : MemLp ΔB 2 μ)
    {D v T η : ℝ} (hD : 0 < D) (hv : 0 < v) (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1)
    (hΔB_mean : ∫ ω, ΔB ω ∂μ = 0)
    (hΔB_var : ∫ ω, ΔB ω ^ 2 ∂μ = T)
    (h_cantelli_tol :
      let J : Ω → ℝ := fun ω ↦ v * T + Real.sqrt (2 * D) * ΔB ω
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) /
        ((∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) + (∫ ω, J ω ∂μ) ^ 2) ≤ η) :
    let σ_dot : ℝ := v ^ 2 / D
    let J : Ω → ℝ := fun ω ↦ v * T + Real.sqrt (2 * D) * ΔB ω
    2 / (σ_dot * T) =
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 ∧
    (μ.real {ω | J ω ≤ 0} ≤ η ∧ 2 * (1 - η) / (T * η) ≤ σ_dot) := by
  sorry

end ContinuousTURAudit

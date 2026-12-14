module

import ContinuousTUR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Palomar Solution: Nonlinear 1D Periodic Fokker–Planck NESS and Driven-Ring Diffusion TUR

Imports `ContinuousTUR` (and its `MathFin` / `BrownianMotion` dependencies) to
prove every declaration in `ContinuousTURAudit.Challenge` without incomplete proofs or
custom axioms.
-/

namespace ContinuousTURAudit

open MeasureTheory

@[expose] public noncomputable def ringPotential (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / D) * ∫ y in (0 : ℝ)..x, f y

@[expose] public noncomputable def ringInvExpIntegral (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp (-ringPotential D f y)

@[expose] public noncomputable def nonlinearRingDensityRaw (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (ringPotential D f x) *
    (Real.exp (ringPotential D f L) -
      ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L) *
        ringInvExpIntegral D f x)

@[expose] public noncomputable def nonlinearRingDensityRawDeriv (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x * nonlinearRingDensityRaw L D f x -
    D * ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L)) / D

@[expose] public noncomputable def nonlinearRingNorm (L D : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, nonlinearRingDensityRaw L D f x

public theorem nonlinearRing_ness_witness (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let p : ℝ → ℝ := fun x ↦ nonlinearRingDensityRaw L D f x / nonlinearRingNorm L D f
    let p' : ℝ → ℝ := fun x ↦ nonlinearRingDensityRawDeriv L D f x / nonlinearRingNorm L D f
    (∀ x ∈ Set.Icc 0 L, 0 < p x) ∧
    (∀ x, HasDerivAt p (p' x) x) ∧
    (∫ x in (0 : ℝ)..L, p x = 1) ∧
    (∀ x, HasDerivAt (fun y ↦ f y * p y - D * p' y) 0 x) ∧
    (p 0 = p L) := by
  let N := ContinuousTUR.nonlinearRingNESS L D hL hD f hf
  have hper := ContinuousTUR.nonlinearRingNESS_periodic L D hL hD f hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [N, ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
      ContinuousTUR.nonlinearRingNorm, ContinuousTUR.ringInvExpIntegral,
      ContinuousTUR.ringPotential, nonlinearRingDensityRaw, nonlinearRingNorm,
      ringInvExpIntegral, ringPotential] using N.hp_pos
  · simpa [N, ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
      ContinuousTUR.nonlinearRingDensityRawDeriv, ContinuousTUR.nonlinearRingNorm,
      ContinuousTUR.ringInvExpIntegral, ContinuousTUR.ringPotential,
      nonlinearRingDensityRaw, nonlinearRingDensityRawDeriv, nonlinearRingNorm,
      ringInvExpIntegral, ringPotential] using N.hp_deriv
  · simpa [N, ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
      ContinuousTUR.nonlinearRingNorm, ContinuousTUR.ringInvExpIntegral,
      ContinuousTUR.ringPotential, nonlinearRingDensityRaw, nonlinearRingNorm,
      ringInvExpIntegral, ringPotential] using N.hp_norm
  · simpa [N, ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
      ContinuousTUR.nonlinearRingDensityRawDeriv, ContinuousTUR.nonlinearRingNorm,
      ContinuousTUR.ringInvExpIntegral, ContinuousTUR.ringPotential,
      nonlinearRingDensityRaw, nonlinearRingDensityRawDeriv, nonlinearRingNorm,
      ringInvExpIntegral, ringPotential] using N.hj_zero
  · simpa [N, ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
      ContinuousTUR.nonlinearRingNorm, ContinuousTUR.ringInvExpIntegral,
      ContinuousTUR.ringPotential, nonlinearRingDensityRaw, nonlinearRingNorm,
      ringInvExpIntegral, ringPotential] using hper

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
  intro σ_dot J
  have hΔB_int1 : Integrable ΔB μ := hΔB_mem.integrable (by norm_num)
  have hJ_meas : Measurable J :=
    measurable_const.add (measurable_const.mul hΔB_meas)
  have hJ_mem : MemLp J 2 μ :=
    (memLp_const (v * T)).add (hΔB_mem.const_mul (Real.sqrt (2 * D)))
  have hJ_int1 : Integrable J μ := hJ_mem.integrable (by norm_num)
  have hJ_int2 : Integrable (fun ω ↦ J ω ^ 2) μ := hJ_mem.integrable_sq
  have h_mean : ∫ ω, J ω ∂μ = v * T := by
    have h_add : ∫ ω, J ω ∂μ =
        (∫ _ω : Ω, v * T ∂μ) + ∫ ω, Real.sqrt (2 * D) * ΔB ω ∂μ :=
      integral_add (integrable_const _) (hΔB_int1.const_mul _)
    rw [h_add, integral_const, integral_const_mul, hΔB_mean, mul_zero, add_zero]
    simp [Measure.real]
  have h_var : ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ = 2 * D * T := by
    rw [h_mean]
    have h_sub_eq : (fun ω ↦ (J ω - v * T) ^ 2) =
        fun ω ↦ (2 * D) * ΔB ω ^ 2 := by
      ext ω
      have hsq : Real.sqrt (2 * D) ^ 2 = 2 * D := Real.sq_sqrt (by linarith)
      dsimp [J]
      rw [add_sub_cancel_left, mul_pow, hsq]
    rw [h_sub_eq, integral_const_mul, hΔB_var]
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have h_sat : 2 / (σ_dot * T) =
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 := by
    rw [h_var, h_mean]
    dsimp [σ_dot]
    field_simp [hD_ne, hT_ne, hv_ne]
  refine ⟨h_sat, ?_⟩
  have hmean_pos : 0 < ∫ ω, J ω ∂μ := by
    rw [h_mean]
    exact mul_pos hv hT
  have h_prob : μ.real {ω | J ω ≤ 0} ≤ η :=
    (ContinuousTUR.cantelli_nonpos_le hJ_meas hJ_int1 hJ_int2 hmean_pos).trans h_cantelli_tol
  refine ⟨h_prob, ?_⟩
  set V := ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ
  set E2 := (∫ ω, J ω ∂μ) ^ 2
  have hV_nonneg : 0 ≤ V := integral_nonneg fun ω ↦ sq_nonneg _
  have hE2_pos : 0 < E2 := sq_pos_of_pos hmean_pos
  have hVE_pos : 0 < V + E2 := add_pos_of_nonneg_of_pos hV_nonneg hE2_pos
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  have h_cross : V ≤ η * (V + E2) := (div_le_iff₀ hVE_pos).mp h_cantelli_tol
  have h_VE : (1 - η) * V ≤ η * E2 := by linarith
  have h_ratio : V / E2 ≤ η / (1 - η) := by
    rw [div_le_div_iff₀ hE2_pos h1η_pos]
    linarith
  have h_chain : 2 / (σ_dot * T) ≤ η / (1 - η) := h_sat ▸ h_ratio
  have hσ_pos : 0 < σ_dot := div_pos (sq_pos_of_ne_zero hv_ne) hD
  have hσT_pos : 0 < σ_dot * T := mul_pos hσ_pos hT
  have h_mul : 2 * (1 - η) ≤ η * (σ_dot * T) := by
    have h1 := (div_le_div_iff₀ hσT_pos h1η_pos).mp h_chain
    linarith
  have hTη_pos : 0 < T * η := mul_pos hT hη0
  rw [div_le_iff₀ hTη_pos]
  linarith

end ContinuousTURAudit

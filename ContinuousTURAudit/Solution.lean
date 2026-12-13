module

import ContinuousTUR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic

/-!
# Palomar Solution: Continuous-Time TUR, Cantelli Floor, and Periodic Ring NESS

Imports `ContinuousTUR` (and its `MathFin` / `BrownianMotion` dependencies) to
prove every declaration in `ContinuousTURAudit.Challenge` without placeholders or
custom axioms.
-/

namespace ContinuousTURAudit

open MeasureTheory ProbabilityTheory

public theorem cantelli_tail_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X)
    (hInt1 : Integrable X μ) (hInt2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    {a : ℝ} (ha : 0 < a) :
    let m := ∫ ω, X ω ∂μ
    let v := ∫ ω, (X ω - m) ^ 2 ∂μ
    μ.real {ω | X ω - m ≤ -a} ≤ v / (v + a ^ 2) :=
  ContinuousTUR.cantelli_tail_bound hX hInt1 hInt2 ha

public theorem cantelli_nonpos_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X)
    (hInt1 : Integrable X μ) (hInt2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    (hm_pos : 0 < ∫ ω, X ω ∂μ) :
    let m := ∫ ω, X ω ∂μ
    let v := ∫ ω, (X ω - m) ^ 2 ∂μ
    μ.real {ω | X ω ≤ 0} ≤ v / (v + m ^ 2) :=
  ContinuousTUR.cantelli_nonpos_le hX hInt1 hInt2 hm_pos

public theorem path_kl_nonneg_of_unit_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_pos : ∀ᵐ ω ∂μ, 0 < Z ω)
    (hZ_int : Integrable Z μ) (hZ_one : ∫ ω, Z ω ∂μ = 1)
    (hlog_int : Integrable (fun ω ↦ Real.log (Z ω)) μ) :
    0 ≤ - ∫ ω, Real.log (Z ω) ∂μ :=
  ContinuousTUR.path_kl_nonneg_of_unit_density hZ_pos hZ_int hZ_one hlog_int

public theorem cramer_rao_of_zero_mean_score
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J S : Ω → ℝ}
    (hJ : MemLp J 2 μ) (hS : MemLp S 2 μ)
    (hS_mean : ∫ ω, S ω ∂μ = 0)
    (hS_sq_pos : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    (∫ ω, J ω * S ω ∂μ) ^ 2 / (∫ ω, S ω ^ 2 ∂μ) ≤
      ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ :=
  ContinuousTUR.cramer_rao_of_zero_mean_score hJ hS hS_mean hS_sq_pos

public theorem abstract_tur_cantelli_floor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J S : Ω → ℝ} (hJ_meas : Measurable J) (hJ : MemLp J 2 μ) (hS : MemLp S 2 μ)
    (hS_mean : ∫ ω, S ω ∂μ = 0)
    (hmean_pos : 0 < ∫ ω, J ω ∂μ)
    {σ_dot τ η : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < τ) (hη0 : 0 < η) (hη1 : η < 1)
    (hF_pos : 0 < ∫ ω, S ω ^ 2 ∂μ)
    (hF_le : ∫ ω, S ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * τ)
    (hresp : |∫ ω, J ω ∂μ| ≤ |∫ ω, J ω * S ω ∂μ|)
    (h_cantelli_tol :
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) /
        ((∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) + (∫ ω, J ω ∂μ) ^ 2) ≤ η) :
    μ.real {ω | J ω ≤ 0} ≤ η ∧ 2 * (1 - η) / (τ * η) ≤ σ_dot := by
  have hInt1 : Integrable J μ := hJ.integrable (by norm_num)
  have hInt2 : Integrable (fun ω ↦ J ω ^ 2) μ := hJ.integrable_sq
  have h_prob : μ.real {ω | J ω ≤ 0} ≤ η :=
    (ContinuousTUR.cantelli_nonpos_le hJ_meas hInt1 hInt2 hmean_pos).trans h_cantelli_tol
  refine ⟨h_prob, ?_⟩
  set F := ∫ ω, S ω ^ 2 ∂μ
  set V := ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ
  set m := ∫ ω, J ω ∂μ
  have hCR : (∫ ω, J ω * S ω ∂μ) ^ 2 / F ≤ V :=
    ContinuousTUR.cramer_rao_of_zero_mean_score hJ hS hS_mean hF_pos
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hmean_pos
  have hresp_sq : m ^ 2 ≤ (∫ ω, J ω * S ω ∂μ) ^ 2 := by
    rw [← sq_abs m, ← sq_abs (∫ ω, J ω * S ω ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg m) hresp 2
  have h_mid : m ^ 2 / F ≤ V :=
    (div_le_div_of_nonneg_right hresp_sq hF_pos.le).trans hCR
  have h_step1 : 2 / (σ_dot * τ) ≤ 1 / F := by
    have hστ_pos : 0 < σ_dot * τ := mul_pos hσ hτ
    rw [div_le_div_iff₀ hστ_pos hF_pos]
    linarith
  have h_step2 : 1 / F ≤ V / m ^ 2 := by
    rw [div_le_div_iff₀ hF_pos hm2_pos]
    have h_mul : m ^ 2 ≤ V * F := (div_le_iff₀ hF_pos).mp h_mid
    linarith
  have h_tur : 2 / (σ_dot * τ) ≤ V / m ^ 2 := h_step1.trans h_step2
  have hV_nonneg : 0 ≤ V := integral_nonneg fun ω ↦ sq_nonneg _
  have hVE_pos : 0 < V + m ^ 2 := add_pos_of_nonneg_of_pos hV_nonneg hm2_pos
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  have h_cross : V ≤ η * (V + m ^ 2) := (div_le_iff₀ hVE_pos).mp h_cantelli_tol
  have h_VE : (1 - η) * V ≤ η * m ^ 2 := by linarith
  have h_ratio : V / m ^ 2 ≤ η / (1 - η) := by
    rw [div_le_div_iff₀ hm2_pos h1η_pos]
    linarith
  have h_chain : 2 / (σ_dot * τ) ≤ η / (1 - η) := h_tur.trans h_ratio
  have hστ_pos : 0 < σ_dot * τ := mul_pos hσ hτ
  have h_mul : 2 * (1 - η) ≤ η * (σ_dot * τ) := by
    have h1 := (div_le_div_iff₀ hστ_pos h1η_pos).mp h_chain
    linarith
  have hτη_pos : 0 < τ * η := mul_pos hτ hη0
  rw [div_le_iff₀ hτη_pos]
  linarith

@[expose] public noncomputable def ringPotential (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / D) * ∫ y in (0 : ℝ)..x, f y

@[expose] public noncomputable def ringInvExpIntegral (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp (-ringPotential D f y)

@[expose] public noncomputable def nonlinearRingDensityRaw (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (ringPotential D f x) *
    (Real.exp (ringPotential D f L) -
      ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L) *
        ringInvExpIntegral D f x)

@[expose] public noncomputable def nonlinearRingNorm (L D : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, nonlinearRingDensityRaw L D f x

public theorem nonlinearRing_periodic_density (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (f : ℝ → ℝ) (hf : Continuous f) :
    nonlinearRingDensityRaw L D f 0 / nonlinearRingNorm L D f =
      nonlinearRingDensityRaw L D f L / nonlinearRingNorm L D f := by
  have h := ContinuousTUR.nonlinearRingNESS_periodic L D hL hD f hf
  simpa [ContinuousTUR.nonlinearRingNESS, ContinuousTUR.nonlinearRingDensityRaw,
    ContinuousTUR.nonlinearRingNorm, ContinuousTUR.ringInvExpIntegral,
    ContinuousTUR.ringPotential, nonlinearRingDensityRaw, nonlinearRingNorm,
    ringInvExpIntegral, ringPotential] using h

end ContinuousTURAudit

module

public import MathFin.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFin.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
public import MathFin.Probability.Brownian.Ito.ItoDriftExpectation
public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import MathFin.Probability.Brownian.Ito.ItoIntegralCovariation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic

/-!
# Path-Space Girsanov Perturbations, Fisher Information, and Cramér–Rao

Connects `MathFin`'s bounded-drift Girsanov theory (`GirsanovFiltered.lean`,
`GirsanovAdaptedTheta.lean`) and `L²` Itô integrals (`itoIntegralCLM`,
`variance_itoIntegralCLM`) to the path-space Cramér–Rao inequality used in
continuous-time TUR proofs.

## Main results

* `girsanov_bounded_adapted_brownian`: bounded adapted path-continuous drift `θ`
  induces a Girsanov measure `Q` under which `B^θ` is `IsBrownianOn Q T`.
* `girsanov_bounded_predictable_brownian`: bounded predictable drift `θ` yields
  a genuine continuous `Q`-Brownian motion `IsBrownianReal`.
* `path_kl_nonneg_of_unit_density`: non-negativity of path-space relative
  entropy `- ∫ log Z dμ ≥ 0` for unit-expectation RN densities `Z`.
* `cramer_rao_of_zero_mean_score`: for any `J, S ∈ L²(μ)` with `𝔼[S] = 0` and
  `0 < 𝔼[S²]`, `(𝔼[J S])² / 𝔼[S²] ≤ ∫ (J - 𝔼[J])² dμ` (the variance of `J`).
* `ito_score_mean_zero`: every `L²` Itô integral `itoIntegralCLM hB T hBmeas gfx`
  is a valid zero-mean score on path space.
* `ito_score_fisher_eq_norm_sq`: Itô-isometry Fisher information identity
  `∫ (itoIntegralCLM hB T hBmeas gfx)² dμ = ‖gfx‖²`.
* `ito_score_fisher_le_of_norm_sq`: Fisher upper bound `∫ S² dμ ≤ ½ σ_dot * τ`
  from the `L²(trimMeasure τ)` norm bound `‖gfx‖² ≤ ½ σ_dot * τ`.
* `girsanov_cramer_rao_ito_score`: specializes `cramer_rao_of_zero_mean_score`
  to the Girsanov score `S = itoIntegralCLM hB T hBmeas gfx`.
-/

namespace ContinuousTUR

open MeasureTheory ProbabilityTheory Filter MathFin
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIsometryAdapted
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralCovariation
open scoped NNReal ENNReal

/-- **Bounded-adapted Girsanov measure change.**
For a bounded, adapted, path-continuous drift `θ`, the drift-corrected process
`BthetaCont B θ` is `IsBrownianOn` `[0, T]` under the Girsanov measure
`Q = μ.withDensity (fun ω ↦ ENNReal.ofReal (contDoleansExp ...))`. -/
public theorem girsanov_bounded_adapted_brownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {θ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[(natFiltration hBmeas t : MeasurableSpace Ω)] (θ t))
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ θ s ω))
    {C : ℝ} (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    IsBrownianOn
      (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (itoIntCont hB hBmeas hadap hcont hbdd T) θ T ω))
      T (BthetaCont B θ) :=
  Btheta_isBrownianOn_adapted hB hBmeas hadap hcont hbdd T

/-- **Bounded-predictable Girsanov Brownian motion.**
If `B` has `μ`-a.e. continuous paths and `θ` is bounded and strongly predictable,
then under `Q = μ.withDensity (ENNReal.ofReal ∘ ZTpred ...)`, `BthetaPred` is
a genuine continuous `Q`-Brownian motion (`IsBrownianReal`). -/
public theorem girsanov_bounded_predictable_brownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ B t ω)
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    {C : ℝ} (hbdd : ∀ t ω, |θ t ω| ≤ C) (T : ℝ≥0) :
    IsBrownianReal
      (BthetaPred (μ := μ) T hBmeas hpred hbdd)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω)) :=
  Btheta_isBrownianReal_predictable_of_bdd hB hBmeas hcont hpred hbdd T

/-- **Path-space relative entropy non-negativity (Gibbs' inequality for RN densities).** -/
public theorem path_kl_nonneg_of_unit_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_pos : ∀ᵐ ω ∂μ, 0 < Z ω)
    (hZ_int : Integrable Z μ) (hZ_one : ∫ ω, Z ω ∂μ = 1)
    (hlog_int : Integrable (fun ω ↦ Real.log (Z ω)) μ) :
    0 ≤ - ∫ ω, Real.log (Z ω) ∂μ := by
  have h_pt : (fun ω ↦ 1 - Z ω) ≤ᵐ[μ] (fun ω ↦ - Real.log (Z ω)) := by
    filter_upwards [hZ_pos] with ω hω
    have hexp : Real.log (Z ω) + 1 ≤ Z ω := by
      simpa [Real.exp_log hω] using Real.add_one_le_exp (Real.log (Z ω))
    linarith
  have h_one_sub_int : Integrable (fun ω ↦ 1 - Z ω) μ :=
    (integrable_const (1 : ℝ)).sub hZ_int
  have h_mono := MeasureTheory.integral_mono_ae h_one_sub_int hlog_int.neg h_pt
  have h_lhs : ∫ ω, (1 - Z ω) ∂μ = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hZ_int, hZ_one]
    simp [Measure.real]
  rw [h_lhs] at h_mono
  simpa [integral_neg] using h_mono

/-- **Abstract Path-Space Cramér–Rao Inequality.**
For any observable `J` and zero-mean score `S` with finite second moments and
`0 < ∫ ω, S ω ^ 2 ∂μ`:
`(∫ ω, J ω * S ω ∂μ) ^ 2 / (∫ ω, S ω ^ 2 ∂μ) ≤ ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ`. -/
public theorem cramer_rao_of_zero_mean_score
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J S : Ω → ℝ}
    (hJ : MemLp J 2 μ) (hS : MemLp S 2 μ)
    (hS_mean : ∫ ω, S ω ∂μ = 0)
    (hS_sq_pos : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    (∫ ω, J ω * S ω ∂μ) ^ 2 / (∫ ω, S ω ^ 2 ∂μ) ≤
      ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ := by
  set m := ∫ ω, J ω ∂μ
  set Jc : Ω → ℝ := fun ω ↦ J ω - m
  have hJc : MemLp Jc 2 μ := hJ.sub (memLp_const m)
  have hJc_sq : Integrable (fun ω ↦ Jc ω ^ 2) μ := hJc.integrable_sq
  have hS_sq : Integrable (fun ω ↦ S ω ^ 2) μ := hS.integrable_sq
  have hJcS : Integrable (fun ω ↦ Jc ω * S ω) μ := hJc.integrable_mul hS
  have hJS : Integrable (fun ω ↦ J ω * S ω) μ := hJ.integrable_mul hS
  have hS_int : Integrable S μ := hS.integrable (by norm_num)
  have h_cross_eq : ∫ ω, J ω * S ω ∂μ = ∫ ω, Jc ω * S ω ∂μ := by
    have h_split : (fun ω ↦ Jc ω * S ω) = fun ω ↦ J ω * S ω - m * S ω := by
      ext ω; dsimp [Jc]; ring
    rw [h_split, integral_sub hJS (hS_int.const_mul m), integral_const_mul, hS_mean,
      mul_zero, sub_zero]
  set c : ℝ := ∫ ω, Jc ω * S ω ∂μ
  set F : ℝ := ∫ ω, S ω ^ 2 ∂μ
  set V : ℝ := ∫ ω, Jc ω ^ 2 ∂μ
  have h_quad : ∀ t : ℝ, 0 ≤ V - 2 * t * c + t ^ 2 * F := by
    intro t
    have h_eq : (fun ω ↦ (Jc ω - t * S ω) ^ 2) =
        fun ω ↦ Jc ω ^ 2 - 2 * t * (Jc ω * S ω) + t ^ 2 * S ω ^ 2 := by
      ext ω; ring
    have h_nonneg : 0 ≤ ∫ ω, (Jc ω - t * S ω) ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have h_sub : ∫ ω, (Jc ω ^ 2 - 2 * t * (Jc ω * S ω)) ∂μ =
        V - 2 * t * c := by
      rw [integral_sub hJc_sq (hJcS.const_mul (2 * t)), integral_const_mul]
    have h_add : ∫ ω, (Jc ω ^ 2 - 2 * t * (Jc ω * S ω) + t ^ 2 * S ω ^ 2) ∂μ =
        (∫ ω, (Jc ω ^ 2 - 2 * t * (Jc ω * S ω)) ∂μ) + ∫ ω, (t ^ 2 * S ω ^ 2) ∂μ :=
      integral_add (hJc_sq.sub (hJcS.const_mul (2 * t))) (hS_sq.const_mul (t ^ 2))
    rw [h_eq] at h_nonneg
    rw [h_add, h_sub, integral_const_mul] at h_nonneg
    exact h_nonneg
  have h_at : 0 ≤ V - 2 * (c / F) * c + (c / F) ^ 2 * F := h_quad (c / F)
  have hF_ne : F ≠ 0 := ne_of_gt hS_sq_pos
  have h_alg : V - 2 * (c / F) * c + (c / F) ^ 2 * F = V - c ^ 2 / F := by
    field_simp [hF_ne]; ring
  rw [h_alg] at h_at
  rw [h_cross_eq]
  linarith

/-- **Itô Integral Score Has Mean Zero.**
Every `L²` Itô integral `itoIntegralCLM hB T hBmeas gfx` has zero expectation
under `μ`, making it a valid path-space score function. -/
public theorem ito_score_mean_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas)) :
    ∫ ω, (itoIntegralCLM hB T hBmeas gfx) ω ∂μ = 0 :=
  integral_itoIntegralCLM hB T hBmeas gfx

/-- **Itô-Isometry Fisher Information Identity.**
The Fisher information `∫ ω, (itoIntegralCLM hB T hBmeas gfx) ω ^ 2 ∂μ` of any
`L²` Itô score equals the squared `L²(trimMeasure T)` norm `‖gfx‖ ^ 2`. -/
public theorem ito_score_fisher_eq_norm_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas)) :
    ∫ ω, (itoIntegralCLM hB T hBmeas gfx) ω ^ 2 ∂μ = ‖gfx‖ ^ 2 :=
  variance_itoIntegralCLM hB T hBmeas gfx

/-- **Fisher Information Upper Bound from Score Integrand Norm.**
If `‖gfx‖ ^ 2 ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ)`, then the path-space Fisher
information satisfies `∫ S² dμ ≤ ½ σ_dot * τ`. -/
public theorem ito_score_fisher_le_of_norm_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (τ : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) τ hBmeas))
    {σ_dot : ℝ} (hnorm : ‖gfx‖ ^ 2 ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ)) :
    ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ) := by
  rw [ito_score_fisher_eq_norm_sq hB hBmeas τ gfx]
  exact hnorm

/-- **Girsanov–Itô Cramér–Rao Bound.**
For any `L²(μ)` path observable `J` and any `L²` Itô score
`S = itoIntegralCLM hB T hBmeas gfx` with positive Fisher information
`F = ∫ ω, S ω ^ 2 ∂μ > 0`, the squared response sensitivity `(𝔼[J S])²`
satisfies `(𝔼[J S])² / F ≤ ∫ (J - 𝔼[J])² dμ`. -/
public theorem girsanov_cramer_rao_ito_score
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas))
    {J : Ω → ℝ} (hJ : MemLp J 2 μ)
    (hF_pos : 0 < ∫ ω, (itoIntegralCLM hB T hBmeas gfx) ω ^ 2 ∂μ) :
    (∫ ω, J ω * (itoIntegralCLM hB T hBmeas gfx) ω ∂μ) ^ 2 /
        (∫ ω, (itoIntegralCLM hB T hBmeas gfx) ω ^ 2 ∂μ) ≤
      ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ :=
  cramer_rao_of_zero_mean_score hJ (Lp.memLp _) (ito_score_mean_zero hB hBmeas T gfx) hF_pos

end ContinuousTUR

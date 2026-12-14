module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

namespace ContinuousTURAudit

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

public theorem predictable_le_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ) :
    𝓕.predictable ≤ Prod.instMeasurableSpace := by
  unfold Filtration.predictable
  apply MeasurableSpace.generateFrom_le
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

@[expose] public noncomputable def brownianFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B fun t ↦ (hB t).stronglyMeasurable

@[expose] public noncomputable def integrandMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) (T : ℝ≥0) :=
  (((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Set.Ioc 0 T)).prod μ).trim
    (predictable_le_prod (brownianFiltration B hB))

@[expose] public def IsItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) (T : ℝ≥0)
    (I : Lp ℝ 2 (integrandMeasure μ B hB T) →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ F : Set Ω,
    MeasurableSet[brownianFiltration B hB s] F →
    ∀ φ : Lp ℝ 2 (integrandMeasure μ B hB T),
      ⇑φ =ᵐ[integrandMeasure μ B hB T] (Set.Ioc s t ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) →
      ⇑(I φ) =ᵐ[μ] F.indicator fun ω ↦ B t ω - B s ω

section StochasticTUR
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
include hB hBmeas
public theorem girsanov_cramer_rao_ito_score (τ : ℝ≥0) {I : Lp ℝ 2 (integrandMeasure μ B hBmeas τ) →L[ℝ] Lp ℝ 2 μ} (hI : IsItoIntegral μ B hBmeas τ I) (gfx : Lp ℝ 2 (integrandMeasure μ B hBmeas τ)) {J : Ω → ℝ} (hJ : MemLp J 2 μ) (hF_pos : 0 < ∫ ω, (I gfx) ω ^ 2 ∂μ) : (∫ ω, J ω * (I gfx) ω ∂μ) ^ 2 / (∫ ω, (I gfx) ω ^ 2 ∂μ) ≤ (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) := by
  sorry

public theorem continuous_stratonovich_tur_of_score (τ : ℝ≥0) {I : Lp ℝ 2 (integrandMeasure μ B hBmeas τ) →L[ℝ] Lp ℝ 2 μ} (hI : IsItoIntegral μ B hBmeas τ I) (gfx : Lp ℝ 2 (integrandMeasure μ B hBmeas τ)) {J : Ω → ℝ} (hJ : MemLp J 2 μ) (hmean_ne : ∫ ω, J ω ∂μ ≠ 0) {σ_dot : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ)) (hF_pos : 0 < ∫ ω, (I gfx) ω ^ 2 ∂μ) (hF_le : ∫ ω, (I gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ)) (hresp : |∫ ω, J ω ∂μ| ≤ |∫ ω, J ω * (I gfx) ω ∂μ|) : 2 / (σ_dot * (τ : ℝ)) ≤ (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 := by
  sorry

public theorem continuous_stratonovich_tur_arbitrary_init (τ : ℝ≥0) {I : Lp ℝ 2 (integrandMeasure μ B hBmeas τ) →L[ℝ] Lp ℝ 2 μ} (hI : IsItoIntegral μ B hBmeas τ I) (gfx : Lp ℝ 2 (integrandMeasure μ B hBmeas τ)) {J : Ω → ℝ} (hJ : MemLp J 2 μ) {σ_dot j_inst : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ)) (hj_ne : j_inst ≠ 0) (hF_pos : 0 < ∫ ω, (I gfx) ω ^ 2 ∂μ) (hF_le : ∫ ω, (I gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ)) (hresp : |(τ : ℝ) * j_inst| ≤ |∫ ω, J ω * (I gfx) ω ∂μ|) : 2 / (σ_dot * (τ : ℝ)) ≤ (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / ((τ : ℝ) * j_inst) ^ 2 := by
  sorry

public theorem stratonovich_tur_cantelli_floor (τ : ℝ≥0) {I : Lp ℝ 2 (integrandMeasure μ B hBmeas τ) →L[ℝ] Lp ℝ 2 μ} (hI : IsItoIntegral μ B hBmeas τ I) (gfx : Lp ℝ 2 (integrandMeasure μ B hBmeas τ)) {J : Ω → ℝ} (hJ : MemLp J 2 μ) (hJ_meas : Measurable J) (hmean_pos : 0 < ∫ ω, J ω ∂μ) {σ_dot η : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ)) (hη0 : 0 < η) (hη1 : η < 1) (hF_pos : 0 < ∫ ω, (I gfx) ω ^ 2 ∂μ) (hF_le : ∫ ω, (I gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ)) (hresp : |∫ ω, J ω ∂μ| ≤ |∫ ω, J ω * (I gfx) ω ∂μ|) (h_cantelli_tol : (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / ((∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) + (∫ ω, J ω ∂μ) ^ 2) ≤ η) : μ.real {ω | J ω ≤ 0} ≤ η ∧ 2 * (1 - η) / ((τ : ℝ) * η) ≤ σ_dot := by
  sorry

public theorem ring_ness_tur_saturation (L D v : ℝ) (hL : 0 < L) (hD : 0 < D) (hv : v ≠ 0) (T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    let σ_dot : ℝ := v ^ 2 / D
    let J : Ω → ℝ := fun ω ↦ v * (T : ℝ) + Real.sqrt (2 * D) * (B T ω - B 0 ω)
    2 / (σ_dot * (T : ℝ)) = (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 := by
  sorry

end StochasticTUR
end ContinuousTURAudit

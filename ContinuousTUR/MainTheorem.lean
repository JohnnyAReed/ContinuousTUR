module

public import ContinuousTUR.Stratonovich
public import ContinuousTUR.GirsanovFisher
public import ContinuousTUR.FokkerPlanckNESS
public import ContinuousTUR.Cantelli

/-!
# Main Theorems: Continuous Stratonovich TUR and Cantelli Dissipation Floor

Combines `Stratonovich.lean`, `GirsanovFisher.lean`, `FokkerPlanckNESS.lean`,
and `Cantelli.lean` to prove:

1. `continuous_stratonovich_tur_of_score`: the continuous-time Thermodynamic
   Uncertainty Relation `2 / (σ_dot * τ) ≤ Var(J) / 𝔼[J]²` derived from the
   Girsanov–Itô path-space Cramér–Rao bound.
2. `continuous_stratonovich_tur_arbitrary_init`: the Liu–Gong–Ueda finite-time
   TUR for arbitrary initial states, replacing `𝔼[J]` with `τ * j_inst`.
3. `stratonovich_tur_cantelli_floor`: coupling the continuous TUR with
   Cantelli's one-sided inequality to yield the dissipation floor
   `2 * (1 - η) / (τ * η) ≤ σ_dot`.
4. `ring_ness_tur_saturation`: unconditional instantiation on the solved 1D
   driven ring `constantDriftRingNESS`, proving that the Gaussian current
   `J = X_T - X_0` of `dX_t = v dt + √(2D) dB_t` **saturates** the continuous
   TUR `2 / (σ_dot * T) = Var(J) / 𝔼[J]²` with equality.
-/

namespace ContinuousTUR

open MeasureTheory ProbabilityTheory Filter MathFin
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIsometryAdapted
open scoped NNReal

/-- **Continuous-Time Thermodynamic Uncertainty Relation (Girsanov–Cramér–Rao Route).**
Let `J ∈ L²(μ)` be an empirical Stratonovich current with `𝔼[J] ≠ 0`, and let
`S = itoIntegralCLM hB τ hBmeas gfx` be the Girsanov–Itô score of a steady-state
virtual perturbation satisfying:
* Fisher information bound `0 < ∫ S² dμ ≤ ½ σ_dot * τ`, and
* Linear-response scaling `|∫ J * S dμ| ≥ |∫ J dμ|`.
Then `2 / (σ_dot * τ) ≤ (∫ (J - 𝔼[J])² dμ) / (∫ J dμ)²`. -/
public theorem continuous_stratonovich_tur_of_score
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (τ : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) τ hBmeas))
    {J : Ω → ℝ} (hJ : MemLp J 2 μ)
    (hmean_ne : ∫ ω, J ω ∂μ ≠ 0)
    {σ_dot : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ))
    (hF_pos : 0 < ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ)
    (hF_le : ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ))
    (hresp : |∫ ω, J ω ∂μ| ≤ |∫ ω, J ω * (itoIntegralCLM hB τ hBmeas gfx) ω ∂μ|) :
    2 / (σ_dot * (τ : ℝ)) ≤
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 := by
  set S := ⇑(itoIntegralCLM hB τ hBmeas gfx)
  set F := ∫ ω, S ω ^ 2 ∂μ
  set V := ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ
  set m := ∫ ω, J ω ∂μ
  have hCR : (∫ ω, J ω * S ω ∂μ) ^ 2 / F ≤ V :=
    girsanov_cramer_rao_ito_score hB hBmeas τ gfx hJ hF_pos
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hmean_ne
  have hresp_sq : m ^ 2 ≤ (∫ ω, J ω * S ω ∂μ) ^ 2 := by
    rw [← sq_abs m, ← sq_abs (∫ ω, J ω * S ω ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg m) hresp 2
  have h_mid : m ^ 2 / F ≤ V :=
    (div_le_div_of_nonneg_right hresp_sq hF_pos.le).trans hCR
  have h_step1 : 2 / (σ_dot * (τ : ℝ)) ≤ 1 / F := by
    have hστ_pos : 0 < σ_dot * (τ : ℝ) := mul_pos hσ hτ
    rw [div_le_div_iff₀ hστ_pos hF_pos]
    linarith
  have h_step2 : 1 / F ≤ V / m ^ 2 := by
    rw [div_le_div_iff₀ hF_pos hm2_pos]
    have h_mul : m ^ 2 ≤ V * F := (div_le_iff₀ hF_pos).mp h_mid
    linarith
  exact h_step1.trans h_step2

/-- **Finite-Time Continuous TUR for Arbitrary Initial States (Liu–Gong–Ueda Form).**
When the system is not initialized in a steady state, replacing `∫ J dμ` in the
linear-response identity by `τ * j_inst` (final-time instantaneous current)
yields `2 / (σ_dot * τ) ≤ Var(J) / (τ * j_inst)²`. -/
public theorem continuous_stratonovich_tur_arbitrary_init
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (τ : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) τ hBmeas))
    {J : Ω → ℝ} (hJ : MemLp J 2 μ)
    {σ_dot j_inst : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ)) (hj_ne : j_inst ≠ 0)
    (hF_pos : 0 < ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ)
    (hF_le : ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ))
    (hresp : |(τ : ℝ) * j_inst| ≤ |∫ ω, J ω * (itoIntegralCLM hB τ hBmeas gfx) ω ∂μ|) :
    2 / (σ_dot * (τ : ℝ)) ≤
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / ((τ : ℝ) * j_inst) ^ 2 := by
  set S := ⇑(itoIntegralCLM hB τ hBmeas gfx)
  set F := ∫ ω, S ω ^ 2 ∂μ
  set V := ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ
  have hCR : (∫ ω, J ω * S ω ∂μ) ^ 2 / F ≤ V :=
    girsanov_cramer_rao_ito_score hB hBmeas τ gfx hJ hF_pos
  have hτj_ne : (τ : ℝ) * j_inst ≠ 0 := mul_ne_zero (ne_of_gt hτ) hj_ne
  have hτj2_pos : 0 < ((τ : ℝ) * j_inst) ^ 2 := sq_pos_of_ne_zero hτj_ne
  have hresp_sq : ((τ : ℝ) * j_inst) ^ 2 ≤ (∫ ω, J ω * S ω ∂μ) ^ 2 := by
    rw [← sq_abs ((τ : ℝ) * j_inst), ← sq_abs (∫ ω, J ω * S ω ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hresp 2
  have h_mid : ((τ : ℝ) * j_inst) ^ 2 / F ≤ V :=
    (div_le_div_of_nonneg_right hresp_sq hF_pos.le).trans hCR
  have h_step1 : 2 / (σ_dot * (τ : ℝ)) ≤ 1 / F := by
    have hστ_pos : 0 < σ_dot * (τ : ℝ) := mul_pos hσ hτ
    rw [div_le_div_iff₀ hστ_pos hF_pos]
    linarith
  have h_step2 : 1 / F ≤ V / ((τ : ℝ) * j_inst) ^ 2 := by
    rw [div_le_div_iff₀ hF_pos hτj2_pos]
    have h_mul : ((τ : ℝ) * j_inst) ^ 2 ≤ V * F := (div_le_iff₀ hF_pos).mp h_mid
    linarith
  exact h_step1.trans h_step2

/-- **Continuous TUR–Cantelli Dissipation Floor.**
Couples `continuous_stratonovich_tur_of_score` with `cantelli_nonpos_le`:
if the retention current `J` has positive mean `0 < 𝔼[J]` and satisfies the
Cantelli tolerance `V / (V + 𝔼[J]²) ≤ η` with `0 < η < 1`, then
`μ.real {ω | J ω ≤ 0} ≤ η` and `2 * (1 - η) / (τ * η) ≤ σ_dot`. -/
public theorem stratonovich_tur_cantelli_floor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (τ : ℝ≥0) (gfx : Lp ℝ 2 (trimMeasure (μ := μ) τ hBmeas))
    {J : Ω → ℝ} (hJ_meas : Measurable J) (hJ : MemLp J 2 μ)
    (hmean_pos : 0 < ∫ ω, J ω ∂μ)
    {σ_dot η : ℝ} (hσ : 0 < σ_dot) (hτ : 0 < (τ : ℝ)) (hη0 : 0 < η) (hη1 : η < 1)
    (hF_pos : 0 < ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ)
    (hF_le : ∫ ω, (itoIntegralCLM hB τ hBmeas gfx) ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) * σ_dot * (τ : ℝ))
    (hresp : |∫ ω, J ω ∂μ| ≤ |∫ ω, J ω * (itoIntegralCLM hB τ hBmeas gfx) ω ∂μ|)
    (h_cantelli_tol :
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) /
        ((∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) + (∫ ω, J ω ∂μ) ^ 2) ≤ η) :
    μ.real {ω | J ω ≤ 0} ≤ η ∧ 2 * (1 - η) / ((τ : ℝ) * η) ≤ σ_dot := by
  have hInt1 : Integrable J μ := hJ.integrable (by norm_num)
  have hInt2 : Integrable (fun ω ↦ J ω ^ 2) μ := hJ.integrable_sq
  have h_prob : μ.real {ω | J ω ≤ 0} ≤ η :=
    (cantelli_nonpos_le hJ_meas hInt1 hInt2 hmean_pos).trans h_cantelli_tol
  refine ⟨h_prob, ?_⟩
  have h_tur := continuous_stratonovich_tur_of_score hB hBmeas τ gfx hJ
    (ne_of_gt hmean_pos) hσ hτ hF_pos hF_le hresp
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
  have h_chain : 2 / (σ_dot * (τ : ℝ)) ≤ η / (1 - η) := h_tur.trans h_ratio
  have hστ_pos : 0 < σ_dot * (τ : ℝ) := mul_pos hσ hτ
  have h_mul : 2 * (1 - η) ≤ η * (σ_dot * (τ : ℝ)) := by
    have h1 := (div_le_div_iff₀ hστ_pos h1η_pos).mp h_chain
    linarith
  have hτη_pos : 0 < (τ : ℝ) * η := mul_pos hτ hη0
  rw [div_le_iff₀ hτη_pos]
  linarith

/-- **Unconditional Solved NESS Witness: Exact TUR Saturation on the Driven Ring.**
For the driven diffusion `X_t = X_0 + v t + √(2D) B_t` on `constantDriftRingNESS L D v`,
the empirical displacement current `J(ω) = X_T(ω) - X_0(ω) = v T + √(2D) (B_T ω - B_0 ω)`
has mean `v T`, variance `2 D T`, and **saturates** the continuous Stratonovich TUR
with equality: `2 / (σ_dot * T) = Var(J) / 𝔼[J]²` where `σ_dot = v² / D`. -/
public theorem ring_ness_tur_saturation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (L D v : ℝ) (hL : 0 < L) (hD : 0 < D) (hv : v ≠ 0)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    let N := constantDriftRingNESS L D v hL hD
    let J : Ω → ℝ := fun ω ↦ v * (T : ℝ) + Real.sqrt (2 * D) * (B T ω - B 0 ω)
    2 / (N.entropyProdRate * (T : ℝ)) =
      (∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ) / (∫ ω, J ω ∂μ) ^ 2 := by
  intro N J
  have hB_diff_mean : ∫ ω, (B T ω - B 0 ω) ∂μ = 0 := by
    have h := ((hB.isFilteredPreBrownian hBmeas).hasLaw_sub T 0).integral_eq
    rwa [integral_id_gaussianReal] at h
  have hB_diff_sq : ∫ ω, (B T ω - B 0 ω) ^ 2 ∂μ = (T : ℝ) := by
    simpa using integral_increment_sq hB (zero_le : (0 : ℝ≥0) ≤ T)
  have hB_memLp : MemLp (fun ω ↦ B T ω - B 0 ω) 2 μ :=
    (hB.isFilteredPreBrownian hBmeas).isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hB_diff_int : Integrable (fun ω ↦ B T ω - B 0 ω) μ := hB_memLp.integrable (by norm_num)
  have h_mean : ∫ ω, J ω ∂μ = v * (T : ℝ) := by
    have h_add : ∫ ω, J ω ∂μ =
        (∫ _ω : Ω, v * (T : ℝ) ∂μ) + ∫ ω, Real.sqrt (2 * D) * (B T ω - B 0 ω) ∂μ :=
      integral_add (integrable_const _) (hB_diff_int.const_mul _)
    rw [h_add, integral_const, integral_const_mul, hB_diff_mean, mul_zero, add_zero]
    simp [Measure.real]
  have h_var : ∫ ω, (J ω - ∫ ω', J ω' ∂μ) ^ 2 ∂μ = 2 * D * (T : ℝ) := by
    rw [h_mean]
    have h_sub_eq : (fun ω ↦ (J ω - v * (T : ℝ)) ^ 2) =
        fun ω ↦ (2 * D) * (B T ω - B 0 ω) ^ 2 := by
      ext ω
      have hsq : Real.sqrt (2 * D) ^ 2 = 2 * D := Real.sq_sqrt (by linarith)
      dsimp [J]
      rw [add_sub_cancel_left, mul_pow, hsq]
    rw [h_sub_eq, integral_const_mul, hB_diff_sq]
  rw [h_var, h_mean, constantDriftRingNESS_entropyProdRate L D v hL hD]
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT
  field_simp [hD_ne, hT_ne, hv]

end ContinuousTUR

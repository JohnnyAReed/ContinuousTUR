module

public import MathFin.Probability.Brownian.Ito.ItoFormulaItoProcess
public import MathFin.Probability.Brownian.Ito.ItoDriftExpectation
public import Mathlib.Tactic

/-!
# Stratonovich–Itô Conversion and Quadratic Covariation

Bridges `MathFin`'s continuous Itô calculus (`ItoFormulaItoProcess.lean` and
`ItoIntegralCLM.lean`) to Stratonovich stochastic integrals `∫ g(X_s) ∘ dX_s`,
which are required to define physical steady-state currents in continuous
Thermodynamic Uncertainty Relations (TUR).

## Main results

* `stratonovichMidpointSum`: discrete Stratonovich midpoint Riemann sum
  `∑ ((w_{k+1} + w_k) / 2) * (X_{k+1} - X_k)`.
* `stratonovich_midpoint_eq_ito_add_half_covariation`: exact algebraic identity
  splitting the midpoint sum into the non-anticipating Itô sum plus half the
  discrete quadratic covariation `½ ∑ Δw_k ΔX_k`.
* `stratonovich_chain_rule_itoProcess`: for a 1D Itô process
  `X_t = X₀ + b t + σ B_t` and `G' = g` (`G ∈ C⁴` with exponential growth),
  the Stratonovich integral `∫₀ᵀ g(X_s) ∘ dX_s := G(X_T) - G(X₀)` equals the
  Itô integral `∫₀ᵀ g(X_s) dX_s` plus the covariation correction
  `½ σ² ∫₀ᵀ g'(X_s) ds`.
* `stratonovich_expectation_identity`: expected value of a Stratonovich
  current `𝔼[∫₀ᵀ g(X_s) ∘ dX_s]` equals `∫₀ᵀ 𝔼[g(X_s) b + ½ g'(X_s) σ²] ds`.
-/

namespace ContinuousTUR

open MeasureTheory ProbabilityTheory Filter MathFin
open MathFin.ItoIntegralCLM MathFin.ItoIsometryAdapted
open scoped NNReal

/-- Discrete non-anticipating Itô sum `∑_{k=0}^{N-1} w(k) * (X(k+1) - X(k))`. -/
@[expose] public noncomputable def itoLeftSum (N : ℕ) (w X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, w k * (X (k + 1) - X k)

/-- Discrete Stratonovich midpoint sum
`∑_{k=0}^{N-1} ((w(k) + w(k+1)) / 2) * (X(k+1) - X(k))`. -/
@[expose] public noncomputable def stratonovichMidpointSum (N : ℕ) (w X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ((w k + w (k + 1)) / 2) * (X (k + 1) - X k)

/-- Discrete quadratic covariation sum `∑_{k=0}^{N-1} (w(k+1) - w(k)) * (X(k+1) - X(k))`. -/
@[expose] public noncomputable def discreteCovariationSum (N : ℕ) (w X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (w (k + 1) - w k) * (X (k + 1) - X k)

/-- **Discrete Stratonovich–Itô Conversion Identity.**
For any discrete path `X` and weight `w`, the Stratonovich midpoint sum equals
the Itô left-endpoint sum plus half the quadratic covariation:
`∑ ((w_{k+1} + w_k)/2) ΔX_k = ∑ w_k ΔX_k + ½ ∑ Δw_k ΔX_k`. -/
public theorem stratonovich_midpoint_eq_ito_add_half_covariation (N : ℕ) (w X : ℕ → ℝ) :
    stratonovichMidpointSum N w X =
      itoLeftSum N w X + (1 / 2 : ℝ) * discreteCovariationSum N w X := by
  unfold stratonovichMidpointSum itoLeftSum discreteCovariationSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Continuous Stratonovich–Itô Chain Rule (Constant-Coefficient Itô Process).**
For `X_t = X₀ + b t + σ B_t` and a smooth weight `g` with antiderivative `G`
(`G' = g`, `g' = gp`, `gp' = gpp`) satisfying exponential growth bounds, there is
an `L²` Itô integrand `gfx =ᵐ σ * g(X_s)` such that `μ`-almost surely:
`G(X_T) - G(X_0) = ∫₀ᵀ σ g(X_s) dB_s + ∫₀ᵀ (g(X_s) b + ½ g'(X_s) σ²) ds`.
That is, the Stratonovich integral `∫₀ᵀ g(X_s) ∘ dX_s` equals the Itô integral
`∫₀ᵀ g(X_s) dX_s` plus the quadratic covariation drift `½ σ² ∫₀ᵀ g'(X_s) ds`. -/
public theorem stratonovich_chain_rule_itoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (T : ℝ≥0) (X₀ b σ : ℝ)
    {G g gp gpp : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (g x) x)
    (hg : ∀ x, HasDerivAt g (gp x) x)
    (hgp : ∀ x, HasDerivAt gp (gpp x) x)
    {C lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd_g : ∀ x, |g x| ≤ C * Real.exp (lam * |x|))
    (hbdd_gp : ∀ x, |gp x| ≤ C * Real.exp (lam * |x|))
    (hbdd_gpp : ∀ x, |gpp x| ≤ C * Real.exp (lam * |x|)) :
    ∃ gfx : Lp ℝ 2 (trimMeasure (μ := μ) T hBmeas),
      (⇑gfx =ᵐ[trimMeasure (μ := μ) T hBmeas] fun z ↦
        σ * g (X₀ + b * z.1 + σ * B z.1 z.2)) ∧
      (fun ω ↦ G (X₀ + b * (T : ℝ) + σ * B T ω) - G (X₀ + b * (0 : ℝ) + σ * B 0 ω)) =ᵐ[μ]
      (fun ω ↦ (itoIntegralCLM hB T hBmeas gfx) ω +
        ∫ s in Set.Ioc 0 T,
          (g (X₀ + b * (s : ℝ) + σ * B s ω) * b +
            (1 / 2 : ℝ) * (gp (X₀ + b * (s : ℝ) + σ * B s ω) * σ ^ 2))
          ∂ItoIntegralL2.timeMeasure) :=
  ito_formula_itoProcess hB hBmeas hBcont T X₀ b σ hG hg hgp hlam hbdd_g hbdd_gp hbdd_gpp

/-- **Expected Stratonovich Current Identity.**
Under bounded-derivative hypotheses on `g`, `gp`, `gpp`, the expectation of
the Stratonovich current `G(X_T) - G(X_0)` equals the time-integrated expected
Stratonovich drift `∫₀ᵀ 𝔼[g(X_s) b + ½ g'(X_s) σ²] ds`. -/
public theorem stratonovich_expectation_identity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (T : ℝ≥0) (X₀ b σ : ℝ)
    {G g gp gpp : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (g x) x)
    (hg : ∀ x, HasDerivAt g (gp x) x)
    (hgp : ∀ x, HasDerivAt gp (gpp x) x)
    {C1 C2 C3 : ℝ}
    (hbdd_g : ∀ x, |g x| ≤ C1)
    (hbdd_gp : ∀ x, |gp x| ≤ C2)
    (hbdd_gpp : ∀ x, |gpp x| ≤ C3) :
    ∫ ω, G (X₀ + b * (T : ℝ) + σ * B T ω) ∂μ -
      ∫ ω, G (X₀ + b * (0 : ℝ) + σ * B 0 ω) ∂μ =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, g (X₀ + b * (s : ℝ) + σ * B s ω) * b +
          (1 / 2 : ℝ) * (gp (X₀ + b * (s : ℝ) + σ * B s ω) * σ ^ 2) ∂μ)
        ∂ItoIntegralL2.timeMeasure := by
  have h := ito_drift_expectation_identity hB hBmeas hBcont T X₀ b σ
    hG hg hgp hbdd_g hbdd_gp hbdd_gpp
  linarith

end ContinuousTUR

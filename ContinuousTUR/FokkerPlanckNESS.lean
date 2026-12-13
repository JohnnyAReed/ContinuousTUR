module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Stationary Fokker–Planck NESS Package and 1D Nonlinear Ring Solution

Formalizes the stationary 1D Fokker–Planck non-equilibrium steady state (NESS)
public structure (`FokkerPlanckNESS1D`) on `[0, L]` together with two **unconditional,
explicitly solved instances**:

1. `constantDriftRingNESS`: driven particle on a ring with constant drift `v`
   and uniform density `p(x) = 1 / L`, `σ_dot = v² / D`.
2. `nonlinearRingNESS`: arbitrary continuous drift `f : ℝ → ℝ` on `[0, L]`
   with `D > 0`, constructed explicitly via the integrating-factor potential
   `Φ(x) = (1 / D) ∫₀ˣ f(y) dy`, satisfying `p(0) = p(L)`, `0 < p(x)` on `[0, L]`,
   `∫₀ᴸ p(x) dx = 1`, and `∂_x (f p - D p') = 0` everywhere.

## Main results

* `FokkerPlanckNESS1D`: structure bundling drift `f`, diffusivity `D > 0`,
  stationary density `p > 0` on `[0, L]` with `HasDerivAt p p'`, normalization
  `∫₀ᴸ p = 1`, and stationary flux `∂_x J_ss = 0` where `J_ss = f p - D p'`.
* `current_const`: `∂_x J_ss = 0` implies `J_ss(x) = J_ss(0)` everywhere.
* `entropyProdRate_nonneg`: the steady-state entropy production rate
  `σ_dot = ∫₀ᴸ J_ss(x)² / (D p(x)) dx` is non-negative.
* `constantDriftRingNESS`: explicit constant-drift NESS with `σ_dot = v² / D`.
* `nonlinearRingNESS`: explicit integrating-factor NESS for any continuous `f`.
* `nonlinearRingNESS_periodic`: proves `p(0) = p(L)`.
-/

namespace ContinuousTUR

open MeasureTheory

/-- **1D Stationary Fokker–Planck NESS Package.**
Models an overdamped 1D diffusion `dX_t = f(X_t) dt + √(2D) dB_t` on `[0, L]`
with stationary density `p > 0` on `[0, L]`, probability current
`J_ss = f p - D p'`, and stationarity condition `∂_x J_ss = 0`. -/
public structure FokkerPlanckNESS1D where
  L : ℝ
  hL : 0 < L
  D : ℝ
  hD : 0 < D
  f : ℝ → ℝ
  p : ℝ → ℝ
  p' : ℝ → ℝ
  hp_pos : ∀ x ∈ Set.Icc 0 L, 0 < p x
  hp_deriv : ∀ x, HasDerivAt p (p' x) x
  hp_norm : ∫ x in (0 : ℝ)..L, p x = 1
  hj_zero : ∀ x, HasDerivAt (fun y ↦ f y * p y - D * p' y) 0 x

namespace FokkerPlanckNESS1D

/-- Stationary probability current `J_ss(x) = f(x) p(x) - D p'(x)`. -/
@[expose] public def current (N : FokkerPlanckNESS1D) (x : ℝ) : ℝ :=
  N.f x * N.p x - N.D * N.p' x

/-- Local thermodynamic velocity `v_ss(x) = J_ss(x) / p(x)`. -/
@[expose] public noncomputable def meanVelocity (N : FokkerPlanckNESS1D) (x : ℝ) : ℝ :=
  N.current x / N.p x

/-- Steady-state entropy production rate
`σ_dot = ∫₀ᴸ (J_ss(x))² / (D p(x)) dx`. -/
@[expose] public noncomputable def entropyProdRate (N : FokkerPlanckNESS1D) : ℝ :=
  ∫ x in (0 : ℝ)..N.L, (N.current x) ^ 2 / (N.D * N.p x)

/-- **Zero Divergence Implies Constant Stationary Current.**
In 1D, `∂_x J_ss = 0` everywhere implies `J_ss(x) = J_ss(0)` for all `x`. -/
public theorem current_const (N : FokkerPlanckNESS1D) (x : ℝ) :
    N.current x = N.current 0 := by
  have hftc : ∫ _y in (0 : ℝ)..x, (0 : ℝ) = N.current x - N.current 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ N.hj_zero y) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Second Law at NESS: Non-Negative Entropy Production Rate.** -/
public theorem entropyProdRate_nonneg (N : FokkerPlanckNESS1D) :
    0 ≤ N.entropyProdRate := by
  unfold entropyProdRate
  refine intervalIntegral.integral_nonneg N.hL.le fun x hx ↦ ?_
  exact div_nonneg (sq_nonneg _) (mul_pos N.hD (N.hp_pos x hx)).le

end FokkerPlanckNESS1D

/-- **Explicit Unconditional NESS Instance: Driven Particle on a Ring.**
For circumference `L > 0`, constant drift `v`, and diffusivity `D > 0`, the
uniform density `p(x) = 1 / L` is an exact stationary solution of the
Fokker–Planck equation with `J_ss = v / L`. -/
@[expose] public noncomputable def constantDriftRingNESS (L D v : ℝ) (hL : 0 < L) (hD : 0 < D) :
    FokkerPlanckNESS1D where
  L := L
  hL := hL
  D := D
  hD := hD
  f := fun _ ↦ v
  p := fun _ ↦ 1 / L
  p' := fun _ ↦ 0
  hp_pos := fun _ _ ↦ div_pos one_pos hL
  hp_deriv := fun x ↦ hasDerivAt_const x (1 / L)
  hp_norm := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hL)
  hj_zero := fun x ↦ by
    have hconst : (fun _ : ℝ ↦ v * (1 / L) - D * 0) = fun _ ↦ v * (1 / L) := by
      ext y; ring
    rw [hconst]
    exact hasDerivAt_const x (v * (1 / L))

/-- **Exact Entropy Production Rate of the Constant-Drift Ring NESS.**
`σ_dot = v² / D`. -/
public theorem constantDriftRingNESS_entropyProdRate (L D v : ℝ) (hL : 0 < L) (hD : 0 < D) :
    (constantDriftRingNESS L D v hL hD).entropyProdRate = v ^ 2 / D := by
  unfold FokkerPlanckNESS1D.entropyProdRate FokkerPlanckNESS1D.current constantDriftRingNESS
  dsimp
  have h_integrand : ∀ _x : ℝ, (v * (1 / L) - D * 0) ^ 2 / (D * (1 / L)) = v ^ 2 / (D * L) := by
    intro _x
    have hL_ne : L ≠ 0 := ne_of_gt hL
    have hD_ne : D ≠ 0 := ne_of_gt hD
    field_simp [hL_ne, hD_ne]
    ring
  have h_eq : (fun _x : ℝ ↦ (v * (1 / L) - D * 0) ^ 2 / (D * (1 / L))) = fun _ ↦ v ^ 2 / (D * L) :=
    funext h_integrand
  rw [h_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hD_ne : D ≠ 0 := ne_of_gt hD
  field_simp [hL_ne, hD_ne]

/-- **Strict Positivity of Ring NESS Entropy Production (`v ≠ 0`).** -/
public theorem constantDriftRingNESS_entropyProdRate_pos
    (L D v : ℝ) (hL : 0 < L) (hD : 0 < D) (hv : v ≠ 0) :
    0 < (constantDriftRingNESS L D v hL hD).entropyProdRate := by
  rw [constantDriftRingNESS_entropyProdRate L D v hL hD]
  exact div_pos (sq_pos_of_ne_zero hv) hD

/-! ### 1D Nonlinear Periodic Ring NESS (Integrating-Factor Construction) -/

section NonlinearRing

/-- Integrating-factor potential `Φ(x) = (1 / D) ∫₀ˣ f(y) dy`. -/
@[expose] public noncomputable def ringPotential (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / D) * ∫ y in (0 : ℝ)..x, f y

/-- Derivative of `ringPotential`: `Φ'(x) = (1 / D) f(x)`. -/
public theorem ringPotential_hasDerivAt (D : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (ringPotential D f) ((1 / D) * f x) x := by
  unfold ringPotential
  have hF : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, f y) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter volume (nhds x)) hf.continuousAt
  exact hF.const_mul (1 / D)

/-- Continuity of `ringPotential`. -/
public theorem ringPotential_continuous (D : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (ringPotential D f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (ringPotential_hasDerivAt D hf x).continuousAt

/-- Integrating-factor antiderivative `A(x) = ∫₀ˣ exp(-Φ(y)) dy`. -/
@[expose] public noncomputable def ringInvExpIntegral (D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp (-ringPotential D f y)

/-- Derivative of `ringInvExpIntegral`: `A'(x) = exp(-Φ(x))`. -/
public theorem ringInvExpIntegral_hasDerivAt (D : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (ringInvExpIntegral D f) (Real.exp (-ringPotential D f x)) x := by
  unfold ringInvExpIntegral
  have hg : Continuous (fun y ↦ Real.exp (-ringPotential D f y)) :=
    Real.continuous_exp.comp (ringPotential_continuous D hf).neg
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 x) (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt

/-- Continuity of `ringInvExpIntegral`. -/
public theorem ringInvExpIntegral_continuous (D : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (ringInvExpIntegral D f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (ringInvExpIntegral_hasDerivAt D hf x).continuousAt

/-- Strict positivity of `A(L) = ∫₀ᴸ exp(-Φ(y)) dy` for `L > 0`. -/
public theorem ringInvExpIntegral_pos {L D : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) :
    0 < ringInvExpIntegral D f L := by
  unfold ringInvExpIntegral
  have hg : Continuous (fun y ↦ Real.exp (-ringPotential D f y)) :=
    Real.continuous_exp.comp (ringPotential_continuous D hf).neg
  exact intervalIntegral.integral_pos hL
    hg.continuousOn
    (fun y _ ↦ (Real.exp_pos _).le)
    ⟨0, Set.left_mem_Icc.mpr hL.le, Real.exp_pos _⟩

/-- Unnormalized periodic steady-state ansatz on `[0, L]`:
`q(x) = exp(Φ(x)) * (exp(Φ(L)) - ((exp(Φ(L)) - 1) / A(L)) * A(x))`. -/
@[expose] public noncomputable def nonlinearRingDensityRaw (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (ringPotential D f x) *
    (Real.exp (ringPotential D f L) -
      ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L) *
        ringInvExpIntegral D f x)

/-- Derivative of `nonlinearRingDensityRaw`:
`q'(x) = (f(x) q(x) - D (exp(Φ(L)) - 1) / A(L)) / D`. -/
@[expose] public noncomputable def nonlinearRingDensityRawDeriv (L D : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x * nonlinearRingDensityRaw L D f x -
    D * ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L)) / D

public theorem nonlinearRingDensityRaw_hasDerivAt (L D : ℝ) (hD : 0 < D)
    {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (nonlinearRingDensityRaw L D f)
      (nonlinearRingDensityRawDeriv L D f x) x := by
  unfold nonlinearRingDensityRaw nonlinearRingDensityRawDeriv
  set Φ := ringPotential D f
  set A := ringInvExpIntegral D f
  set K := (Real.exp (Φ L) - 1) / A L
  have hΦ : HasDerivAt Φ ((1 / D) * f x) x := ringPotential_hasDerivAt D hf x
  have hexp : HasDerivAt (fun y ↦ Real.exp (Φ y)) (Real.exp (Φ x) * ((1 / D) * f x)) x :=
    hΦ.exp
  have hA : HasDerivAt A (Real.exp (-Φ x)) x := ringInvExpIntegral_hasDerivAt D hf x
  have hlin : HasDerivAt (fun y ↦ Real.exp (Φ L) - K * A y) (0 - K * Real.exp (-Φ x)) x :=
    (hasDerivAt_const x (Real.exp (Φ L))).sub (hA.const_mul K)
  have hmul := hexp.mul hlin
  convert hmul using 1
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hcancel : Real.exp (Φ x) * Real.exp (-Φ x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [Φ, A, K]
  unfold nonlinearRingDensityRaw
  field_simp [hD_ne]
  have hcancel' : Real.exp (ringPotential D f x) * Real.exp (-ringPotential D f x) = 1 := hcancel
  linear_combination D * ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L) * hcancel'

public theorem nonlinearRingDensityRaw_continuous (L D : ℝ) (hD : 0 < D)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (nonlinearRingDensityRaw L D f) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (nonlinearRingDensityRaw_hasDerivAt L D hD hf x).continuousAt

public theorem nonlinearRingDensityRaw_pos {L D : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    0 < nonlinearRingDensityRaw L D f x := by
  unfold nonlinearRingDensityRaw
  set Φ := ringPotential D f
  set A := ringInvExpIntegral D f
  have hAL_pos : 0 < A L := ringInvExpIntegral_pos hL hf
  have hg : Continuous (fun y ↦ Real.exp (-Φ y)) :=
    Real.continuous_exp.comp (ringPotential_continuous D hf).neg
  have hAx_nonneg : 0 ≤ A x := by
    unfold A ringInvExpIntegral
    exact intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ (Real.exp_pos _).le
  have hAx_le : A x ≤ A L := by
    unfold A ringInvExpIntegral
    have hsplit : (∫ y in (0 : ℝ)..x, Real.exp (-Φ y)) +
        (∫ y in x..L, Real.exp (-Φ y)) =
        ∫ y in (0 : ℝ)..L, Real.exp (-Φ y) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 x) (hg.intervalIntegrable x L)
    have htail : 0 ≤ ∫ y in x..L, Real.exp (-Φ y) :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have h_bracket : 0 < Real.exp (Φ L) - ((Real.exp (Φ L) - 1) / A L) * A x := by
    set θ := A x / A L
    have hθ0 : 0 ≤ θ := div_nonneg hAx_nonneg hAL_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hAL_pos).mpr hAx_le
    have h_eq : Real.exp (Φ L) - ((Real.exp (Φ L) - 1) / A L) * A x =
        Real.exp (Φ L) * (1 - θ) + θ := by
      dsimp [θ]
      field_simp [hAL_pos.ne']
      ring
    rw [h_eq]
    rcases eq_or_lt_of_le hθ1 with h_one | h_lt
    · rw [h_one, sub_self, mul_zero, zero_add]
      exact zero_lt_one
    · have h1 : 0 < Real.exp (Φ L) * (1 - θ) :=
        mul_pos (Real.exp_pos _) (sub_pos.mpr h_lt)
      linarith
  exact mul_pos (Real.exp_pos _) h_bracket

/-- Normalization constant `Z = ∫₀ᴸ q(x) dx > 0`. -/
@[expose] public noncomputable def nonlinearRingNorm (L D : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, nonlinearRingDensityRaw L D f x

public theorem nonlinearRingNorm_pos {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    {f : ℝ → ℝ} (hf : Continuous f) :
    0 < nonlinearRingNorm L D f := by
  unfold nonlinearRingNorm
  exact intervalIntegral.integral_pos hL
    (nonlinearRingDensityRaw_continuous L D hD hf).continuousOn
    (fun x hx ↦ (nonlinearRingDensityRaw_pos hL hf (Set.Ioc_subset_Icc_self hx)).le)
    ⟨0, Set.left_mem_Icc.mpr hL.le,
      nonlinearRingDensityRaw_pos hL hf (Set.left_mem_Icc.mpr hL.le)⟩

/-- **Explicit Unconditional 1D Nonlinear Periodic Ring NESS.**
For any circumference `L > 0`, diffusivity `D > 0`, and **arbitrary continuous**
drift `f : ℝ → ℝ`, constructs the exact stationary Fokker–Planck solution
`p(x) = q(x) / Z` via the integrating factor `Φ(x) = (1/D) ∫₀ˣ f(y) dy`. -/
@[expose] public noncomputable def nonlinearRingNESS (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (f : ℝ → ℝ) (hf : Continuous f) : FokkerPlanckNESS1D where
  L := L
  hL := hL
  D := D
  hD := hD
  f := f
  p := fun x ↦ nonlinearRingDensityRaw L D f x / nonlinearRingNorm L D f
  p' := fun x ↦ nonlinearRingDensityRawDeriv L D f x / nonlinearRingNorm L D f
  hp_pos := fun x hx ↦
    div_pos (nonlinearRingDensityRaw_pos hL hf hx) (nonlinearRingNorm_pos hL hD hf)
  hp_deriv := fun x ↦
    (nonlinearRingDensityRaw_hasDerivAt L D hD hf x).div_const (nonlinearRingNorm L D f)
  hp_norm := by
    rw [intervalIntegral.integral_div]
    exact div_self (nonlinearRingNorm_pos hL hD hf).ne'
  hj_zero := fun x ↦ by
    set Z := nonlinearRingNorm L D f
    set J₀ := D * ((Real.exp (ringPotential D f L) - 1) / ringInvExpIntegral D f L)
    have hZ_ne : Z ≠ 0 := (nonlinearRingNorm_pos hL hD hf).ne'
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hconst : (fun y ↦ f y * (nonlinearRingDensityRaw L D f y / Z) -
        D * (nonlinearRingDensityRawDeriv L D f y / Z)) = fun _ ↦ J₀ / Z := by
      ext y
      unfold nonlinearRingDensityRawDeriv
      dsimp [Z, J₀]
      field_simp [hZ_ne, hD_ne]
      ring
    rw [hconst]
    exact hasDerivAt_const x (J₀ / Z)

/-- **Periodic Boundary Condition of `nonlinearRingNESS`.**
Proves `p(0) = p(L)` for any continuous drift `f`. -/
public theorem nonlinearRingNESS_periodic (L D : ℝ) (hL : 0 < L) (hD : 0 < D)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (nonlinearRingNESS L D hL hD f hf).p 0 = (nonlinearRingNESS L D hL hD f hf).p L := by
  unfold nonlinearRingNESS nonlinearRingDensityRaw
  dsimp
  have hΦ0 : ringPotential D f 0 = 0 := by
    unfold ringPotential
    simp [intervalIntegral.integral_same]
  have hA0 : ringInvExpIntegral D f 0 = 0 := by
    unfold ringInvExpIntegral
    simp [intervalIntegral.integral_same]
  have hAL_ne : ringInvExpIntegral D f L ≠ 0 := (ringInvExpIntegral_pos hL hf).ne'
  rw [hΦ0, hA0, Real.exp_zero, one_mul, mul_zero, sub_zero]
  congr 1
  field_simp [hAL_ne]
  ring

end NonlinearRing

end ContinuousTUR

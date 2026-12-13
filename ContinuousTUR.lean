module

public import ContinuousTUR.Cantelli
public import ContinuousTUR.Stratonovich
public import ContinuousTUR.GirsanovFisher
public import ContinuousTUR.FokkerPlanckNESS
public import ContinuousTUR.MainTheorem

/-!
# Continuous Stratonovich TUR in Lean 4

Machine-checked continuous-time Thermodynamic Uncertainty Relation (TUR)
for Stratonovich diffusion currents, built on `Mathlib`, `BrownianMotion`,
and `formal-mathfin` (`v2.1.0`).

Modules:
* `ContinuousTUR.Cantelli`: one-sided Cantelli inequality.
* `ContinuousTUR.Stratonovich`: Stratonovich–Itô midpoint conversion, chain rule,
  and covariation drift correction.
* `ContinuousTUR.GirsanovFisher`: bounded-drift Girsanov measure change,
  path-space KL non-negativity, and Girsanov–Itô Cramér–Rao bound.
* `ContinuousTUR.FokkerPlanckNESS`: 1D stationary Fokker–Planck NESS package
  and unconditional driven-ring witness (`constantDriftRingNESS`).
* `ContinuousTUR.MainTheorem`: continuous Stratonovich TUR, Liu–Gong–Ueda
  arbitrary-initial-state TUR, TUR–Cantelli dissipation floor, and exact
  ring-NESS saturation proof.
-/

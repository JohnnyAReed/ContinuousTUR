module

import ContinuousTUR

/-!
# Axiom Audit

Verifies that every public theorem in `ContinuousTUR` depends exclusively on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
and contains zero `sorryAx` or custom axioms.
-/

-- Cantelli.lean
#print axioms ContinuousTUR.cantelli_tail_bound
#print axioms ContinuousTUR.cantelli_nonpos_le

-- Stratonovich.lean
#print axioms ContinuousTUR.stratonovich_midpoint_eq_ito_add_half_covariation
#print axioms ContinuousTUR.stratonovich_chain_rule_itoProcess
#print axioms ContinuousTUR.stratonovich_expectation_identity

-- GirsanovFisher.lean
#print axioms ContinuousTUR.girsanov_bounded_adapted_brownian
#print axioms ContinuousTUR.girsanov_bounded_predictable_brownian
#print axioms ContinuousTUR.path_kl_nonneg_of_unit_density
#print axioms ContinuousTUR.cramer_rao_of_zero_mean_score
#print axioms ContinuousTUR.ito_score_mean_zero
#print axioms ContinuousTUR.ito_score_fisher_eq_norm_sq
#print axioms ContinuousTUR.ito_score_fisher_le_of_norm_sq
#print axioms ContinuousTUR.girsanov_cramer_rao_ito_score

-- FokkerPlanckNESS.lean
#print axioms ContinuousTUR.FokkerPlanckNESS1D.current_const
#print axioms ContinuousTUR.FokkerPlanckNESS1D.entropyProdRate_nonneg
#print axioms ContinuousTUR.constantDriftRingNESS_entropyProdRate
#print axioms ContinuousTUR.constantDriftRingNESS_entropyProdRate_pos
#print axioms ContinuousTUR.ringPotential_hasDerivAt
#print axioms ContinuousTUR.ringInvExpIntegral_pos
#print axioms ContinuousTUR.nonlinearRingDensityRaw_pos
#print axioms ContinuousTUR.nonlinearRingNorm_pos
#print axioms ContinuousTUR.nonlinearRingNESS_periodic

-- MainTheorem.lean
#print axioms ContinuousTUR.continuous_stratonovich_tur_of_score
#print axioms ContinuousTUR.continuous_stratonovich_tur_arbitrary_init
#print axioms ContinuousTUR.stratonovich_tur_cantelli_floor
#print axioms ContinuousTUR.ring_ness_tur_saturation

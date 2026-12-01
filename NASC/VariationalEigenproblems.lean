/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.VariationalEigenproblems.ErrorEstimates

/-!
# Variational eigenproblems and a posteriori estimates

Min--max eigenvalues, compact spectral approximation, residual estimators, equilibrated
fluxes, adaptive contraction, and the obstacle comparison estimate. The Prager--Synge
proof uses TauCeti's identity between the Poisson energy form and the gradient inner product
(`TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner`).

## Main results

* `NASC.exists_variationalEigenvalue_minmax`: the min--max characterization of eigenvalues.
* `NASC.exists_eigenvector_of_isCompactOperator_of_tendsto`: nonzero limits of eigenvalues of
  norm-convergent approximations are eigenvalues of a compact limit.
* `NASC.rayleigh_error_eq_quadratic`: the Rayleigh quotient error is quadratic.
* `NASC.norm_error_le_of_weighted_residuals`: reliability of residual estimators.
* `NASC.norm_sub_sq_add_norm_add_sq_eq_of_equilibrated`: the Prager--Synge identity.
* `NASC.exists_adaptive_error_contraction`: contraction of adaptive finite element methods.
* `NASC.falk_obstacle_error_le`: Falk's estimate for obstacle problems.
-/

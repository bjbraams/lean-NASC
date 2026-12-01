/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.GaussianApproximation.CovarianceAndGalerkin

/-!
# Gaussian measures and stochastic Galerkin approximation

Covariance trace, Gaussian shifts, Karhunen--Loève truncation and stochastic Galerkin
solvability. The covariance statements use Mathlib's uncentered operator on the centered law.
Stochastic Galerkin solvability uses Mathlib's Riesz representation and Lax–Milgram theorems
on the closed Galerkin subspace.

## Main results

* `NASC.IsGaussian.covariance_trace_eq`: the covariance of a Gaussian measure is trace class,
  with trace the centered second moment.
* `NASC.IsGaussian.shift_equivalent_iff_squareRoot_range`: the Cameron–Martin dichotomy.
* `NASC.existsUnique_gaussian_of_summable_spectrum`: Gaussian measures with prescribed mean and
  trace-class covariance.
* `NASC.karhunenLoeve_projection_error_sq`: the Karhunen–Loève truncation error.
* `NASC.existsUnique_stochasticGalerkin`: well-posedness of stochastic Galerkin.
-/

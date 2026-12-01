/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.StochasticEquations.TimeStepping

/-!
# Stochastic equations and time stepping

Scalar strong solutions, the local Itô--Taylor expansion, Euler--Maruyama and Milstein
errors, mean-square theta stability, and a spectral approximation of stochastic convolution.
Itô and deterministic Wiener integrals use TauCeti's Brownian motion APIs
(`TauCeti.Probability.IsItoIntegral`, `TauCeti.Probability.IsPreBrownianReal.wienerIntegral`
and the horizon measure `TauCeti.Probability.timeMeasure`). The theta stability proof uses
TauCeti's filtered Brownian increment laws and Mathlib's expectation factorization.

## Main definitions

* `NASC.IsScalarStrongSDESolution`: a strong solution of a scalar Itô equation.

## Main results

* `NASC.exists_scalarStrongSDESolution`: strong existence and pathwise uniqueness.
* `NASC.exists_itoTaylor_local_remainder_bound`: the local Itô--Taylor expansion.
* `NASC.exists_eulerMaruyama_strong_error_bound`: strong order one half of Euler--Maruyama.
* `NASC.exists_milstein_strong_error_bound`: strong order one of the Milstein scheme.
* `NASC.theta_mean_square_stability`: mean-square stability of the stochastic theta method.
* `NASC.memLp_exp_mul_sub`: the exponential convolution kernel is square integrable.
* `NASC.stochastic_convolution_spectral_error_le`: spectral approximation of a stochastic
  convolution.
-/

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.BayesianInverseProblems.GaussianPosterior
public import NASC.BayesianInverseProblems.PosteriorStability
public import NASC.BayesianInverseProblems.MAPEstimation
public import NASC.BayesianInverseProblems.KalmanFilter

/-!
# Bayesian inverse problems

Gaussian prior coordinates, observation likelihoods, Hellinger stability and variational
MAP estimators. The linear-Gaussian update uses Mathlib's multivariate Gaussian law
`ProbabilityTheory.multivariateGaussian`. Cameron–Martin nullity uses Mathlib's
second Borel–Cantelli lemma. Hellinger stability uses Mathlib’s Bochner integral comparison
bounds and elementary estimates on the exponential and inverse square root.

## Main definitions

* `NASC.gibbsLikelihood`: the unnormalized likelihood `exp (-Φ)` of a potential `Φ`.
* `NASC.posteriorMeasure`: the prior reweighted by the likelihood and normalized.
* `NASC.gaussianObservationPotential`: the quadratic potential of Gaussian noise.

## Main results

* `NASC.measure_cameronMartin_coordinates_eq_zero`: the Cameron--Martin space is null.
* `NASC.gaussian_posterior_disintegrates`: Bayes' formula for additive Gaussian noise.
* `NASC.hellingerSq_le_of_exponential_moment`: Hellinger stability of the posterior.
* `NASC.exists_mapEstimator_compactEmbedding`: existence of MAP estimators.
* `NASC.kalman_posterior_eq_gaussian`: one step of the Kalman filter.
-/

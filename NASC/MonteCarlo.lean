/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.MonteCarlo.Sampling
public import NASC.MonteCarlo.QuasiMonteCarlo
public import NASC.MonteCarlo.Multilevel

/-!
# Monte Carlo and quasi-Monte Carlo

Studentized estimation, importance sampling, detailed balance, discrepancy,
component-by-component lattice selection and multilevel work estimates. The importance
sampling bound uses Mathlib's Hölder inequality for extended nonnegative integrals.
Studentized interval coverage uses Mathlib's strong law, central limit theorem, Slutsky's
theorem and the continuity-set part of the portmanteau theorem.

## Main definitions

* `NASC.sampleMean`, `NASC.sampleVariance`: the empirical mean and bias-corrected variance.
* `NASC.metropolisHastings`: Metropolis--Hastings transition weights.
* `NASC.starDiscrepancy`: the star discrepancy of a point set in the unit cube.
* `NASC.faceDerivative`: mixed partial derivatives along the coordinates of a face.
* `NASC.shiftedLatticeErrorSq`: the shift-averaged squared error of a rank-one lattice rule.

## Main results

* `NASC.sampleVariance_tendsto_and_coverage`: consistency and asymptotic coverage of the
  studentized interval.
* `NASC.importanceSampling_optimal_secondMoment`: optimality of the absolute-integrand
  proposal.
* `NASC.metropolisHastings_detailedBalance`: reversibility of Metropolis--Hastings.
* `NASC.quadrature_error_le_starDiscrepancy`: the Koksma--Hlawka inequality.
* `NASC.shiftedLatticeErrorSq_le_of_cbc`: the component-by-component construction.
* `NASC.exists_multilevel_sample_budget`: the multilevel Monte Carlo complexity theorem.
-/

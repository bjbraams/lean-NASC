/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Regularization.LinearInverseProblems

/-!
# Linear inverse problems and regularization

Picard's range criterion, the generalized inverse, convergence under parameter selection,
Tikhonov and discrepancy methods, and Landweber iteration. Tikhonov existence uses
Mathlib's Lax--Milgram equivalence in the pivot Hilbert space. Picard reconstruction uses
Mathlib's summability criterion for orthogonal families. The generalized inverse uses Mathlib's
orthogonal projections and closed graph theorem. The discrepancy parameter exists by Mathlib's
intermediate value theorem, and the Landweber estimate uses its finite-sum Cauchy–Schwarz
inequality. `K†` denotes the Hilbert adjoint `K.adjoint`.

## Main definitions

* `NASC.generalizedInverseDomain`: the domain `range K ⊕ (range K)ᗮ` of the generalized
  inverse.
* `NASC.tikhonovNormalOp`: the Tikhonov normal operator `α • 1 + K† K`.
* `NASC.landweberFilter`: the Landweber iteration as a filter of the normal operator.

## Main results

* `NASC.exists_eq_image_iff_picard`: Picard's criterion.
* `NASC.exists_generalizedInverse_closedGraph`: the Moore--Penrose generalized inverse.
* `NASC.regularization_tendsto_of_noise_control`: convergence of a priori parameter choices.
* `NASC.exists_tikhonov_normal_solve`: Tikhonov regularization and its noise amplification.
* `NASC.tikhonov_error_le_of_adjoint_source`: the Tikhonov error under a source condition.
* `NASC.exists_morozov_parameter`: Morozov's discrepancy principle.
* `NASC.landweberFilter_norm_le_and_tendsto`, `NASC.exists_landweber_discrepancy_tendsto`:
  Landweber iteration with a priori and discrepancy stopping.
-/

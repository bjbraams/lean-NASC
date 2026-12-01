/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.LowRankApproximation.Matrices
public import NASC.LowRankApproximation.Tensors

/-!
# Low-rank, randomized and tensor approximation

Frobenius approximation, Gaussian sketches, tensor rank and unfoldings, and Taylor
approximation of separated kernels. The Frobenius approximation uses TauCeti's right singular
basis and mixed-index inequality for approximation numbers. See gaps 6.8–6.16.

## Main definitions

* `NASC.CoordinateTensor 𝕜 dims`, `NASC.HasTensorRankLE`, `NASC.modeUnfold`, `NASC.cutUnfold`
  and `NASC.HasTensorTrain`.

## Main results

* `NASC.exists_finrank_eq_sum_sq_norm_sub_projection_eq`,
  `NASC.isLeast_rankApproximation_frobenius_sq`: Eckart--Young in the Frobenius norm.
* `NASC.rangeFinder_error_le`: the deterministic range-finder bound.
* `NASC.gaussianMatrixLaw_exists_distorted_pair_le`: the Gaussian Johnson--Lindenstrauss bound.
* `NASC.isClosed_setOf_hasTensorRankLE_one`, `NASC.exists_borderRankTwo_not_rankTwo`:
  closedness of rank one and failure of closedness of rank two.
* `NASC.hosvd_projection_error_sq_le`: the HOSVD error bound.
* `NASC.hasTensorTrain_iff_cutRank_le`: tensor-train ranks and cut ranks.
* `NASC.exists_separatedApproximation_of_fderiv_bound`: separable Taylor approximation.
-/

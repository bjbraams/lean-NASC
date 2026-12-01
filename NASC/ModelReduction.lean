/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.ModelReduction.Complexity
public import NASC.ModelReduction.GreedyApproximation
public import NASC.ModelReduction.ReducedModels

/-!
# Approximation complexity and reduced models

Sparse-grid dimension, tractability and greedy widths, holomorphic parametric solves,
POD, residual certification, empirical interpolation, and linear system reduction. Matrix
norms are the `L²` operator norms of the scope `Matrix.Norms.L2Operator`, and singular values
are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin`. TauCeti's range-projection
identity turns the POD subspace into a matrix with orthonormal columns. The tractability
criterion uses Mathlib’s inverse-square series and comparisons of finite and infinite sums.
The weak greedy error bound is the Hilbert-space estimate of DeVore, Petrova and Wojtaszczyk.

## Main definitions

* `NASC.SparseGridIndex`: the index set of the hierarchical sparse-grid nodes.
* `NASC.kolmogorovWidth`: the Kolmogorov `n`-width of a set.
* `NASC.stateSpaceTransfer`: the transfer function of a linear state-space system.

## Main results

* `NASC.card_sparseGridIndex`: the number of sparse-grid nodes.
* `NASC.polynomial_tractability_iff_summable_tail`: polynomial tractability of linear problems.
* `NASC.weak_greedy_error_two_mul_le`: convergence of the weak greedy algorithm.
* `NASC.exists_analyticOnNhd_parametric_inverse`: holomorphy of parametric solution maps.
* `NASC.isLeast_pod_snapshot_error_sq`: optimality of proper orthogonal decomposition.
* `NASC.residual_dualNorm_error_bounds`: residual-based error certification.
* `NASC.exists_empiricalInterpolator`: empirical interpolation and its Lebesgue constant.
* `NASC.balancedTruncation_stable_transfer_error`: the balanced truncation error bound.
* `NASC.projection_transfer_right_interpolation`: tangential interpolation by projection.
-/

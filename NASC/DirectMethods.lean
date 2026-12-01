/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.DirectMethods.LU
public import NASC.DirectMethods.BackwardError
public import NASC.DirectMethods.QR
public import NASC.DirectMethods.SparseElimination

/-!
# Direct methods

LU, Cholesky and QR factorizations, exact partial pivoting and rounded elimination, Householder
error accumulation, normal equations, iterative refinement and elimination graphs. Gap numbers
refer to section 3 of `GAPS.md`. The least-squares proofs use Mathlib's adjoint criterion for a
residual minimizer. Thin QR uses TauCeti's Cholesky factorization and triangular unitary
uniqueness.

## Notation

* `u` is the unit roundoff and `γₙ = roundingGamma u n`, as in `NASC.FloatingPoint`.
* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`. The Householder accumulation uses the Frobenius norm.
  Positivity of an `RCLike` scalar uses `ComplexOrder`.

## Main definitions

* `IsLU`, `partialPivotStep`, `IsPartialPivotElimination`, `IsRoundedElimination`,
  `IsRoundedCholesky`, `eliminateVertex`, `eliminateVertices`.

## Main results

* `existsUnique_isLU_iff`, `IsLU.det_submatrix_castLE`, `IsLU.det_eq`: existence, uniqueness
  and pivots of the LU factorization.
* `exists_isLU_permuted_norm_le_one`: LU with partial pivoting.
* `IsPartialPivotElimination.norm_entry_le_two_pow`: growth by at most two per stage.
* `IsRoundedElimination.abs_residual_le`, `IsRoundedCholesky.abs_residual_le`: componentwise
  backward error of rounded elimination and Cholesky.
* `exists_unitary_mul_upperTrapezoidal`, `existsUnique_thinQR`: full and thin QR.
* `exists_orthogonal_mul_of_householder_step_bound`: accumulation of Householder errors.
* `minimizesLeastSquares_iff_normalEquation`, `minimizesLeastSquares_iff_of_thinQR`.
* `limsup_le_div_one_sub_of_le_mul_add`, `limsup_norm_le_of_refinement_bound`: the error floor
  of iterative refinement.
* `eliminateVertices_adj_iff_exists_walk`: the fill-path theorem.
-/

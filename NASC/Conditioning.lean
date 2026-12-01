/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Conditioning.Perturbation
public import NASC.Conditioning.Gershgorin

/-!
# Conditioning and matrix perturbations

The absolute condition number of a map, normwise and componentwise forward and backward
errors of linear systems, the distance to singularity, perturbation of singular values
(Mirsky, interlacing), of eigenvalues of normal matrices (Hoffman–Wielandt), Gershgorin discs,
Bauer–Fike, least-squares perturbation, pseudospectra and Wedin's bound for leading singular
subspaces. Gap numbers refer to section 2 of `GAPS.md`. The conditioning proofs use Mathlib's
converse local Lipschitz estimate for Fréchet derivatives and Hahn–Banach norming
functionals. TauCeti's singular-vector bounds give the least-singular-value estimates, and its
Cauchy interlacing theorem applies to the Gram matrices. Mirsky's inequality is stated with its
unitarily invariant seminorms. The normal Hoffman–Wielandt proof uses TauCeti's
unitary diagonalization and Frobenius trace identity, together with Mathlib's Birkhoff theorem.

## Notation

* Matrix norms are the Euclidean operator norms of the scoped instance
  `Matrix.Norms.L2Operator`.
* Singular values are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin`,
  indexed from zero in decreasing order and extended by zero.

## Main definitions

* `absoluteConditionNumber`, `normwiseBackwardError`, `componentwiseBackwardError`.
* `singularValueDiagonal`, `gershgorinDisc`, `MinimizesLeastSquares`, `pseudospectrum`,
  `IsLeadingSingularFrame`.

## Main results

* `HasFDerivAt.absoluteConditionNumber_eq`: the condition number of a differentiable map is
  the operator norm of its derivative.
* `norm_sub_le_of_perturbed_eq`, `tendsto_sSup_norm_sub_div_of_perturbation`: normwise forward
  error of a perturbed linear solve and its sharp first-order amplification.
* `isLeast_normwiseBackwardError` (Rigal–Gaches), `exists_componentwisePerturbation_iff` and
  `componentwiseBackwardError_eq` (Oettli–Prager).
* `exists_rank_one_isLeast_norm_det_add_eq_zero`: the distance to singularity is the least
  singular value.
* `seminorm_singularValueDiagonal_sub_le` (Mirsky), `singularValues_submatrix_interlace`,
  `exists_perm_sum_norm_sq_le_of_isStarNormal` (Hoffman–Wielandt).
* `card_roots_filter_mem_gershgorinDiscs` (Gershgorin),
  `exists_norm_sub_eigenvalue_le_of_diagonalization` (Bauer–Fike).
* `MinimizesLeastSquares.injective_and_norm_sub_div_le`: least-squares perturbation bounds.
* `mem_pseudospectrum_iff_exists_mem_spectrum_add`, `mem_pseudospectrum_iff_singularValues_lt`,
  `mem_pseudospectrum_iff_resolvent`,
  `connectedComponentIn_pseudospectrum_inter_spectrum_nonempty`.
* `max_norm_sub_projection_mul_le_of_singular_gap` (Wedin).
-/

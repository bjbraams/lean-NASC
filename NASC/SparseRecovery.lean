/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.SparseRecovery.NullSpaceProperty
public import NASC.SparseRecovery.RestrictedIsometry

/-!
# Sparse recovery

The null space property, robust recovery, the restricted isometry threshold, and
Gaussian measurements. The Gaussian law is the independent entry law of the range finder.
Coordinates are indexed by an arbitrary finite type `ι` and scalars lie in an `RCLike` field;
the Gaussian measurement theorem is stated for real matrices with `Fin` indices.

## Main definitions

* `NASC.restrictedL1`, `NASC.restrictedL2`: the `ℓ¹` and `ℓ²` norms over a set of coordinates.
* `NASC.IsSparse`: at most `s` nonzero coordinates.
* `NASC.HasNullSpaceProperty`: the strict null space property of order `s`.
* `NASC.HasRobustNullSpaceProperty`: the robust `ℓ²` null space property with constants `ρ, τ`.
* `NASC.HasRestrictedIsometry`: the restricted isometry property of order `s` with constant `δ`.

## Main results

* `NASC.nullSpaceProperty_iff_basisPursuit_unique`: exact recovery by basis pursuit.
* `NASC.recovery_error_le_of_robustNullSpace`: the robust recovery error bound.
* `NASC.hasRobustNullSpaceProperty_of_restrictedIsometry`: the `4/√41` threshold.
* `NASC.gaussianMatrixLaw_not_restrictedIsometry_le`: Gaussian matrices have the restricted
  isometry property with high probability.
-/

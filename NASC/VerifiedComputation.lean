/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.VerifiedComputation.Enclosures
public import NASC.VerifiedComputation.IntervalArithmetic

/-!
# Verified computation

The mean-value enclosure, interval Newton and Krawczyk certificates, approximate-inverse error
bounds, and Plum's Banach-space existence certificate. See section 7 of the gap catalogue.

The scalar interval Newton proof uses Mathlib's mean value and intermediate value theorems.
The box certificates use TauCeti's Brouwer fixed-point theorem and continuity theorem for
parameter-dependent interval integrals, together with Mathlib's interval-integral fundamental
theorem of calculus and Neumann series criterion. The affine enclosure uses Mathlib's
operator row-sum norm and invariance of the spectrum under similarity. The Plum enclosure uses
Mathlib's integrated derivative bound and contraction theorem.

## Main results

* `NASC.meanValueEnclosure_excessWidth_le`: quadratic excess width of the mean-value form.
* `NASC.zeros_subset_intervalNewton_and_existsUnique`: the scalar interval Newton theorem.
* `NASC.zeros_subset_intervalNewtonBox_and_existsUnique`,
  `NASC.existsUnique_zero_of_krawczyk_subset_interior`: interval Newton and Krawczyk in boxes.
* `NASC.norm_sub_le_of_norm_one_sub_comp_lt_one`, `NASC.norm_error_le_of_approximateInverse`:
  the approximate-inverse error bound.
* `NASC.realMatrixSpectralRadius_lt_one_of_image_subset_interior`: strict affine inclusion.
* `NASC.exists_zero_mem_closedBall_of_plum_bound`: Plum's existence theorem.
-/

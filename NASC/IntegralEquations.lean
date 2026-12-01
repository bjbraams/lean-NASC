/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.IntegralEquations.Fredholm
public import NASC.IntegralEquations.Volterra

/-!
# Integral equations

Compactness of integral operators with continuous or weakly singular kernels, Fredholm
compatibility and approximation, the projection method for second-kind equations, Nyström
nodal equations, and collocation for Volterra equations on uniform and graded meshes. The
compact-operator obstruction uses Mathlib's finite-dimensionality criterion from a totally
bounded neighborhood. The continuous-kernel compactness criterion uses Mathlib’s
Arzelà–Ascoli theorem. Fredholm compatibility uses TauCeti's index theorem for compact
perturbations of the identity. Over `RCLike 𝕜` an integral operator on `C(X, 𝕜)` is given as a
continuous linear map `A` together with the formula `A f x = ∫ K x y * f y ∂μ`.
The Nyström proof applies Banach–Steinhaus to the quadrature functionals and
Arzelà–Ascoli to the resulting integral operators.

## Main definitions

* `NASC.IsVolterraCollocation`: the piecewise polynomial collocation equations.

## Main results

* `NASC.isCompactOperator_of_continuousKernel`, `NASC.isCompactOperator_of_small_diagonal_tails`:
  compactness of integral operators.
* `NASC.exists_fredholm_solution_iff_pairing`: the Fredholm alternative for dual pairs.
* `NASC.exists_projection_secondKind_bounds`: convergence of the projection method.
* `NASC.eventually_secondKind_boundedInverse`: collectively compact approximation.
* `NASC.exists_nystrom_convergence`: convergence of the Nyström method.
* `NASC.exists_volterra_resolvent`: resolvent kernels of Volterra equations.
* `NASC.exists_volterraCollocation_error_le`, `NASC.exists_graded_volterraCollocation_error_le`:
  collocation on uniform and graded meshes.
* `NASC.not_exists_norm_le_mul_norm_of_isCompactOperator`: compact operators on
  infinite-dimensional spaces have no bounded inverse on their range.
-/

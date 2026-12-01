/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Galerkin.VariationalAndMixed

/-!
# Variational and mixed Galerkin methods

Banach inf-sup solvability, Fortin's criterion, quasi-optimality, Strang consistency,
energy quasi-optimality, Aubin--Nitsche duality, saddle point problems, and coercivity of the
symmetric interior penalty form. The Banach inf-sup proof uses Mathlib's
quotient norm and Hahn–Banach norming functional. A bilinear form on
`V × W` is a continuous linear map `A : V →L[ℝ] StrongDual ℝ W`, and `A v w` is its value.

## Main definitions

* `NASC.IsMixedSolution`: the two equations of a saddle point problem.
* `NASC.sipgForm`: the symmetric interior penalty quadratic form, written in terms of the
  broken gradient energy, the face fluxes and the jumps.

The mixed solvers use TauCeti's closed-range theorem and controlled lifting from a dual
inf-sup bound. A coercive quadratic energy has a minimizer by completeness, and its first
variation is taken using Mathlib's derivative theorem for local minima.

## Main results

* `NASC.bijective_iff_infSup_of_reflexive`: the Banach--Nečas--Babuška theorem.
* `NASC.norm_restrict_ge_of_fortin`: Fortin's criterion for the discrete inf-sup condition.
* `NASC.norm_galerkinError_le_of_infSup`: Babuška quasi-optimality, and
  `NASC.norm_galerkinError_le_of_infSup_hilbert` its Xu--Zikatanov improvement.
* `NASC.norm_galerkinError_le_strang`: Strang's lemma for inconsistent discrete forms.
* `NASC.galerkin_energy_error_le`: energy quasi-optimality of conforming Galerkin solutions.
* `NASC.norm_weak_galerkinError_le_of_dualApproximation`: the Aubin--Nitsche estimate.
* `NASC.existsUnique_mixedSolution_of_infSup`, `NASC.exists_mixed_quasi_optimal_constant`:
  Brezzi's saddle point theory.
* `NASC.half_add_le_sipgForm`: coercivity of the symmetric interior penalty form, from the
  weighted Cauchy--Schwarz inequality `NASC.sq_sum_inner_le_sum_mul_sum_div`.
-/

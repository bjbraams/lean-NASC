/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.TimeDependentGalerkin.Parabolic
public import NASC.TimeDependentGalerkin.DiscontinuousTime
public import NASC.TimeDependentGalerkin.Spectral

/-!
# Parabolic and spectral Galerkin methods

Energy estimates and Ritz projection defects, time discretization, smoothing for nonsmooth
initial data, discontinuous Galerkin time stepping, and Fourier and polynomial projection.
Abstract parabolic problems are written in a pivot Hilbert space `H` with a bounded positive
operator `A`, so that `⟪A v, w⟫` is the energy form.

The polynomial Dirichlet solve uses Mathlib's finite-dimensional equivalence between a
nondegenerate bilinear form and the dual space.

## Main definitions

* `NASC.IsDGHeatStep`: one discontinuous-Galerkin step for the scalar test equation.
* `NASC.legendre`: the Legendre polynomial on `[-1, 1]`, from Mathlib's
  `Polynomial.shiftedLegendre`.

## Main results

* `NASC.norm_le_add_integral_of_inner_le`: the energy estimate behind the parabolic bounds,
  and `NASC.norm_le_add_integral_norm_of_hasDerivWithinAt` its form for `θ' = f - A θ`.
* `NASC.ritz_parabolic_error_le`: the semidiscrete error bound from the Ritz defect.
* `NASC.parabolic_timeStepping_error_le`: stability of the theta method for `θ ∈ [1/2, 1]`.
* `NASC.exists_parabolic_smoothing_constant`: the nonsmooth-data smoothing estimate.
* `NASC.exists_dgHeatStep_error_le_pow`: superconvergence of the dG step.
* `NASC.fourier_tail_sobolev_sq_le`: the Fourier projection tail estimate.
* `NASC.existsUnique_legendreGalerkin`, `NASC.exists_legendreGalerkin_sobolev_error_bound`:
  the Legendre--Galerkin method.
-/

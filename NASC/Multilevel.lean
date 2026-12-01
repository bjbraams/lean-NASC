/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Multilevel.SchwarzAndMultigrid

/-!
# Multilevel and Schwarz methods

Two-grid smoothing, cycle estimates, optimal decompositions, successive correction,
and spectral bounds for additive Schwarz and BDDC lifts. Subspace corrections use the
orthogonal projections `Submodule.starProjection`, with the Hilbert inner product playing the
role of the energy inner product. Lions' lemma uses Mathlib's adjoint pairing and the
finite-dimensional inverse of an injective endomorphism. The symmetric two-grid proof uses
Mathlib's identity for the norm of an operator composed with its adjoint. The two-level
identity uses Mathlib’s Rayleigh extremum and coercive invertibility theorems.

## Main definitions

* `NASC.projectionSweep`: the error propagation operator of successive subspace correction.

## Main results

* `NASC.norm_twoGrid_le`: the two-grid bound from smoothing and approximation properties.
* `NASC.norm_symmetricTwoGrid_le`: the symmetric two-grid estimate.
* `NASC.norm_projectionSweep_sq_eq_xuZikatanov`: the Xu--Zikatanov identity.
* `NASC.norm_twoLevel_sq_eq_coarseOptimization`: the two-level convergence identity.
* `NASC.schwarz_rayleigh_bounds`: spectral bounds for additive Schwarz, and
  `NASC.schwarz_condition_bound_of_overlap_decomposition` the resulting condition bound.
* `NASC.exists_additiveInverse_isLeast_energy`: Lions' lemma.
* `NASC.exists_wCycle_uniform_bound`, `NASC.fullMultigrid_dyadic_error_le`: cycle recurrences.
* `NASC.bddc_averaging_spectral_bounds`: the BDDC spectral estimate.
-/

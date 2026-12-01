/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.BoundaryElements.LayerPotentials

/-!
# Layer potentials and boundary elements

Single-layer jumps, the fractional trace estimate and coercivity of the Newton kernel,
and stable Galerkin approximation for compact perturbations of coercive forms.
The stability proof uses Mathlib's Fredholm alternative and coercive isomorphism theorem,
and convergence in operator norm after composition with a compact map.

## Notation

`ℝ³` is local notation for `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, the Euclidean space in
which TauCeti's Lipschitz domains and traces are set up; its boundaries carry
`NASC.frontierMeasure`.

## Main definitions

* `NASC.circleSingleLayer`: the logarithmic single-layer potential of a circle.
* `NASC.newtonSingleLayer`: the Newton single-layer potential of a surface measure.
* `NASC.boundaryHhalfNormSq`, `NASC.boundaryHminusHalfNorm`: the boundary `H^{1/2}` norm and
  its dual norm, both extended-valued.

## Main results

* `NASC.exists_circleSingleLayer_normal_jump`: the jump relation of the normal derivative.
* `NASC.exists_newtonSingleLayer_trace_bound`: mapping property `H^{-1/2} → H^{1/2}`.
* `NASC.exists_newtonSingleLayer_elliptic_bound`: ellipticity of the single-layer form.
* `NASC.eventually_galerkin_wellPosed_compactPerturbation`: Galerkin stability for compact
  perturbations of coercive operators.
-/

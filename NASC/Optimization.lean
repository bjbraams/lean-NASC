/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import NASC.Optimization.Constrained
public import NASC.Optimization.FirstOrderAndNewton
public import NASC.Optimization.OptimalTransport

/-!
# Numerical optimization

Constrained optimality, Wolfe and Dennis--Moré conditions, gradient descent and the
first-order lower bound, proximal and accelerated proximal gradient methods,
Krasnosel'skiĭ--Mann iteration, primal-dual splitting, self-concordance, and finite transport
duality. See section 9 of the gap catalogue.

## Main definitions

* `NASC.IsWolfeStep`, `NASC.IsSpanFirstOrder`, `NASC.HasConvexEpigraph` and
  `NASC.IsProximalPoint`.

## Main results

* `NASC.exists_kkt_multipliers`, `NASC.kkt_strict_local_min_of_hessian`: first- and
  second-order optimality conditions.
* `NASC.summable_wolfe_gradient_sq`: Zoutendijk's theorem.
* `NASC.tendsto_error_ratio_iff_dennisMore`: the Dennis--Moré characterization.
* `NASC.abs_gradientModel_error_le`, `NASC.gradientDescent_objective_error_le`: the descent
  lemma and the `O(1/k)` rate of gradient descent.
* `NASC.exists_firstOrder_lowerBound`: the first-order lower complexity bound.
* `NASC.exists_weakLimit_krasnoselskiiMann`: Krasnosel'skiĭ--Mann convergence.
* `NASC.fista_objective_le`: the `O(1/k²)` rate of FISTA.
* `NASC.primalDualHybridGradient_gap_le`: the ergodic primal-dual gap.
* `NASC.newton_mem_and_decrement_le_of_selfConcordance`: the self-concordant Newton step.
* `NASC.exists_optimal_transport_and_potentials`: finite Kantorovich duality for real
  marginals of equal mass, derived from TauCeti's `TauCeti.exists_cost_eq_finiteDualValue`.

The gradient descent estimate uses TauCeti's supporting-plane bound for a convex function.
Krasnosel'skiĭ--Mann convergence uses TauCeti's Milman--Pettis theorem and weak compactness.
-/

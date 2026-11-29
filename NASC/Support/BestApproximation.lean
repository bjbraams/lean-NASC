module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Best approximation error

The distance from a point of a normed group to a set of approximants, as used by the
quasi-optimality estimates of Galerkin and boundary element methods, by approximation
spaces and by Kolmogorov widths.

## Main definitions

* `NASC.bestApproximationError A x`: the distance `Metric.infDist x A` from `x` to `A`.

## Main results

* `NASC.bestApproximationError_eq_infDist`, `NASC.bestApproximationError_def`: the error as
  `Metric.infDist` and as the infimum of `‖x - y‖` over `y ∈ A`.
-/

public section

noncomputable section

namespace NASC

open Set

/-- Best approximation error of `x` from a set `A` of approximants: the distance
`Metric.infDist x A`. For empty `A` it is the junk value `0`. -/
def bestApproximationError {E : Type*} [NormedAddCommGroup E] (A : Set E) (x : E) : ℝ :=
  Metric.infDist x A

/-- The best approximation error is Mathlib's distance from a point to a set. -/
theorem bestApproximationError_eq_infDist {E : Type*} [NormedAddCommGroup E] (A : Set E)
    (x : E) : bestApproximationError A x = Metric.infDist x A := by
  unfold bestApproximationError
  rfl

/-- The best approximation error is the infimum of the distances to the approximants
(both sides are `0` for empty `A`). -/
theorem bestApproximationError_def {E : Type*} [NormedAddCommGroup E] (A : Set E) (x : E) :
    bestApproximationError A x = sInf ((fun y ↦ ‖x - y‖) '' A) := by
  rw [bestApproximationError_eq_infDist, Metric.infDist_eq_iInf, image_eq_range]
  simp only [dist_eq_norm]
  rfl

/-- A bounded projection onto trial spaces that approximate every vector converges strongly
to the identity. Its error is bounded by the distance to the trial space. -/
theorem norm_sub_projection_le_bestApproximationError {𝕜 H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (V : Submodule 𝕜 H) (P : H →L[𝕜] H) (hP : ∀ x ∈ V, P x = x) {M : ℝ}
    (hM : ‖P‖ ≤ M) (x : H) :
    ‖x - P x‖ ≤ (1 + M) * bestApproximationError (V : Set H) x := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : 0 < 1 + M := by positivity
  rw [bestApproximationError_eq_infDist, ← div_le_iff₀' h1]
  refine (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr ?_
  intro y hy
  rw [div_le_iff₀' h1, dist_eq_norm]
  have he : x - P x = (x - y) - P (x - y) := by rw [map_sub, hP y hy]; abel
  rw [he, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (P.le_of_opNorm_le hM _))

/-- A bound against all pairs of approximants gives the same bound against the sum of
the best-approximation errors. -/
theorem le_mul_add_bestApproximationError_of_forall {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (X : Set E) (Y : Set F)
    (hX : X.Nonempty) (hY : Y.Nonempty) (u : E) (p : F) {C r : ℝ} (hC : 0 < C)
    (h : ∀ x ∈ X, ∀ y ∈ Y, r ≤ C * (‖u - x‖ + ‖p - y‖)) :
    r ≤ C * (bestApproximationError X u + bestApproximationError Y p) := by
  rw [bestApproximationError_eq_infDist, bestApproximationError_eq_infDist, ← div_le_iff₀' hC,
    ← sub_le_iff_le_add']
  refine (Metric.le_infDist hY).mpr fun y hy ↦ ?_
  rw [sub_le_iff_le_add', dist_eq_norm, ← sub_le_iff_le_add]
  refine (Metric.le_infDist hX).mpr fun x hx ↦ ?_
  rw [sub_le_iff_le_add, dist_eq_norm]
  exact (div_le_iff₀' hC).mpr (h x hx y hy)

end NASC

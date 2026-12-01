module

public import NASC.InitialValueProblems.OneStep

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Runge--Kutta order

Autonomous order of a Runge--Kutta tableau, the truncated B-series of the update, and
Butcher's rooted-tree criterion.
-/

public section

noncomputable section

namespace NASC

open Set Filter Asymptotics
open scoped Matrix Topology

/-- Autonomous order tested on smooth finite-dimensional initial value problems.
The stage family must follow the local branch through the initial value. -/
def RungeKuttaTableau.HasAutonomousOrder {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ (p + 1 : ℕ) f →
    (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
    (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
    (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
    (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1))

/-- The defining property of `RungeKuttaTableau.HasAutonomousOrder`. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (u : ℝ → EuclideanSpace ℝ (Fin n)) (Y : ℝ → Fin s → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ (p + 1 : ℕ) f →
      (∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) →
      (∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 (u 0))) →
      (∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h (u 0) (Y h)) →
      (fun h ↦ T.update (fun _ ↦ f) 0 h (u 0) (Y h) - u h) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) :=
  Iff.rfl

private theorem isBigO_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (hmn : n ≤ m) (c : ℝ) (v : E) :
    (fun h : ℝ ↦ (h ^ m * c) • v) =O[𝓝 0] (fun h ↦ h ^ n) := by
  refine IsBigO.of_bound (|c| * ‖v‖) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hab : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hh
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs, abs_pow]
  calc
    |h| ^ m * |c| * ‖v‖ ≤ |h| ^ n * |c| * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg h) hab hmn) (abs_nonneg c))
        (norm_nonneg v)
    _ = (|c| * ‖v‖) * |h| ^ n := by ring

/-- The iterated derivative of `f` along the line `y + s • v` is the Fréchet derivative on `v`. -/
private theorem iteratedDeriv_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y v : E} {n : ℕ} (hf : ContDiff ℝ n f) {k : ℕ} (hk : k ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (y + s • v)) t =
      iteratedFDeriv ℝ k f (y + t • v) (fun _ : Fin k ↦ v) := by
  induction k generalizing n t with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfun : iteratedDeriv k (fun s : ℝ ↦ f (y + s • v)) =
        fun s ↦ iteratedFDeriv ℝ k f (y + s • v) (fun _ : Fin k ↦ v) := by
      ext s
      exact ih hf (Nat.le_of_succ_le hk) s
    rw [iteratedDeriv_succ, hfun]
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_of_succ_le hk)
    let φ : E → E := fun z ↦ iteratedFDeriv ℝ k f z (fun _ : Fin k ↦ v)
    have hφ : Differentiable ℝ φ := hdiff.continuousMultilinear_apply_const (fun _ ↦ v)
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    have hAt : DifferentiableAt ℝ φ (y + t • v) := hφ (y + t • v)
    have hcomp : HasDerivAt (fun s ↦ φ (y + s • v)) ((fderiv ℝ φ (y + t • v)) v) t := by
      simpa [Function.comp_def] using hAt.hasFDerivAt.comp_hasDerivAt t hline
    rw [hcomp.deriv]
    rw [fderiv_continuousMultilinear_apply_const_apply (hdiff (y + t • v)) (fun _ ↦ v) v]
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ v) = fun _ : Fin k ↦ v := funext fun _ ↦ rfl
    rw [← htail, ← iteratedFDeriv_succ_apply_left (m := fun _ : Fin (k + 1) ↦ v)]

/-- The Taylor remainder of a `C^{n+1}` map is `O(‖v‖^{n+1})` at the origin. -/
private theorem sub_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y : E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    (fun v ↦ f (y + v) - ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v)) =O[𝓝 (0 : E)]
      fun v ↦ ‖v‖ ^ (n + 1) := by
  let D := iteratedFDeriv ℝ (n + 1) f
  have hD : Continuous D := hf.continuous_iteratedFDeriv le_rfl
  rcases Metric.continuousAt_iff.mp hD.continuousAt 1 zero_lt_one with ⟨δ, hδ, hnear⟩
  let M := ‖D y‖ + 1
  refine IsBigO.of_bound M ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  let g : ℝ → E := fun s ↦ f (y + s • v)
  have hg : ContDiff ℝ (n + 1) g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hball : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Icc 0 1) s‖ ≤ M * ‖v‖ ^ (n + 1) := by
    intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hg.contDiffAt hs,
      iteratedDeriv_add_smul hf le_rfl s]
    have hdist : dist (y + s • v) y < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hball
    have hnorm : ‖D (y + s • v)‖ ≤ M := by
      have hsub : ‖D (y + s • v) - D y‖ < 1 := by
        simpa [dist_eq_norm] using hnear hdist
      have htri := norm_le_norm_add_norm_sub (D y) (D (y + s • v))
      have hsym : ‖D y - D (y + s • v)‖ = ‖D (y + s • v) - D y‖ := norm_sub_rev _ _
      linarith
    refine (ContinuousMultilinearMap.le_opNorm (D (y + s • v)) (fun _ ↦ v)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg v) _)
  have hrem := taylor_mean_remainder_bound hg.contDiffOn (x := 1)
    (by simp [zero_le_one]) hbound
  have hpoly : taylorWithinEval g n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [sub_zero, one_pow, mul_one, Finset.mem_range] at hk ⊢
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        (hg.of_le (by exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp hk))).contDiffAt
        (by simp [zero_le_one]),
      iteratedDeriv_add_smul hf (Nat.le_succ_of_le (Nat.lt_succ_iff.mp hk)) 0]
    simp
  have hle : ‖f (y + v) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v)‖ ≤
      M * ‖v‖ ^ (n + 1) / (n.factorial : ℝ) := by
    simpa [g, hpoly] using hrem
  refine hle.trans ?_
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _)]
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  exact div_le_self
    (mul_nonneg (add_nonneg (norm_nonneg (D y)) zero_le_one) (pow_nonneg (norm_nonneg v) _)) hfac

/-- The stage coefficient `∑ⱼ aᵢⱼ Φⱼ(t) / σ(t)` of an ordered tree. -/
private def stageSeriesCoeff {s : ℕ} (T : RungeKuttaTableau s) (i : Fin s)
    (t : RungeKuttaTree) : ℝ :=
  (∑ j, T.A i j * t.stageWeight T j) / t.orderedWeight

/-- Partial stage series through trees of order at most `q`. -/
private def seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
    (h ^ t.order * stageSeriesCoeff T i t) • t.differential f y

/-- The elementary differential of `f` at a partial stage series expands over child tuples. -/
private theorem iteratedFDeriv_seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q k : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (h : ℝ) :
    iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        ((h ^ ∑ i, (g i).order) * ∏ i, stageSeriesCoeff T j (g i)) •
          (RungeKuttaTree.node k g).differential f y := by
  have hsum := (iteratedFDeriv ℝ k f y).map_sum_finset
    (fun (_ : Fin k) t ↦ (h ^ t.order * stageSeriesCoeff T j t) • t.differential f y)
    (fun _ ↦ RungeKuttaTree.finsetOrderLe q)
  rw [seriesIncrement, hsum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, RungeKuttaTree.differential_node,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- A product of stage coefficients is the stage weight of the parent tree. -/
private theorem prod_stageSeriesCoeff_eq {s : ℕ} (T : RungeKuttaTableau s) (j : Fin s) {k : ℕ}
    (g : Fin k → RungeKuttaTree) :
    (k.factorial : ℝ)⁻¹ * ∏ i, stageSeriesCoeff T j (g i) =
      (RungeKuttaTree.node k g).stageWeight T j /
        (RungeKuttaTree.node k g).orderedWeight := by
  have how (i) : ((g i).orderedWeight : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (RungeKuttaTree.orderedWeight_pos (g i)).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
  have hprod : (∏ i, ((g i).orderedWeight : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ how i
  rw [RungeKuttaTree.stageWeight_node, RungeKuttaTree.orderedWeight_node]
  simp only [stageSeriesCoeff, Finset.prod_div_distrib]
  field_simp
  rw [Nat.cast_mul, Nat.cast_prod]
  ring

/-- A power at least `1` is `O(h)` at the origin. -/
private theorem pow_isBigO_id {n : ℕ} (hn : 1 ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 0] fun h ↦ h := by
  exact (isBigO_pow_smul hn (1 : ℝ) (1 : ℝ)).congr
    (fun _ ↦ by simp [smul_eq_mul, mul_one]) fun h ↦ pow_one h

/-- The partial stage series begins with the linear term in `h`. -/
private theorem seriesIncrement_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) :
    (fun h : ℝ ↦ seriesIncrement T q f y i h) =O[𝓝 0] fun h ↦ h := by
  have hs : (fun h : ℝ ↦ seriesIncrement T q f y i h) =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
        fun h ↦ (h ^ t.order * stageSeriesCoeff T i t) • t.differential f y := by
    ext h
    simp only [seriesIncrement, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun t _ ↦ ?_
  exact (isBigO_pow_smul (Nat.succ_le_of_lt (RungeKuttaTree.order_pos t))
    (stageSeriesCoeff T i t) (t.differential f y)).congr_right fun h ↦ pow_one h

/-- If `v` is `O(h)`, then `‖v‖^n` is `O(h^n)`. -/
private theorem norm_pow_isBigO {E : Type*} [NormedAddCommGroup E] {n : ℕ} {v : ℝ → E}
    (hv : v =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h ↦ ‖v h‖ ^ n) =O[𝓝 0] fun h ↦ h ^ n := by
  obtain ⟨C, _, hv⟩ := hv.exists_nonneg
  refine IsBigO.of_bound (C ^ n) ?_
  filter_upwards [hv.bound] with h hh
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, abs_pow]
  have hle : ‖v h‖ ≤ C * |h| := by simpa [Real.norm_eq_abs] using hh
  calc
    ‖v h‖ ^ n ≤ (C * |h|) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
    _ = C ^ n * |h| ^ n := mul_pow _ _ _

/-- Replacing one constant tuple by another changes the multilinear value by `O(‖r‖)`. -/
private theorem sub_iteratedFDeriv_const_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k q : ℕ}
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) E) {inc r : ℝ → E}
    (hinc : inc =O[𝓝 0] (fun h : ℝ ↦ h))
    (hr : r =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ (q + 1))) :
    (fun h ↦ φ (fun _ : Fin k ↦ inc h + r h) - φ (fun _ : Fin k ↦ inc h)) =O[𝓝 0]
      (fun h ↦ h ^ (q + 1)) := by
  obtain ⟨Ci, hCi, hinc⟩ := hinc.exists_nonneg
  obtain ⟨Cr, hCr, hr⟩ := hr.exists_nonneg
  rcases k.eq_zero_or_pos with rfl | hk
  · refine (isBigO_zero (fun h : ℝ ↦ h ^ (q + 1)) (𝓝 0)).congr_left fun h ↦ ?_
    have h0 : (fun _ : Fin 0 ↦ inc h + r h) = fun _ ↦ inc h :=
      funext fun i ↦ i.elim0
    rw [h0]
    exact (sub_self _).symm
  · refine IsBigO.of_bound (‖φ‖ * k * (Ci + Cr) ^ (k - 1) * Cr) ?_
    filter_upwards [hinc.bound, hr.bound, Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one]
        with h hi hrB hb
    have hab : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
    have hi' : ‖inc h‖ ≤ Ci * |h| := by simpa [Real.norm_eq_abs] using hi
    have hrpow : ‖r h‖ ≤ Cr * |h| ^ (q + 1) := by simpa [Real.norm_eq_abs, abs_pow] using hrB
    have hr1 : ‖r h‖ ≤ Cr * |h| := by
      refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ hCr)
      calc
        |h| ^ (q + 1) ≤ |h| ^ 1 :=
          pow_le_pow_of_le_one (abs_nonneg h) hab (Nat.le_add_left 1 q)
        _ = |h| := pow_one _
    set m₁ : Fin k → E := fun _ ↦ inc h + r h
    set m₂ : Fin k → E := fun _ ↦ inc h
    have hm : m₁ - m₂ = fun _ : Fin k ↦ r h := by
      ext
      simp only [m₁, m₂, Pi.sub_apply, add_sub_cancel_left]
    have hsub : ‖m₁ - m₂‖ ≤ ‖r h‖ := by
      rw [hm]
      exact pi_norm_const_le (r h)
    have hsum : ‖inc h‖ + ‖r h‖ ≤ Ci + Cr := by
      calc
        ‖inc h‖ + ‖r h‖ ≤ Ci * |h| + Cr * |h| := add_le_add hi' hr1
        _ = (Ci + Cr) * |h| := by ring
        _ ≤ Ci + Cr := mul_le_of_le_one_right (add_nonneg hCi hCr) hab
    have hmax : max ‖m₁‖ ‖m₂‖ ≤ Ci + Cr :=
      max_le ((pi_norm_const_le _).trans ((norm_add_le _ _).trans hsum))
        ((pi_norm_const_le _).trans
          ((le_add_of_nonneg_right (norm_nonneg _)).trans hsum))
    have hpow : max ‖m₁‖ ‖m₂‖ ^ (k - 1) ≤ (Ci + Cr) ^ (k - 1) :=
      pow_le_pow_left₀ (le_trans (norm_nonneg m₁) (le_max_left _ _)) hmax _
    have hK : 0 ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) := by positivity
    rw [Real.norm_eq_abs, abs_pow]
    calc
      ‖φ m₁ - φ m₂‖ ≤ ‖φ‖ * k * max ‖m₁‖ ‖m₂‖ ^ (k - 1) * ‖m₁ - m₂‖ := by
        simpa [Fintype.card_fin] using φ.norm_image_sub_le m₁ m₂
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * ‖m₁ - m₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * ‖r h‖ := mul_le_mul_of_nonneg_left hsub hK
      _ ≤ ‖φ‖ * k * (Ci + Cr) ^ (k - 1) * (Cr * |h| ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hrpow hK
      _ = (‖φ‖ * k * (Ci + Cr) ^ (k - 1) * Cr) * |h| ^ (q + 1) := by ring

/-- The contribution of one ordered child tuple to the Taylor expansion of a stage. -/
private def childTerm {s : ℕ} (T : RungeKuttaTableau s) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) {k : ℕ}
    (g : Fin k → RungeKuttaTree) : E :=
  (h ^ ((RungeKuttaTree.node k g).order - 1) *
      ((RungeKuttaTree.node k g).stageWeight T j /
        (RungeKuttaTree.node k g).orderedWeight)) •
    (RungeKuttaTree.node k g).differential f y

/-- Trees of order at most `q`, with the step factor `h^{|t|-1}` and the stage weight. -/
private def stageOrderedSeries {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
    (h ^ (t.order - 1) * (t.stageWeight T j / t.orderedWeight)) • t.differential f y

/-- Child tuples whose parent has order greater than `q + 1`. -/
private def highChildSeries {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) : E :=
  ∑ k ∈ Finset.range (q + 1),
    ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
      fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
      childTerm T f y j h g

/-- The normalized derivative of a partial stage series is the sum over child tuples. -/
private theorem factorial_term_eq {s : ℕ} (T : RungeKuttaTableau s) (q k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) (h : ℝ) :
    (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        childTerm T f y j h g := by
  rw [iteratedFDeriv_seriesIncrement, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  unfold childTerm
  rw [smul_smul, mul_left_comm, prod_stageSeriesCoeff_eq, RungeKuttaTree.order_node,
    Nat.add_sub_cancel_left]

/-- A sum splits into the terms satisfying a predicate and the terms failing it. -/
private theorem sum_filter_split {α M : Type*} [AddCommGroup M] {p : α → Prop}
    [DecidablePred p] (s : Finset α) (f : α → M) :
    ∑ a ∈ s, f a =
      ∑ a ∈ s.filter p, f a + ∑ a ∈ s.filter fun a ↦ ¬ p a, f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, ih]
    by_cases hpa : p a
    · rw [Finset.filter_cons_of_pos p a s ha hpa,
        Finset.filter_cons_of_neg (fun b ↦ ¬ p b) a s ha (fun h ↦ h hpa),
        Finset.sum_cons, ← add_assoc]
    · rw [Finset.filter_cons_of_neg p a s ha hpa,
        Finset.filter_cons_of_pos (fun b ↦ ¬ p b) a s ha hpa, Finset.sum_cons]
      exact add_left_comm _ _ _

/-- The Taylor polynomial of the stage series splits into trees of order at most `q + 1`
and a higher-order remainder. -/
private theorem sum_deriv_seriesIncrement {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (h : ℝ) :
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ seriesIncrement T q f y j h) =
      stageOrderedSeries T (q + 1) f y j h + highChildSeries T q f y j h := by
  rw [Finset.sum_congr rfl fun k _ ↦ factorial_term_eq T q k f y j h]
  have hsplit (k : ℕ) :
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
          childTerm T f y j h g =
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1,
          childTerm T f y j h g +
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
          childTerm T f y j h g := by
    let S := Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q
    let p : (Fin k → RungeKuttaTree) → Prop :=
      fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1
    rw [sum_filter_split (p := p) S]
    refine congrArg (fun t : E ↦
      ∑ g ∈ S.filter p, childTerm T f y j h g + t) ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    exact Finset.filter_congr fun g _ ↦
      (Nat.not_le : ¬ (RungeKuttaTree.node k g).order ≤ q + 1 ↔
        q + 1 < (RungeKuttaTree.node k g).order)
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ rfl
  · unfold stageOrderedSeries childTerm
    rw [RungeKuttaTree.sum_finsetOrderLe_succ, ← Fin.sum_univ_eq_sum_range]

/-- Child tuples above order `q + 1` contribute `O(h^{q+1})` before multiplication by `h`. -/
private theorem highChildSeries_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s) :
    (fun h ↦ highChildSeries T q f y j h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  have hs : (fun h ↦ highChildSeries T q f y j h) =
      ∑ k ∈ Finset.range (q + 1), ∑ g ∈
        (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
          fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
        fun h ↦ childTerm T f y j h g := by
    ext h
    simp only [highChildSeries, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun k _ ↦ IsBigO.sum fun g hg ↦ ?_
  unfold childTerm
  refine isBigO_pow_smul ?_ _ _
  have hlt : q + 1 < (RungeKuttaTree.node k g).order := (Finset.mem_filter.mp hg).2
  omega

/-- A row of coefficients turns stage series into the corresponding tree series. -/
private theorem h_smul_childSeries {s : ℕ} (T : RungeKuttaTableau s) (coeff : Fin s → ℝ)
    (q : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (h : ℝ) :
    h • ∑ j, coeff j • stageOrderedSeries T (q + 1) f y j h =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe (q + 1),
        (h ^ t.order * ((∑ j, coeff j * t.stageWeight T j) / t.orderedWeight)) •
          t.differential f y := by
  unfold stageOrderedSeries
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (fun c : ℝ ↦ c • t.differential f y) ?_
  have hpow : h * h ^ (t.order - 1) = h ^ t.order := by
    rw [← pow_succ' h (t.order - 1)]
    exact congrArg (fun n : ℕ ↦ h ^ n)
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (RungeKuttaTree.order_pos t)))
  calc
    ∑ j, h * (coeff j * (h ^ (t.order - 1) *
        (t.stageWeight T j / t.orderedWeight))) =
        ∑ j, h ^ t.order * (coeff j * t.stageWeight T j) / t.orderedWeight := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm h (coeff j), ← mul_assoc h (h ^ (t.order - 1)), hpow]
      ring
    _ = (∑ j, h ^ t.order * (coeff j * t.stageWeight T j)) / t.orderedWeight := by
      rw [← Finset.sum_div]
    _ = h ^ t.order * (∑ j, coeff j * t.stageWeight T j) / t.orderedWeight := by
      rw [← Finset.mul_sum]
    _ = h ^ t.order * ((∑ j, coeff j * t.stageWeight T j) / t.orderedWeight) :=
      mul_div_assoc _ _ _

/-- The next partial stage series is `h` times the `A`-combination of the stage series. -/
private theorem seriesIncrement_succ_eq {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (i : Fin s) (h : ℝ) :
    seriesIncrement T (q + 1) f y i h =
      h • ∑ j, T.A i j • stageOrderedSeries T (q + 1) f y j h := by
  rw [h_smul_childSeries, seriesIncrement]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [stageSeriesCoeff]

/-- The truncated update series is `h` times the `b`-combination of the stage series. -/
private theorem weightSeries_eq {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) :
    h • ∑ j, T.b j • stageOrderedSeries T (q + 1) f y j h =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe (q + 1),
        (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y := by
  rw [h_smul_childSeries]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RungeKuttaTree.weight_def]
  refine congrArg (fun c : ℝ ↦ c • t.differential f y) ?_
  ring

/-- Multiplication by `h` raises the order of a vector-valued big-O bound by one. -/
private theorem smul_h_sum_isBigO {s : ℕ} (coeff : Fin s → ℝ) {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Fin s → ℝ → E}
    (he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ n) :
    (fun h ↦ h • ∑ j, coeff j • e j h) =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
  have hsum : (fun h ↦ ∑ j, coeff j • e j h) =O[𝓝 0] fun h ↦ h ^ n := by
    have hs : (fun h ↦ ∑ j, coeff j • e j h) = ∑ j, fun h ↦ coeff j • e j h := by
      ext h
      simp only [Finset.sum_apply]
    rw [hs]
    exact IsBigO.sum fun j _ ↦ (he j).const_smul_left (coeff j)
  obtain ⟨C, _, hsum⟩ := hsum.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hsum.bound] with h hh
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hle : ‖∑ j, coeff j • e j h‖ ≤ C * |h| ^ n := by
    simpa [Real.norm_eq_abs, abs_pow] using hh
  calc
    |h| * ‖∑ j, coeff j • e j h‖ ≤ |h| * (C * |h| ^ n) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = C * |h| ^ (n + 1) := by rw [mul_left_comm, ← pow_succ']

/-- The vector field on a stage expanded through order `q` differs from the stage series of
order `q + 1` by `O(h^{q+1})`. -/
private theorem f_sub_stageOrderedSeries_isBigO {s : ℕ} (T : RungeKuttaTableau s) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (j : Fin s)
    (r : ℝ → E) (hf : ContDiff ℝ (q + 1) f)
    (hr : r =O[𝓝 (0 : ℝ)] fun h ↦ h ^ (q + 1)) :
    (fun h ↦ f (y + seriesIncrement T q f y j h + r h) -
        stageOrderedSeries T (q + 1) f y j h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  let inc : ℝ → E := fun h ↦ seriesIncrement T q f y j h
  have hinc : inc =O[𝓝 0] fun h ↦ h := seriesIncrement_isBigO T q f y j
  have hv : (fun h ↦ inc h + r h) =O[𝓝 0] fun h ↦ h :=
    hinc.add (hr.trans (pow_isBigO_id (Nat.le_add_left 1 q)))
  let taylor : (ℝ → E) → ℝ → E := fun v h ↦
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v h)
  have hrem : (fun h ↦ f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hcomp := (sub_taylor_isBigO (y := y) (n := q) hf).comp_tendsto
      (hv.trans_tendsto tendsto_id)
    refine (hcomp.trans (norm_pow_isBigO hv)).congr_left fun h ↦ ?_
    rw [Function.comp_apply, ← add_assoc]
  have hpoly : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =
        ∑ k ∈ Finset.range (q + 1), fun h ↦ (k.factorial : ℝ)⁻¹ •
          (iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h + r h) -
            iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h)) := by
      ext h
      simp only [taylor, Finset.sum_apply, Finset.sum_sub_distrib, smul_sub]
    rw [hs]
    refine IsBigO.sum fun k _ ↦ ?_
    exact (sub_iteratedFDeriv_const_isBigO (k := k) (iteratedFDeriv ℝ k f y) hinc
      hr).const_smul_left _
  have hmain : (fun h ↦ taylor inc h - stageOrderedSeries T (q + 1) f y j h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : ∀ h, taylor inc h - stageOrderedSeries T (q + 1) f y j h =
        highChildSeries T q f y j h := by
      intro h
      unfold taylor
      rw [sum_deriv_seriesIncrement, add_sub_cancel_left]
    exact (highChildSeries_isBigO T q f y j).congr_left fun h ↦ (hs h).symm
  have hsplit : ∀ h, f (y + inc h + r h) - stageOrderedSeries T (q + 1) f y j h =
      (f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) +
        (taylor (fun h ↦ inc h + r h) h - taylor inc h) +
        (taylor inc h - stageOrderedSeries T (q + 1) f y j h) := by
    intro h
    rw [← sub_add_sub_cancel (f (y + inc h + r h)) (taylor inc h)
        (stageOrderedSeries T (q + 1) f y j h),
      ← sub_add_sub_cancel (f (y + inc h + r h)) (taylor (fun h ↦ inc h + r h) h)
        (taylor inc h)]
  exact ((hrem.add hpoly).add hmain).congr_left fun h ↦ (hsplit h).symm

/-- There is no rooted tree with zero vertices. -/
private theorem finsetOrderLe_zero : RungeKuttaTree.finsetOrderLe 0 = ∅ := by
  ext t
  rw [RungeKuttaTree.mem_finsetOrderLe]
  refine Iff.intro ?_ ?_
  · intro h
    exact False.elim (not_le_of_gt (RungeKuttaTree.order_pos t) h)
  · intro h
    exact False.elim (Finset.notMem_empty t h)

/-- Every stage equals its partial B-series through order `q ≤ p`, up to `O(h^{q+1})`. -/
private theorem stage_sub_seriesIncrement_isBigO {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (Y : ℝ → Fin s → E) (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hY : ∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 y))
    (hstep : ∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h y (Y h)) :
    ∀ q ≤ p, ∀ i, (fun h ↦ Y h i - y - seriesIncrement T q f y i h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
  intro q
  induction q with
  | zero =>
    intro _ i
    have hfeach (j : Fin s) : (fun h ↦ f (Y h j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      ((hf.continuous.tendsto y).comp (hY j)).isBigO_one ℝ
    have heq : (fun h ↦ Y h i - y - seriesIncrement T 0 f y i h) =ᶠ[𝓝 0]
        fun h ↦ h • ∑ j, T.A i j • f (Y h j) := by
      filter_upwards [hstep] with h hs
      have hs' := (T.isStageSolution_iff (fun _ ↦ f) 0 h y (Y h)).mp hs
      simp only [seriesIncrement, finsetOrderLe_zero, Finset.sum_empty, sub_zero]
      rw [hs' i, add_sub_cancel_left]
    refine IsBigO.congr' (smul_h_sum_isBigO (T.A i) ?_) heq.symm EventuallyEq.rfl
    intro j
    exact (hfeach j).congr_right fun _ ↦ (pow_zero _).symm
  | succ q ih =>
    intro hq i
    let rmv : Fin s → ℝ → E := fun j h ↦ Y h j - y - seriesIncrement T q f y j h
    have hrm : ∀ j, rmv j =O[𝓝 0] fun h ↦ h ^ (q + 1) := fun j ↦ ih (Nat.le_of_succ_le hq) j
    let e : Fin s → ℝ → E := fun j h ↦ f (Y h j) - stageOrderedSeries T (q + 1) f y j h
    have he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
      intro j
      refine IsBigO.congr_left (f_sub_stageOrderedSeries_isBigO T q f y j (rmv j)
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hq)) (hrm j)) fun h ↦ ?_
      unfold rmv
      rw [sub_sub, add_sub_cancel]
    have heq : (fun h ↦ Y h i - y - seriesIncrement T (q + 1) f y i h) =ᶠ[𝓝 0]
        fun h ↦ h • ∑ j, T.A i j • e j h := by
      filter_upwards [hstep] with h hs
      have hs' := (T.isStageSolution_iff (fun _ ↦ f) 0 h y (Y h)).mp hs
      rw [hs' i]
      rw [seriesIncrement_succ_eq, sub_sub, add_sub_add_left_eq_sub, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg (fun v : E ↦ h • v) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← smul_sub]
    exact IsBigO.congr' (smul_h_sum_isBigO (T.A i) he) heq.symm EventuallyEq.rfl

/-- **Gap 14.8.** Butcher's simplifying assumptions imply the corresponding tree
order bound. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_simplifying {s : ℕ}
    (T : RungeKuttaTableau s) (p η ζ : ℕ)
    (hp : p ≤ η + ζ + 1) (hp' : p ≤ 2 * η + 2)
    (hB : ∀ q < p, (∑ i, T.b i * T.c i ^ q) = ((q + 1 : ℕ) : ℝ)⁻¹)
    (hC : ∀ q < η, ∀ i, (∑ j, T.A i j * T.c j ^ q) = T.c i ^ (q + 1) / (q + 1))
    (hD : ∀ q < ζ, ∀ j, (∑ i, T.b i * T.c i ^ q * T.A i j) =
      T.b j * (1 - T.c j ^ (q + 1)) / (q + 1)) :
    T.HasAutonomousOrder p := by
  sorry

/-- **Gap 14.9.** Orthogonality of the node polynomial gives the gain in
collocation order above the number of stages. -/
theorem RungeKuttaTableau.hasAutonomousOrder_of_collocation {s : ℕ}
    (T : RungeKuttaTableau s) (hc : Function.Injective T.c) (r : ℕ)
    (hA : ∀ i j, T.A i j = ∫ t in (0 : ℝ)..T.c i, (Lagrange.basis Finset.univ T.c j).eval t)
    (hb : ∀ j, T.b j = ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ T.c j).eval t)
    (hm : ∀ q < r, (∫ t in (0 : ℝ)..1, t ^ q * ∏ i, (t - T.c i)) = 0) :
    T.HasAutonomousOrder (s + r) := by
  sorry

/-- **Gap 14.16.** The Runge--Kutta update has the truncated B-series expansion,
summing over ordered rooted trees and dividing by their ordered weights. -/
theorem RungeKuttaTableau.exists_update_bSeries {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (y : E) (Y : ℝ → Fin s → E)
    (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hY : ∀ i, Tendsto (fun h ↦ Y h i) (𝓝 0) (𝓝 y))
    (hstep : ∀ᶠ h in 𝓝 0, T.IsStageSolution (fun _ ↦ f) 0 h y (Y h)) :
    ∃ S : Finset RungeKuttaTree, (∀ t, t ∈ S ↔ t.order ≤ p) ∧
      (fun h ↦ T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ S, (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y))
        =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  refine ⟨RungeKuttaTree.finsetOrderLe p, fun t ↦ RungeKuttaTree.mem_finsetOrderLe p t, ?_⟩
  rcases p.eq_zero_or_pos with rfl | hp
  · have hfeach (j : Fin s) : (fun h ↦ f (Y h j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      ((hf.continuous.tendsto y).comp (hY j)).isBigO_one ℝ
    have heq : ∀ h, T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ RungeKuttaTree.finsetOrderLe 0,
          (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y) =
        h • ∑ j, T.b j • f (Y h j) := by
      intro h
      rw [T.update_def]
      simp only [finsetOrderLe_zero, Finset.sum_empty, add_zero, add_sub_cancel_left]
    exact (smul_h_sum_isBigO T.b (fun j ↦ (hfeach j).congr_right fun _ ↦
      (pow_zero _).symm)).congr_left fun h ↦ (heq h).symm
  · have hp' : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    have hstage (i : Fin s) :
        (fun h ↦ Y h i - y - seriesIncrement T (p - 1) f y i h) =O[𝓝 0]
          fun h ↦ h ^ ((p - 1) + 1) :=
      stage_sub_seriesIncrement_isBigO T p f y Y hf hY hstep (p - 1) (Nat.sub_le _ _) i
    let rmv : Fin s → ℝ → E := fun i h ↦ Y h i - y - seriesIncrement T (p - 1) f y i h
    let e : Fin s → ℝ → E := fun j h ↦ f (Y h j) - stageOrderedSeries T p f y j h
    have he : ∀ j, e j =O[𝓝 0] fun h ↦ h ^ p := by
      intro j
      have hle : (p - 1) + 1 ≤ p + 1 := by rw [hp']; exact Nat.le_succ _
      refine IsBigO.congr (f_sub_stageOrderedSeries_isBigO T (p - 1) f y j (rmv j)
        (hf.of_le (by exact_mod_cast hle)) (hstage j)) (fun h ↦ ?_)
        fun h ↦ congrArg (fun n ↦ h ^ n) hp'
      unfold rmv
      rw [sub_sub, add_sub_cancel, hp']
    have heq : ∀ h, T.update (fun _ ↦ f) 0 h y (Y h) -
        (y + ∑ t ∈ RungeKuttaTree.finsetOrderLe p,
          (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f y) =
        h • ∑ j, T.b j • e j h := by
      intro h
      have hw := weightSeries_eq T (p - 1) f y h
      rw [hp'] at hw
      rw [T.update_def, add_sub_add_left_eq_sub, ← hw, ← smul_sub, ← Finset.sum_sub_distrib]
      refine congrArg (fun v : E ↦ h • v) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← smul_sub]
    exact (smul_h_sum_isBigO T.b he).congr_left fun h ↦ (heq h).symm


/-- A curve vanishing at the origin is `O(h^{n+1})` when its derivative is `O(h^n)`. -/
private theorem sub_zero_isBigO_of_deriv_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g φ : ℝ → E} {n : ℕ} (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (φ t) t)
    (h0 : g 0 = 0) (hφ : φ =O[𝓝 0] fun t ↦ t ^ n) : g =O[𝓝 0] fun t ↦ t ^ (n + 1) := by
  obtain ⟨C, hC, hφ⟩ := hφ.exists_nonneg
  rcases Metric.mem_nhds_iff.mp (hg.and hφ.bound) with ⟨δ, hδ, hsub⟩
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hlt : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
  have hon : ∀ z, |z| ≤ |h| → HasDerivAt g (φ z) z ∧ ‖φ z‖ ≤ C * |z| ^ n := by
    intro z hz
    have hzball : dist z (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hz hlt
    simpa [Real.norm_eq_abs, abs_pow] using hsub hzball
  have hseg : ∀ z ∈ segment ℝ (0 : ℝ) h, HasDerivAt g (φ z) z ∧ ‖φ z‖ ≤ C * |h| ^ n := by
    intro z hz
    rw [segment_eq_image ℝ] at hz
    rcases hz with ⟨θ, hθ, hz⟩
    have hzmul : z = θ * h := by simpa [smul_eq_mul] using hz.symm
    have hθ1 : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
    have hzabs : |z| ≤ |h| := by
      rw [hzmul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg h) hθ1
    have hz' := hon z hzabs
    exact ⟨hz'.1, hz'.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg z) hzabs n) hC)⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hseg z hz).1.hasDerivWithinAt) (fun z hz ↦ (hseg z hz).2)
    (convex_segment (0 : ℝ) h) (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
  rw [h0, sub_zero] at hmv
  rw [Real.norm_eq_abs, abs_pow]
  calc
    ‖g h‖ ≤ C * |h| ^ n * |h| := by simpa [Real.norm_eq_abs] using hmv
    _ = C * |h| ^ (n + 1) := by rw [mul_assoc, ← pow_succ]

/-- A scalar multiple of `h^k` that is `O(h^m)` for `k < m` has vanishing coefficient. -/
private theorem mul_pow_isBigO_eq_zero {c : ℝ} {k m : ℕ} (hk : k < m)
    (hO : (fun h : ℝ ↦ c * h ^ k) =O[𝓝 0] fun h ↦ h ^ m) : c = 0 := by
  obtain ⟨C, hC, hb⟩ := hO.exists_nonneg
  by_contra hc
  have habs : 0 < |c| := abs_pos.mpr hc
  have hpow : Tendsto (fun h : ℝ ↦ C * |h| ^ (m - k)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [abs_zero, zero_pow (Nat.sub_pos_of_lt hk).ne'] using
      ((continuous_abs.tendsto (0 : ℝ)).pow (m - k)).const_mul C
  rcases Metric.mem_nhds_iff.mp ((hpow.eventually (Metric.ball_mem_nhds (0 : ℝ) habs)).and
      hb.bound) with ⟨ε, hε, hsub⟩
  let h0 : ℝ := ε / 2
  have h0pos : 0 < h0 := by positivity
  have h0ball : h0 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [h0, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0pos]
    linarith
  rcases hsub h0ball with ⟨hlt, hbd⟩
  have hlt' : C * |h0| ^ (m - k) < |c| := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hC (pow_nonneg (abs_nonneg h0) _))] at hlt
    exact hlt
  have hle : |c| * |h0| ^ k ≤ C * |h0| ^ m := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hbd
  have hdiv : |c| ≤ C * |h0| ^ (m - k) := by
    have habs0 : |h0| = h0 := abs_of_pos h0pos
    have hpowk : 0 < |h0| ^ k := by rw [habs0]; exact pow_pos h0pos k
    have hm : (m - k) + k = m := Nat.sub_add_cancel hk.le
    have hrewrite : C * |h0| ^ m = C * |h0| ^ (m - k) * |h0| ^ k := by
      refine (congrArg (fun n : ℕ ↦ C * |h0| ^ n) hm.symm).trans ?_
      rw [pow_add, mul_assoc]
    rw [hrewrite] at hle
    exact (mul_le_mul_iff_of_pos_right hpowk).mp hle
  exact lt_irrefl |c| (hdiv.trans_lt hlt')

/-- Truncated elementary series `∑_{|t| ≤ q} (h^{|t|} c(t)) • F(t)`. -/
private def poweredSeries (c : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q, (h ^ t.order * c t) • t.differential f y

/-- Formal derivative series `∑_{|t| ≤ q} (h^{|t| - 1} d(t)) • F(t)`. -/
private def derivSeries (d : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) : E :=
  ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
    (h ^ (t.order - 1) * d t) • t.differential f y

/-- The elementary differential along a partial series expands over ordered child tuples. -/
private theorem iteratedFDeriv_poweredSeries (c : RungeKuttaTree → ℝ) (q k : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) :
    iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ poweredSeries c q f y h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        ((h ^ ∑ i, (g i).order) * ∏ i, c (g i)) •
          (RungeKuttaTree.node k g).differential f y := by
  have hsum := (iteratedFDeriv ℝ k f y).map_sum_finset
    (fun (_ : Fin k) t ↦ (h ^ t.order * c t) • t.differential f y)
    (fun _ ↦ RungeKuttaTree.finsetOrderLe q)
  rw [poweredSeries, hsum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, RungeKuttaTree.differential_node,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- One ordered child tuple in a derivative series. -/
private def coeffChild (d : RungeKuttaTree → ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) {k : ℕ} (g : Fin k → RungeKuttaTree) : E :=
  (h ^ ((RungeKuttaTree.node k g).order - 1) * d (RungeKuttaTree.node k g)) •
    (RungeKuttaTree.node k g).differential f y

/-- Child tuples whose parent has order greater than `q + 1`. -/
private def highCoeffSeries (d : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) : E :=
  ∑ k ∈ Finset.range (q + 1),
    ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
      fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
      coeffChild d f y h g

/-- The normalized derivative of a partial series is the sum over child tuples. -/
private theorem factorial_poweredSeries (c d : RungeKuttaTree → ℝ)
    (hrel : ∀ k (g : Fin k → RungeKuttaTree),
      (k.factorial : ℝ)⁻¹ * ∏ i, c (g i) = d (RungeKuttaTree.node k g))
    (q k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (h : ℝ) :
    (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ poweredSeries c q f y h) =
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
        coeffChild d f y h g := by
  rw [iteratedFDeriv_poweredSeries, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  unfold coeffChild
  rw [smul_smul, mul_left_comm, hrel k g, RungeKuttaTree.order_node, Nat.add_sub_cancel_left]

/-- The Taylor polynomial of a partial series splits into the derivative series through
order `q + 1` and a higher-order remainder. -/
private theorem sum_deriv_poweredSeries (c d : RungeKuttaTree → ℝ)
    (hrel : ∀ k (g : Fin k → RungeKuttaTree),
      (k.factorial : ℝ)⁻¹ * ∏ i, c (g i) = d (RungeKuttaTree.node k g))
    (q : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (h : ℝ) :
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ poweredSeries c q f y h) =
      derivSeries d (q + 1) f y h + highCoeffSeries d q f y h := by
  rw [Finset.sum_congr rfl fun k _ ↦ factorial_poweredSeries c d hrel q k f y h]
  have hsplit (k : ℕ) :
      ∑ g ∈ Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q,
          coeffChild d f y h g =
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1,
          coeffChild d f y h g +
        ∑ g ∈ (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
            fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
          coeffChild d f y h g := by
    let S := Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q
    let pred : (Fin k → RungeKuttaTree) → Prop :=
      fun g ↦ (RungeKuttaTree.node k g).order ≤ q + 1
    rw [sum_filter_split (p := pred) S]
    refine congrArg (fun t : E ↦ ∑ g ∈ S.filter pred, coeffChild d f y h g + t) ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    exact Finset.filter_congr fun g _ ↦
      (Nat.not_le : ¬ (RungeKuttaTree.node k g).order ≤ q + 1 ↔
        q + 1 < (RungeKuttaTree.node k g).order)
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ rfl
  · unfold derivSeries coeffChild
    rw [RungeKuttaTree.sum_finsetOrderLe_succ, ← Fin.sum_univ_eq_sum_range]

/-- Child tuples above order `q + 1` contribute `O(h^{q+1})`. -/
private theorem highCoeffSeries_isBigO (d : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) :
    (fun h ↦ highCoeffSeries d q f y h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
  have hs : (fun h ↦ highCoeffSeries d q f y h) =
      ∑ k ∈ Finset.range (q + 1), ∑ g ∈
        (Fintype.piFinset fun _ : Fin k ↦ RungeKuttaTree.finsetOrderLe q).filter
          fun g ↦ q + 1 < (RungeKuttaTree.node k g).order,
        fun h ↦ coeffChild d f y h g := by
    ext h
    simp only [highCoeffSeries, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun k _ ↦ IsBigO.sum fun g hg ↦ ?_
  unfold coeffChild
  refine isBigO_pow_smul ?_ _ _
  have hlt : q + 1 < (RungeKuttaTree.node k g).order := (Finset.mem_filter.mp hg).2
  omega

/-- A partial elementary series begins with the linear term in `h`. -/
private theorem poweredSeries_isBigO (c : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) :
    (fun h : ℝ ↦ poweredSeries c q f y h) =O[𝓝 0] fun h ↦ h := by
  have hs : (fun h : ℝ ↦ poweredSeries c q f y h) =
      ∑ t ∈ RungeKuttaTree.finsetOrderLe q,
        fun h ↦ (h ^ t.order * c t) • t.differential f y := by
    ext h
    simp only [poweredSeries, Finset.sum_apply]
  rw [hs]
  refine IsBigO.sum fun t _ ↦ ?_
  exact (isBigO_pow_smul (Nat.succ_le_of_lt (RungeKuttaTree.order_pos t)) (c t)
    (t.differential f y)).congr_right fun h ↦ pow_one h

/-- The vector field on a partial series of order `q` differs from the derivative series of
order `q + 1` by `O(h^{q+1})`, when the coefficients satisfy the tree recurrence. -/
private theorem f_sub_derivSeries (c d : RungeKuttaTree → ℝ)
    (hrel : ∀ k (g : Fin k → RungeKuttaTree),
      (k.factorial : ℝ)⁻¹ * ∏ i, c (g i) = d (RungeKuttaTree.node k g))
    (q : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E)
    (r : ℝ → E) (hf : ContDiff ℝ (q + 1) f)
    (hr : r =O[𝓝 (0 : ℝ)] fun h ↦ h ^ (q + 1)) :
    (fun h ↦ f (y + poweredSeries c q f y h + r h) - derivSeries d (q + 1) f y h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
  let inc : ℝ → E := fun h ↦ poweredSeries c q f y h
  have hinc : inc =O[𝓝 0] fun h ↦ h := poweredSeries_isBigO c q f y
  have hv : (fun h ↦ inc h + r h) =O[𝓝 0] fun h ↦ h :=
    hinc.add (hr.trans (pow_isBigO_id (Nat.le_add_left 1 q)))
  let taylor : (ℝ → E) → ℝ → E := fun v h ↦
    ∑ k ∈ Finset.range (q + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ v h)
  have hrem : (fun h ↦ f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hcomp := (sub_taylor_isBigO (y := y) (n := q) hf).comp_tendsto
      (hv.trans_tendsto tendsto_id)
    refine (hcomp.trans (norm_pow_isBigO hv)).congr_left fun h ↦ ?_
    rw [Function.comp_apply, ← add_assoc]
  have hpoly : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : (fun h ↦ taylor (fun h ↦ inc h + r h) h - taylor inc h) =
        ∑ k ∈ Finset.range (q + 1), fun h ↦ (k.factorial : ℝ)⁻¹ •
          (iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h + r h) -
            iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ inc h)) := by
      ext h
      simp only [taylor, Finset.sum_apply, Finset.sum_sub_distrib, smul_sub]
    rw [hs]
    refine IsBigO.sum fun k _ ↦ ?_
    exact (sub_iteratedFDeriv_const_isBigO (k := k) (iteratedFDeriv ℝ k f y) hinc
      hr).const_smul_left _
  have hmain : (fun h ↦ taylor inc h - derivSeries d (q + 1) f y h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
    have hs : ∀ h, taylor inc h - derivSeries d (q + 1) f y h =
        highCoeffSeries d q f y h := by
      intro h
      unfold taylor
      rw [sum_deriv_poweredSeries c d hrel q f y h, add_sub_cancel_left]
    exact (highCoeffSeries_isBigO d q f y).congr_left fun h ↦ (hs h).symm
  have hsplit : ∀ h, f (y + inc h + r h) - derivSeries d (q + 1) f y h =
      (f (y + inc h + r h) - taylor (fun h ↦ inc h + r h) h) +
        (taylor (fun h ↦ inc h + r h) h - taylor inc h) +
        (taylor inc h - derivSeries d (q + 1) f y h) := by
    intro h
    rw [← sub_add_sub_cancel (f (y + inc h + r h)) (taylor inc h)
        (derivSeries d (q + 1) f y h),
      ← sub_add_sub_cancel (f (y + inc h + r h)) (taylor (fun h ↦ inc h + r h) h)
        (taylor inc h)]
  exact ((hrem.add hpoly).add hmain).congr_left fun h ↦ (hsplit h).symm

/-- The map `r ↦ r ^ n * c` has derivative `r ^ (n - 1) * (n * c)`. -/
private theorem hasDerivAt_pow_mul_const (n : ℕ) (c h : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r ^ n * c) (h ^ (n - 1) * ((n : ℝ) * c)) h := by
  have base := ((hasDerivAt_pow n h).const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ mul_comm (r ^ n) c)
  exact base.congr_deriv (by rw [mul_left_comm, ← mul_assoc, mul_comm])

/-- Differentiating a truncated elementary series multiplies each coefficient by the order. -/
private theorem hasDerivAt_poweredSeries (c : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) :
    HasDerivAt (poweredSeries c q f y)
      (derivSeries (fun t ↦ (t.order : ℝ) * c t) q f y h) h := by
  unfold poweredSeries derivSeries
  exact HasDerivAt.fun_sum fun t _ ↦
    (hasDerivAt_pow_mul_const t.order (c t) h).smul_const (t.differential f y)

/-- The exact B-series coefficient `1 / (γ(t) σ(t))`. -/
private def treeExactCoeff (t : RungeKuttaTree) : ℝ :=
  ((t.density : ℝ) * t.orderedWeight)⁻¹

/-- The exact coefficients satisfy the Butcher recurrence of an elementary differential. -/
private theorem treeExactCoeff_rel (m : ℕ) (g : Fin m → RungeKuttaTree) :
    (m.factorial : ℝ)⁻¹ * ∏ i, treeExactCoeff (g i) =
      ((RungeKuttaTree.node m g).order : ℝ) * treeExactCoeff (RungeKuttaTree.node m g) := by
  unfold treeExactCoeff
  rw [RungeKuttaTree.density_node, RungeKuttaTree.orderedWeight_node, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_prod, Nat.cast_prod]
  have horder : ((RungeKuttaTree.node m g).order : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (RungeKuttaTree.order_pos _).ne'
  have hden (i : Fin m) : ((g i).density : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (RungeKuttaTree.density_pos _).ne'
  have how (i : Fin m) : ((g i).orderedWeight : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (RungeKuttaTree.orderedWeight_pos _).ne'
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_pos.ne'
  have hpd : (∏ i, ((g i).density : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i
  have hpw : (∏ i, ((g i).orderedWeight : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ how i
  simp only [mul_inv, Finset.prod_mul_distrib]
  field_simp [horder, hfac, hpd, hpw]
  have hregroup :
      (((∏ x, ((g x).density : ℝ)⁻¹) * ∏ x, ((g x).orderedWeight : ℝ)⁻¹) *
          ∏ i, ((g i).density : ℝ)) * ∏ i, ((g i).orderedWeight : ℝ) =
        ((∏ x, ((g x).density : ℝ)⁻¹) * ∏ i, ((g i).density : ℝ)) *
          ((∏ x, ((g x).orderedWeight : ℝ)⁻¹) * ∏ i, ((g i).orderedWeight : ℝ)) := by
    ring
  have hd (i : Fin m) : ((g i).density : ℝ)⁻¹ * (g i).density = 1 := inv_mul_cancel₀ (hden i)
  have hw (i : Fin m) : ((g i).orderedWeight : ℝ)⁻¹ * (g i).orderedWeight = 1 :=
    inv_mul_cancel₀ (how i)
  simp only [← inv_eq_one_div]
  rw [hregroup, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [hd, hw, Finset.prod_const_one, mul_one]

/-- Every positive power of the origin vanishes, so a truncated series does too. -/
private theorem poweredSeries_zero (c : RungeKuttaTree → ℝ) (q : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) :
    poweredSeries c q f y 0 = 0 := by
  unfold poweredSeries
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [zero_pow (RungeKuttaTree.order_pos t).ne', zero_mul, zero_smul]

/-- The order-zero series is empty for every step size. -/
private theorem poweredSeries_order_zero (c : RungeKuttaTree → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (y : E) (h : ℝ) :
    poweredSeries c 0 f y h = 0 := by
  unfold poweredSeries
  rw [finsetOrderLe_zero, Finset.sum_empty]

/-- The exact flow agrees with the B-series of `treeExactCoeff` through every order `q ≤ p`. -/
private theorem exactSeries_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u : ℝ → E} {p : ℕ} (hf : ContDiff ℝ (p + 1 : ℕ) f)
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) :
    ∀ q ≤ p, (fun h ↦ u h - u 0 - poweredSeries treeExactCoeff q f (u 0) h) =O[𝓝 0]
      fun h ↦ h ^ (q + 1) := by
  intro q
  induction q with
  | zero =>
    intro _
    have hdu : HasDerivAt u (f (u 0)) 0 := hu.self_of_nhds
    have hu0 : Tendsto u (𝓝 0) (𝓝 (u 0)) := hdu.continuousAt.tendsto
    have hφ : (fun t ↦ f (u t)) =O[𝓝 0] (fun t ↦ t ^ 0) :=
      (((hf.continuous.tendsto (u 0)).comp hu0).isBigO_one ℝ).congr_right
        fun _ ↦ (pow_zero _).symm
    have hg : ∀ᶠ t in 𝓝 0, HasDerivAt (fun h ↦ u h - u 0) (f (u t)) t := by
      filter_upwards [hu] with t ht
      exact ht.sub_const (u 0)
    refine (sub_zero_isBigO_of_deriv_isBigO hg (sub_self _) hφ).congr_left fun h ↦ ?_
    rw [poweredSeries_order_zero, sub_zero]
  | succ q ih =>
    intro hq
    let r : ℝ → E := fun h ↦ u h - u 0 - poweredSeries treeExactCoeff q f (u 0) h
    have hr : r =O[𝓝 0] fun h ↦ h ^ (q + 1) := ih (Nat.le_of_succ_le hq)
    have hfr : (fun h ↦ f (u h) - derivSeries (fun t ↦ (t.order : ℝ) * treeExactCoeff t)
        (q + 1) f (u 0) h) =O[𝓝 0] fun h ↦ h ^ (q + 1) := by
      refine IsBigO.congr_left (f_sub_derivSeries treeExactCoeff
        (fun t ↦ (t.order : ℝ) * treeExactCoeff t) treeExactCoeff_rel q f (u 0) r
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hq)) hr) fun h ↦ ?_
      have hcancel : u 0 + poweredSeries treeExactCoeff q f (u 0) h + r h = u h := by
        unfold r
        rw [sub_sub, add_sub_cancel]
      rw [hcancel]
    refine sub_zero_isBigO_of_deriv_isBigO ?_ ?_ hfr
    · filter_upwards [hu] with t ht
      exact (ht.sub_const (u 0)).sub
        (hasDerivAt_poweredSeries treeExactCoeff (q + 1) f (u 0) t)
    · rw [poweredSeries_zero, sub_zero, sub_self]

/-- The ordered rooted trees of order at most `p`. -/
private abbrev ordLe (p : ℕ) := RungeKuttaTree.finsetOrderLe p

/-- An enumeration of the trees of order at most `p`. -/
private def treeEquiv (p : ℕ) : ordLe p ≃ Fin (ordLe p).card :=
  (ordLe p).equivFin

/-- Every child of a tree of order at most `p` again has order at most `p`. -/
private theorem child_mem_ordLe {p m : ℕ} {g : Fin m → RungeKuttaTree}
    (ht : RungeKuttaTree.node m g ∈ ordLe p) (k : Fin m) : g k ∈ ordLe p := by
  rw [RungeKuttaTree.mem_finsetOrderLe] at ht ⊢
  rw [RungeKuttaTree.order_node] at ht
  have hk : (g k).order ≤ ∑ i, (g i).order :=
    Finset.single_le_sum (f := fun i ↦ (g i).order) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)
  omega

/-- The monomial stage weight, multiplying one factor for each ordered child. -/
private def stageMonomial {s : ℕ} (T : RungeKuttaTableau s) : RungeKuttaTree → Fin s → ℝ
  | .node _ g, i => ∑ j, T.A i j * ∏ k, stageMonomial T (g k) j

/-- The monomial stage weight is the elementary stage weight of the same tree. -/
private theorem stageMonomial_eq {s : ℕ} (T : RungeKuttaTableau s) (t : RungeKuttaTree)
    (i : Fin s) : stageMonomial T t i = ∑ j, T.A i j * t.stageWeight T j := by
  induction t generalizing i with
  | node _ g ih =>
    simp only [stageMonomial, RungeKuttaTree.stageWeight_node]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun z ↦ T.A i j * z) (Finset.prod_congr rfl fun k _ ↦ ih k j)

/-- Summing the monomial stage weights against `b` recovers the elementary weight. -/
private theorem weight_stageMonomial {s : ℕ} (T : RungeKuttaTableau s) (m : ℕ)
    (g : Fin m → RungeKuttaTree) :
    ∑ i, T.b i * ∏ k, stageMonomial T (g k) i = (RungeKuttaTree.node m g).weight T := by
  simp only [RungeKuttaTree.weight_def, RungeKuttaTree.stageWeight_node]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (fun z ↦ T.b i * z)
    (Finset.prod_congr rfl fun k _ ↦ stageMonomial_eq T (g k) i)

/-- Coordinate of the separating field indexed by a tree: the product of the child coordinates. -/
private def sepAt (p : ℕ) (y : EuclideanSpace ℝ (Fin (ordLe p).card)) :
    (t : RungeKuttaTree) → t ∈ ordLe p → ℝ
  | .node _ g, ht => ∏ k, y (treeEquiv p ⟨g k, child_mem_ordLe ht k⟩)

/-- The Hairer–Nørsett–Wanner monomial field, with one coordinate for each tree. -/
private def sepField (p : ℕ) (y : EuclideanSpace ℝ (Fin (ordLe p).card)) :
    EuclideanSpace ℝ (Fin (ordLe p).card) :=
  WithLp.toLp 2 fun i ↦ sepAt p y ((treeEquiv p).symm i).1 ((treeEquiv p).symm i).2

/-- Each coordinate of the separating field is a smooth monomial. -/
private theorem sepAt_contDiff (p n : ℕ) (t : RungeKuttaTree) (ht : t ∈ ordLe p) :
    ContDiff ℝ n fun y : EuclideanSpace ℝ (Fin (ordLe p).card) ↦ sepAt p y t ht := by
  cases t with
  | node _ g =>
    exact contDiff_prod fun _ _ ↦ contDiff_piLp_apply (p := (2 : ENNReal))

/-- The separating field is smooth. -/
private theorem sepField_contDiff (p n : ℕ) : ContDiff ℝ n (sepField p) :=
  contDiff_piLp' (2 : ENNReal) fun i ↦
    sepAt_contDiff p n ((treeEquiv p).symm i).1 ((treeEquiv p).symm i).2

/-- The exact solution `u(h)_t = h^{|t|} / γ(t)` of the separating equation. -/
private def exactMonomial (p : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin (ordLe p).card) :=
  WithLp.toLp 2 fun i ↦
    h ^ ((treeEquiv p).symm i).1.order / (((treeEquiv p).symm i).1.density : ℝ)

/-- The coordinatewise derivative of `exactMonomial`. -/
private def monomialDeriv (p : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin (ordLe p).card) :=
  WithLp.toLp 2 fun i ↦
    (((treeEquiv p).symm i).1.order : ℝ) * h ^ (((treeEquiv p).symm i).1.order - 1) /
      (((treeEquiv p).symm i).1.density : ℝ)

/-- On the exact monomial, the separating field reproduces the differentiated coordinates. -/
private theorem sepAt_exactMonomial (p : ℕ) (h : ℝ) (t : RungeKuttaTree) (ht : t ∈ ordLe p) :
    sepAt p (exactMonomial p h) t ht =
      (t.order : ℝ) * h ^ (t.order - 1) / (t.density : ℝ) := by
  cases t with
  | node m g =>
    simp only [sepAt, exactMonomial, PiLp.toLp_apply, Equiv.symm_apply_apply]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hsub : ∑ k : Fin m, (g k).order = (RungeKuttaTree.node m g).order - 1 := by
      rw [RungeKuttaTree.order_node]
      omega
    rw [hsub, RungeKuttaTree.density_node, Nat.cast_mul, Nat.cast_prod]
    have hord : ((RungeKuttaTree.node m g).order : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (RungeKuttaTree.order_pos _).ne'
    have hpd : (∏ k : Fin m, ((g k).density : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Nat.cast_ne_zero.mpr (RungeKuttaTree.density_pos _).ne'
    field_simp [hord, hpd]

/-- The derivative of the exact monomial is the separating field along that monomial. -/
private theorem monomialDeriv_eq (p : ℕ) (h : ℝ) :
    monomialDeriv p h = sepField p (exactMonomial p h) := by
  refine PiLp.ext fun i ↦ ?_
  simp only [monomialDeriv, sepField, PiLp.toLp_apply]
  exact (sepAt_exactMonomial p h _ ((treeEquiv p).symm i).2).symm

/-- The exact monomial solves the autonomous separating equation. -/
private theorem hasDerivAt_exactMonomial (p : ℕ) (h : ℝ) :
    HasDerivAt (exactMonomial p) (sepField p (exactMonomial p h)) h := by
  let L := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ
    (fun _ : Fin (ordLe p).card ↦ ℝ)).symm
  have hpi : HasDerivAt (fun h i ↦ h ^ ((treeEquiv p).symm i).1.order /
      (((treeEquiv p).symm i).1.density : ℝ))
      (fun i ↦ (((treeEquiv p).symm i).1.order : ℝ) *
        h ^ (((treeEquiv p).symm i).1.order - 1) /
        (((treeEquiv p).symm i).1.density : ℝ)) h := by
    rw [hasDerivAt_pi]
    intro i
    exact (hasDerivAt_pow _ h).div_const _
  have hcomp := L.hasFDerivAt.comp_hasDerivAt h hpi
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp [exactMonomial, L, PiLp.coe_symm_continuousLinearEquiv]
  · rw [← monomialDeriv_eq]
    simp [monomialDeriv, L]

/-- Stage values whose tree coordinate is the monomial stage weight times `h^{|t|}`. -/
private def stageCurve {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ) (i : Fin s) :
    EuclideanSpace ℝ (Fin (ordLe p).card) :=
  WithLp.toLp 2 fun a ↦
    stageMonomial T ((treeEquiv p).symm a).1 i * h ^ ((treeEquiv p).symm a).1.order

/-- A child product of stage curves is the product of monomial weights times one power of `h`. -/
private theorem sepAt_stageCurve {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ) (j : Fin s)
    {m : ℕ} {g : Fin m → RungeKuttaTree} (ht : RungeKuttaTree.node m g ∈ ordLe p) :
    sepAt p (stageCurve T p h j) (RungeKuttaTree.node m g) ht =
      (∏ k, stageMonomial T (g k) j) * h ^ ∑ k, (g k).order := by
  simp only [sepAt, stageCurve, PiLp.toLp_apply, Equiv.symm_apply_apply, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Each coordinate of a monomial stage satisfies the Runge--Kutta stage equation. -/
private theorem stage_coord {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ) (i : Fin s)
    (a : Fin (ordLe p).card) :
    stageCurve T p h i a = h * ∑ j, T.A i j * (sepField p (stageCurve T p h j) a) := by
  rcases hsub : (treeEquiv p).symm a with ⟨t, ht⟩
  cases t with
  | node m g =>
    have hleft : stageCurve T p h i a =
        stageMonomial T (RungeKuttaTree.node m g) i *
          h ^ (RungeKuttaTree.node m g).order := by
      simp [stageCurve, PiLp.toLp_apply, hsub]
    have hright (j : Fin s) : sepField p (stageCurve T p h j) a =
        sepAt p (stageCurve T p h j) (RungeKuttaTree.node m g) ht := by
      simp [sepField, PiLp.toLp_apply, hsub]
    rw [hleft]
    simp only [hright]
    simp only [stageMonomial, RungeKuttaTree.order_node, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sepAt_stageCurve T p h j ht, pow_add, pow_one]
    ring

/-- A coordinate of a finite sum in Euclidean space is the sum of the coordinates. -/
private theorem euclidSum_apply {n ι : ℕ} (f : Fin ι → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    (∑ j, f j) a = ∑ j, f j a := by
  induction (Finset.univ : Finset (Fin ι)) using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ _ => simp

/-- The monomial stages solve the separating stage equations at the origin. -/
private theorem stageCurve_isSolution {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ) :
    T.IsStageSolution (fun _ ↦ sepField p) 0 h 0 (fun i ↦ stageCurve T p h i) := by
  rw [T.isStageSolution_iff]
  intro i
  refine PiLp.ext fun a ↦ ?_
  simp only [zero_add, PiLp.smul_apply, euclidSum_apply, smul_eq_mul]
  exact stage_coord T p h i a

/-- Monomial stages tend to the origin with the step size. -/
private theorem stageCurve_tendsto {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (i : Fin s) :
    Tendsto (fun h ↦ stageCurve T p h i) (𝓝 0) (𝓝 0) := by
  let L := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ
    (fun _ : Fin (ordLe p).card ↦ ℝ)).symm
  have hpi : Tendsto (fun h a ↦ stageMonomial T ((treeEquiv p).symm a).1 i *
      h ^ ((treeEquiv p).symm a).1.order) (𝓝 0) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro a
    have hord : ((treeEquiv p).symm a).1.order ≠ 0 := (RungeKuttaTree.order_pos _).ne'
    simpa [zero_pow hord, mul_zero] using
      (((continuous_pow ((treeEquiv p).symm a).1.order).tendsto (0 : ℝ)).const_mul
        (stageMonomial T ((treeEquiv p).symm a).1 i))
  simpa [stageCurve, L, Function.comp_def, PiLp.coe_symm_continuousLinearEquiv, map_zero L] using
    (L.continuous.tendsto (0 : Fin (ordLe p).card → ℝ)).comp hpi

/-- The update of the monomial stages has tree coordinate `b(t) h^{|t|}`. -/
private theorem update_coord {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ)
    (t : RungeKuttaTree) (ht : t ∈ ordLe p) :
    T.update (fun _ ↦ sepField p) 0 h 0 (fun i ↦ stageCurve T p h i)
        (treeEquiv p ⟨t, ht⟩) = t.weight T * h ^ t.order := by
  rw [T.update_def]
  simp only [zero_add, PiLp.smul_apply, euclidSum_apply, smul_eq_mul]
  have hfield (j : Fin s) : sepField p (stageCurve T p h j) (treeEquiv p ⟨t, ht⟩) =
      sepAt p (stageCurve T p h j) t ht := by
    simp [sepField, PiLp.toLp_apply, Equiv.symm_apply_apply]
  simp only [hfield]
  cases t with
  | node m g =>
    simp only [sepAt_stageCurve T p h _ ht]
    have hfactor : ∀ i, T.b i * ((∏ k, stageMonomial T (g k) i) * h ^ ∑ k, (g k).order) =
        (T.b i * ∏ k, stageMonomial T (g k) i) * h ^ ∑ k, (g k).order := fun i ↦ by ring
    simp only [hfactor, ← Finset.sum_mul, weight_stageMonomial, RungeKuttaTree.order_node,
      pow_add, pow_one]
    ring

/-- The exact monomial has tree coordinate `h^{|t|} / γ(t)`. -/
private theorem exactMonomial_coord (p : ℕ) (h : ℝ) (t : RungeKuttaTree) (ht : t ∈ ordLe p) :
    exactMonomial p h (treeEquiv p ⟨t, ht⟩) = h ^ t.order / (t.density : ℝ) := by
  simp [exactMonomial, PiLp.toLp_apply, Equiv.symm_apply_apply]

/-- The exact monomial vanishes at step size zero. -/
private theorem exactMonomial_zero (p : ℕ) : exactMonomial p 0 = 0 := by
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.zero_apply]
  simp only [exactMonomial, PiLp.toLp_apply]
  rw [zero_pow (RungeKuttaTree.order_pos _).ne', zero_div]

/-- One tree coordinate of the update error is `(b(t) - 1/γ(t)) h^{|t|}`. -/
private theorem update_sub_exact_coord {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ) (h : ℝ)
    (t : RungeKuttaTree) (ht : t ∈ ordLe p) :
    (T.update (fun _ ↦ sepField p) 0 h 0 (fun i ↦ stageCurve T p h i) - exactMonomial p h)
        (treeEquiv p ⟨t, ht⟩) =
      (t.weight T - (t.density : ℝ)⁻¹) * h ^ t.order := by
  rw [PiLp.sub_apply, update_coord, exactMonomial_coord]
  have hd : (t.density : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (RungeKuttaTree.density_pos t).ne'
  field_simp [hd]

/-- A Euclidean big-O bound passes to each coordinate. -/
private theorem euclidCoord_isBigO {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {i : Fin n} (hf : f =O[𝓝 0] φ) : (fun h ↦ f h i) =O[𝓝 0] φ := by
  obtain ⟨C, _, hb⟩ := hf.exists_nonneg
  refine IsBigO.of_bound (‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * C) ?_
  filter_upwards [hb.bound] with h hh
  calc
    ‖f h i‖ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * ‖f h‖ :=
      ContinuousLinearMap.le_opNorm (EuclideanSpace.proj (𝕜 := ℝ) i) (f h)
    _ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * (C * ‖φ h‖) :=
      mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = (‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * C) * ‖φ h‖ := (mul_assoc _ _ _).symm

/-- Autonomous order forces every elementary weight of order at most `p` to equal `1/γ(t)`. -/
private theorem weight_eq_density_inv_of_hasAutonomousOrder {s : ℕ} (T : RungeKuttaTableau s)
    (p : ℕ) (hord : T.HasAutonomousOrder p) (t : RungeKuttaTree) (ht : t.order ≤ p) :
    t.weight T = (t.density : ℝ)⁻¹ := by
  have htmem : t ∈ ordLe p := (RungeKuttaTree.mem_finsetOrderLe p t).mpr ht
  have hbig := hord (ordLe p).card (sepField p) (exactMonomial p)
    (fun h i ↦ stageCurve T p h i) (sepField_contDiff p (p + 1))
    (Eventually.of_forall fun h ↦ hasDerivAt_exactMonomial p h)
    (fun i ↦ by simpa [exactMonomial_zero p] using stageCurve_tendsto T p i)
    (Eventually.of_forall fun h ↦ by
      rw [exactMonomial_zero p]
      exact stageCurve_isSolution T p h)
  have hzero :
      (fun h ↦ T.update (fun _ ↦ sepField p) 0 h 0 (fun i ↦ stageCurve T p h i) -
        exactMonomial p h) =O[𝓝 0] fun h ↦ h ^ (p + 1) :=
    hbig.congr_left fun h ↦ by rw [exactMonomial_zero p]
  have hcoord := euclidCoord_isBigO (i := treeEquiv p ⟨t, htmem⟩) hzero
  have hmul := hcoord.congr_left fun h ↦ update_sub_exact_coord T p h t htmem
  exact sub_eq_zero.mp (mul_pow_isBigO_eq_zero (Nat.lt_succ_of_le ht) hmul)

/-- The elementary weight equations give autonomous order `p`. -/
private theorem hasAutonomousOrder_of_treeWeight {s : ℕ} (T : RungeKuttaTableau s) (p : ℕ)
    (hw : ∀ t : RungeKuttaTree, t.order ≤ p → t.weight T = ((t.density : ℝ)⁻¹)) :
    T.HasAutonomousOrder p := by
  intro n f u Y hf hu hY hstep
  obtain ⟨S, hS, hupd⟩ := T.exists_update_bSeries p f (u 0) Y hf hY hstep
  have hexact := exactSeries_isBigO hf hu p le_rfl
  have hset : S = RungeKuttaTree.finsetOrderLe p := by
    ext t
    exact (hS t).trans (RungeKuttaTree.mem_finsetOrderLe p t).symm
  have hcoeff : ∀ h, ∑ t ∈ S,
      (h ^ t.order * t.weight T / t.orderedWeight) • t.differential f (u 0) =
      poweredSeries treeExactCoeff p f (u 0) h := by
    intro h
    rw [hset]
    unfold poweredSeries
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    refine congrArg (fun c : ℝ ↦ c • t.differential f (u 0)) ?_
    rw [hw t ((RungeKuttaTree.mem_finsetOrderLe p t).mp ht)]
    unfold treeExactCoeff
    have hd : (t.density : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (RungeKuttaTree.density_pos t).ne'
    have ho : (t.orderedWeight : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (RungeKuttaTree.orderedWeight_pos t).ne'
    field_simp [hd, ho]
  have hnum := hupd.congr_left fun h ↦ by rw [hcoeff h]
  refine (hnum.sub hexact).congr_left fun h ↦ ?_
  have hsec : u h - u 0 - poweredSeries treeExactCoeff p f (u 0) h =
      u h - (u 0 + poweredSeries treeExactCoeff p f (u 0) h) := by
    rw [sub_sub]
  rw [hsec, sub_sub_sub_cancel_right]

/-- **Gap 14.6.** The rooted-tree coefficient equations characterize the order
of a Runge--Kutta tableau. -/
theorem RungeKuttaTableau.hasAutonomousOrder_iff_treeWeight {s : ℕ}
    (T : RungeKuttaTableau s) (p : ℕ) :
    T.HasAutonomousOrder p ↔ ∀ t : RungeKuttaTree, t.order ≤ p →
      t.weight T = ((t.density : ℝ)⁻¹) := by
  constructor
  · exact fun hord t ht ↦ weight_eq_density_inv_of_hasAutonomousOrder T p hord t ht
  · exact fun hw ↦ hasAutonomousOrder_of_treeWeight T p hw

end NASC

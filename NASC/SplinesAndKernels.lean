module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import NASC.Support.Analysis

/-!
# Splines and positive definite kernels

B-spline recursion and collocation, cubic spline estimates, and radial kernel positivity
and interpolation in the native Hilbert space. See gaps 11.2–11.13.
The kernel interpolation error proof uses Mathlib's self-adjointness identity for
orthogonal projection. Strict Fourier Gram positivity uses Mathlib’s finite union theorem
for proper subspaces and Vandermonde nonsingularity. The natural spline curvature
identity uses Mathlib's interval integration by parts and summation over adjacent intervals.

## Main definitions

* `NASC.bSpline`: the normalized B-spline `B_{m,i}` of order `m + 1` (Cox–de Boor recursion).
* `NASC.IsCubicSpline`: a `C²` function that is cubic on every mesh interval.
* `NASC.radialIntegral`: the Wendland integration operator `p ↦ ∫_r^1 t p(t) dt`.
* `NASC.ConditionallyPosSemidefRadial`: conditional positive semidefiniteness of order `m`.

## Main results

* `NASC.bSpline_nonneg`, `NASC.bSpline_eq_zero_of_notMem`, `NASC.sum_bSpline_eq_one`.
* `NASC.det_bSpline_collocation_ne_zero_iff` (Schoenberg–Whitney).
* `NASC.cubicSpline_curvature_identity`, `NASC.completeSpline_derivative_error_le`.
* `NASC.fourier_gram_pos_of_spectral_support`, `NASC.wendland_gram_pos`,
  `NASC.conditionallyPosSemidefRadial_iff_derivative_nonneg` (Micchelli).
* `NASC.abs_kernelInterpolation_error_le`: the power-function error bound.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix InnerProductSpace Interval ContDiff

/-- A normalized B-spline with knot sequence $t$, order $m+1$ and starting index $i$. -/
def bSpline (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | m + 1, i, x =>
    (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x +
      (t (i + m + 2) - x) / (t (i + m + 2) - t (i + 1)) * bSpline t m (i + 1) x

/-- The B-spline of order one is the indicator of the half-open knot interval. -/
theorem bSpline_zero (t : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    bSpline t 0 i x = if t i ≤ x ∧ x < t (i + 1) then 1 else 0 := by
  rfl

/-- The Cox–de Boor recursion (with Lean's convention `a / 0 = 0` at repeated knots). -/
theorem bSpline_succ (t : ℕ → ℝ) (m i : ℕ) (x : ℝ) :
    bSpline t (m + 1) i x =
      (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x +
        (t (i + m + 2) - x) / (t (i + m + 2) - t (i + 1)) * bSpline t m (i + 1) x := by
  rfl

/-- **Gap 11.2.** B-splines for nondecreasing knots vanish outside their half-open knot
support. -/
theorem bSpline_eq_zero_of_notMem (t : ℕ → ℝ) (ht : Monotone t) (m i : ℕ) {x : ℝ}
    (hx : x ∉ Ico (t i) (t (i + m + 1))) : bSpline t m i x = 0 := by
  induction m generalizing i with
  | zero =>
      simp only [Nat.add_zero, mem_Ico] at hx
      rw [bSpline_zero, ite_eq_right hx]
  | succ m ih =>
      have hright : t (i + m + 1) ≤ t (i + (m + 1) + 1) := ht (by omega)
      have hnot₀ : x ∉ Ico (t i) (t (i + m + 1)) :=
        fun hi ↦ hx ⟨hi.1, hi.2.trans_le hright⟩
      have hnot₁ : x ∉ Ico (t (i + 1)) (t (i + 1 + m + 1)) := by
        rw [show i + 1 + m + 1 = i + (m + 1) + 1 by omega]
        exact fun hi ↦ hx ⟨(ht (Nat.le_succ _)).trans hi.1, hi.2⟩
      rw [bSpline_succ, ih i hnot₀, ih (i + 1) hnot₁, mul_zero, mul_zero, add_zero]

/-- **Gap 11.2.** B-splines for nondecreasing knots are nonnegative. -/
theorem bSpline_nonneg (t : ℕ → ℝ) (ht : Monotone t) (m i : ℕ) (x : ℝ) :
    0 ≤ bSpline t m i x := by
  induction m generalizing i with
  | zero =>
      rw [bSpline_zero]
      split <;> norm_num
  | succ m ih =>
      rw [bSpline_succ]
      apply add_nonneg
      · by_cases hi : x ∈ Ico (t i) (t (i + m + 1))
        · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hi.1)
            (sub_nonneg.mpr (ht (by omega)))) (ih i)
        · rw [bSpline_eq_zero_of_notMem t ht m i hi, mul_zero]
      · by_cases hi : x ∈ Ico (t (i + 1)) (t (i + 1 + m + 1))
        · rw [show i + 1 + m + 1 = i + m + 2 by omega] at hi
          exact mul_nonneg (div_nonneg (sub_nonneg.mpr hi.2.le)
            (sub_nonneg.mpr (ht (by omega)))) (ih (i + 1))
        · rw [bSpline_eq_zero_of_notMem t ht m (i + 1) hi, mul_zero]

/-- The first `k` order-one B-splines telescope: their sum at `x` is
`[t 0 ≤ x] - [t k ≤ x]`. -/
theorem sum_range_bSpline_zero (t : ℕ → ℝ) (ht : Monotone t) (x : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, bSpline t 0 i x =
      (if t 0 ≤ x then (1 : ℝ) else 0) - if t k ≤ x then 1 else 0 := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, bSpline_zero]
      by_cases h₁ : t k ≤ x
      · by_cases h₂ : t (k + 1) ≤ x
        · simp only [h₁, h₂, true_and, not_lt.mpr h₂, ite_true, ite_false, add_zero]
        · simp only [h₁, h₂, true_and, lt_of_not_ge h₂, ite_true, ite_false, sub_zero]
          ring
      · have h₂ : ¬t (k + 1) ≤ x := fun h ↦ h₁ ((ht (Nat.le_succ k)).trans h)
        simp only [h₁, h₂, false_and, ite_false, add_zero]

/-- **Gap 11.3.** Curry--Schoenberg partition of unity: for `x ∈ [t m, t n)` the first `n`
B-splines of order `m + 1` (indices `0, …, n - 1`) sum to one. -/
theorem sum_bSpline_eq_one (t : ℕ → ℝ) (ht : Monotone t) {m n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t m) (t n)) :
    ∑ i ∈ Finset.range n, bSpline t m i x = 1 := by
  classical
  induction m with
  | zero =>
      simp only [sum_range_bSpline_zero t ht, hx.1, not_le.mpr hx.2, ite_true, ite_false,
        sub_zero]
  | succ m ih =>
      let F := fun i : ℕ ↦ (x - t i) / (t (i + m + 1) - t i) * bSpline t m i x
      let G := fun i : ℕ ↦ (t (i + m + 1) - x) / (t (i + m + 1) - t i) * bSpline t m i x
      have hFG (i : ℕ) : F i + G i = bSpline t m i x := by
        dsimp only [F, G]
        by_cases hi : x ∈ Ico (t i) (t (i + m + 1))
        · rw [← add_mul, ← add_div]
          have hnum : x - t i + (t (i + m + 1) - x) = t (i + m + 1) - t i := by ring
          rw [hnum, div_self (sub_ne_zero.mpr (hi.1.trans_lt hi.2).ne'), one_mul]
        · rw [bSpline_eq_zero_of_notMem t ht m i hi, mul_zero, mul_zero, add_zero]
      have hG0 : G 0 = 0 := by
        have hnot : x ∉ Ico (t 0) (t (0 + m + 1)) := by
          intro h
          exact (not_lt.mpr hx.1) (by simpa only [Nat.zero_add] using h.2)
        dsimp only [G]
        rw [bSpline_eq_zero_of_notMem t ht m 0 hnot, mul_zero]
      have hGn : G n = 0 := by
        dsimp only [G]
        rw [bSpline_eq_zero_of_notMem t ht m n (fun h ↦ (not_le.mpr hx.2) h.1), mul_zero]
      have hsum := (Finset.sum_range_succ' G n).symm.trans (Finset.sum_range_succ G n)
      rw [hG0, hGn, add_zero, add_zero] at hsum
      calc
        _ = ∑ i ∈ Finset.range n, (F i + G (i + 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i + 1 + m + 1 = i + m + 2 := by omega
          simp only [bSpline, F, G, hi]
        _ = ∑ i ∈ Finset.range n, (F i + G i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
        _ = ∑ i ∈ Finset.range n, bSpline t m i x := Finset.sum_congr rfl fun i _ ↦ hFG i
        _ = 1 := ih ⟨(ht (Nat.le_succ m)).trans hx.1, hx.2⟩

/-- **Gap 11.4.** Schoenberg--Whitney criterion for nonsingular spline collocation. If a
knot interval `[t i, t (i + m + 1))` is empty, both sides fail (a zero column, and a zero
diagonal entry). -/
theorem det_bSpline_collocation_ne_zero_iff {n : ℕ} (m : ℕ)
    (t : ℕ → ℝ) (ht : Monotone t) (x : Fin n → ℝ) (hx : StrictMono x) :
    (Matrix.of (fun i j : Fin n ↦ bSpline t m j.val (x i))).det ≠ 0 ↔
      ∀ i : Fin n, bSpline t m i.val (x i) ≠ 0 := by
  sorry

/-- A cubic spline is twice continuously differentiable and has cubic pieces on the mesh. -/
def IsCubicSpline {n : ℕ} (t : Fin (n + 1) → ℝ) (s : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 s ∧
    ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ x ∈ Icc (t i.castSucc) (t i.succ), s x = p.eval x

/-- The defining property of `IsCubicSpline`. -/
theorem isCubicSpline_iff {n : ℕ} (t : Fin (n + 1) → ℝ) (s : ℝ → ℝ) :
    IsCubicSpline t s ↔ ContDiff ℝ 2 s ∧ ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), s x = p.eval x :=
  Iff.rfl

/-- Where a twice continuously differentiable function agrees with a polynomial
on a nondegenerate closed interval, their second derivatives agree at the endpoints as well. -/
private theorem cubicPiece_iteratedDeriv_two_eq {a b : ℝ} (hab : a < b)
    {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s) (p : ℝ[X])
    (heq : EqOn s (fun x ↦ p.eval x) (Icc a b)) :
    EqOn (iteratedDeriv 2 s) (fun x ↦ p.derivative.derivative.eval x) (Icc a b) := by
  intro x hx
  have hdiff := uniqueDiffOn_Icc hab
  have he := iteratedDerivWithin_congr (n := 2) heq hx
  have hp : ContDiff ℝ 2 (fun y ↦ p.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 2
  rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hs.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv hdiff hp.contDiffAt hx] at he
  rw [he, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [funext (fun y ↦ p.deriv (x := y)), Polynomial.deriv]

/-- Twice integrating by parts on one cubic cell leaves its endpoint
contribution when the interpolation defect vanishes at both ends. -/
private theorem integral_cubicPiece_curvature_mul_defect {a b : ℝ} (hab : a < b)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : ContDiff ℝ 2 s) (p : ℝ[X])
    (hp : p.natDegree ≤ 3) (heq : EqOn s (fun x ↦ p.eval x) (Icc a b))
    (ha : s a = f a) (hb : s b = f b) :
    (∫ x in a..b, (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x) =
      (deriv f b - deriv s b) * iteratedDeriv 2 s b -
        (deriv f a - deriv s a) * iteratedDeriv 2 s a := by
  let q := p.derivative.derivative
  let c := q.derivative.coeff 0
  have hq : q.derivative.natDegree ≤ 0 :=
    (natDegree_derivative_le _).trans (by
      have h₀ := natDegree_derivative_le p
      have h₁ := natDegree_derivative_le p.derivative
      dsimp only [q]
      omega)
  have hc : q.derivative = C c := eq_C_of_natDegree_le_zero hq
  have hpiece (x : ℝ) (hx : x ∈ Icc a b) : iteratedDeriv 2 s x = q.eval x :=
    cubicPiece_iteratedDeriv_two_eq hab hs p heq hx
  have hq' (x : ℝ) : HasDerivAt (fun y ↦ q.eval y) c x := by
    simpa only [hc, eval_C] using q.hasDerivAt x
  have hf₀ := hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hs₀ := hs.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hf₁ : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hs₁ : Differentiable ℝ (deriv s) := by
    simpa only [iteratedDeriv_one] using hs.differentiable_iteratedDeriv 1 (by norm_num)
  have hg₁ (x : ℝ) : HasDerivAt (fun y ↦ f y - s y) (deriv f x - deriv s x) x :=
    (hf₀ x).hasDerivAt.sub (hs₀ x).hasDerivAt
  have hg₂ (x : ℝ) : HasDerivAt (fun y ↦ deriv f y - deriv s y)
      (iteratedDeriv 2 f x - iteratedDeriv 2 s x) x := by
    simpa only [Pi.sub_def, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
      (hf₁ x).hasDerivAt.sub (hs₁ x).hasDerivAt
  have hqc : Continuous (fun x ↦ q.eval x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hq' x).continuousAt
  have h₁ : IntervalIntegrable (fun x ↦ deriv f x - deriv s x) volume a b :=
    (hf₁.continuous.sub hs₁.continuous).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun x ↦ iteratedDeriv 2 f x - iteratedDeriv 2 s x) volume a b :=
    ((hf.continuous_iteratedDeriv 2 le_rfl).sub
      (hs.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable a b
  -- Apply Mathlib's integration-by-parts identity to the derivative defect.
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ ↦ hg₂ x) (fun x _ ↦ hq' x) h₂ (continuous_const.intervalIntegrable a b)
  have hzero : (∫ x in a..b, (deriv f x - deriv s x) * c) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg₁ x) h₁, ha, hb]
    simp only [sub_self, zero_mul]
  rw [intervalIntegral.integral_add (h₂.mul_continuousOn hqc.continuousOn)
    (h₁.mul_continuousOn continuous_const.continuousOn), hzero, add_zero] at hparts
  rw [← hpiece a (left_mem_Icc.mpr hab.le), ← hpiece b (right_mem_Icc.mpr hab.le)] at hparts
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans hparts
  rw [hpiece x (uIcc_of_le hab.le ▸ hx)]

/-- The curvature of a natural spline is orthogonal to the curvature of every
interpolation defect. -/
private theorem integral_cubicSpline_curvature_mul_defect_eq_zero {n : ℕ}
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : IsCubicSpline t s)
    (hvals : ∀ i, s (t i) = f (t i)) (ha : iteratedDeriv 2 s (t 0) = 0)
    (hb : iteratedDeriv 2 s (t (Fin.last n)) = 0) :
    (∫ x in t 0..t (Fin.last n),
      (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x) = 0 := by
  let A (i : ℕ) := t ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let G (x : ℝ) := (deriv f x - deriv s x) * iteratedDeriv 2 s x
  let F (x : ℝ) := (iteratedDeriv 2 f x - iteratedDeriv 2 s x) * iteratedDeriv 2 s x
  have hcont : Continuous F := ((hf.continuous_iteratedDeriv 2 le_rfl).sub
    (hs.1.continuous_iteratedDeriv 2 le_rfl)).mul (hs.1.continuous_iteratedDeriv 2 le_rfl)
  have hcell (i : ℕ) (hi : i < n) : (∫ x in A i..A (i + 1), F x) =
      G (A (i + 1)) - G (A i) := by
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨p, hp, he⟩ := hs.2 j
    have hcell := integral_cubicPiece_curvature_mul_defect (ht j.castSucc_lt_succ)
      hf hs.1 p hp he (hvals j.castSucc) (hvals j.succ)
    -- Both adjacent natural indices lie within the mesh index range.
    have hA : A i = t j.castSucc := by simp only [A, min_eq_left hi.le, j]; rfl
    have hA' : A (i + 1) = t j.succ := by
      simp only [A, min_eq_left (Nat.succ_le_of_lt hi), j]
      rfl
    simpa only [F, G, hA, hA'] using hcell
  have hA₀ : A 0 = t 0 := by simp only [A, zero_min]; rfl
  have hAₙ : A n = t (Fin.last n) := by simp only [A, min_self]; rfl
  calc
    _ = ∑ i ∈ Finset.range n, ∫ x in A i..A (i + 1), F x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦
        hcont.intervalIntegrable (A i) (A (i + 1))), hA₀, hAₙ]
    _ = G (A n) - G (A 0) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ hcell i (Finset.mem_range.mp hi)),
        Finset.sum_range_sub (fun i ↦ G (A i))]
    _ = 0 := by simp only [hA₀, hAₙ, G, ha, hb, mul_zero, sub_zero]

/-- **Gap 11.6.** The natural interpolating cubic spline minimizes `∫ (s'')²`.
The energy identity quantifies the difference from any `C²` interpolant `f`. -/
theorem cubicSpline_curvature_identity {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : IsCubicSpline t s) (hvals : ∀ i, s (t i) = f (t i))
    (ha : iteratedDeriv 2 s (t 0) = 0) (hb : iteratedDeriv 2 s (t (Fin.last n)) = 0) :
    let a := t 0
    let b := t (Fin.last n)
    (∫ x in a..b, (iteratedDeriv 2 f x - iteratedDeriv 2 s x) ^ 2) =
      (∫ x in a..b, iteratedDeriv 2 f x ^ 2) - (∫ x in a..b, iteratedDeriv 2 s x ^ 2) := by
  dsimp only
  let a := t 0
  let b := t (Fin.last n)
  let u := iteratedDeriv 2 f
  let v := iteratedDeriv 2 s
  have hu : Continuous u := hf.continuous_iteratedDeriv 2 le_rfl
  have hv : Continuous v := hs.1.continuous_iteratedDeriv 2 le_rfl
  have hzero : (∫ x in a..b, (u x - v x) * v x) = 0 :=
    integral_cubicSpline_curvature_mul_defect_eq_zero t ht hf hs hvals ha hb
  have he (x : ℝ) : (u x - v x) ^ 2 =
      (u x ^ 2 - v x ^ 2) - 2 * ((u x - v x) * v x) := by ring
  -- Expand the square and use the curvature orthogonality.
  change (∫ x in a..b, (u x - v x) ^ 2) = _
  simp_rw [he]
  have hu₂ : Continuous (fun x ↦ u x ^ 2) := by fun_prop
  have hv₂ : Continuous (fun x ↦ v x ^ 2) := by fun_prop
  have hA : IntervalIntegrable (fun x ↦ u x ^ 2 - v x ^ 2) volume a b :=
    (hu₂.sub hv₂).intervalIntegrable a b
  have hB : IntervalIntegrable (fun x ↦ 2 * ((u x - v x) * v x)) volume a b :=
    ((hu.sub hv).mul hv).intervalIntegrable a b |>.const_mul 2
  rw [intervalIntegral.integral_sub hA hB,
    intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero,
    intervalIntegral.integral_sub (hu₂.intervalIntegrable a b)
      (hv₂.intervalIntegrable a b)]

/-- **Gap 11.7.** For complete cubic spline interpolation on at least two nodes the orders
for the function, first and second derivative are respectively four, three and two. With a
single node the end conditions fix only `s (t 0)` and `s' (t 0)`, and the bound fails. -/
theorem completeSpline_derivative_error_le {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {f s : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hs : IsCubicSpline t s)
    (hvals : ∀ i, s (t i) = f (t i))
    (ha : deriv s (t 0) = deriv f (t 0)) (hb : deriv s (t (Fin.last n)) = deriv f (t (Fin.last n)))
    (hn : 0 < n) {h M : ℝ} (hmesh : ∀ i : Fin n, t i.succ - t i.castSucc ≤ h)
    (hM : ∀ x ∈ Icc (t 0) (t (Fin.last n)), |iteratedDeriv 4 f x| ≤ M)
    (k : Fin 3) {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last n))) :
    |iteratedDeriv k.val f x - iteratedDeriv k.val s x| ≤ 2 * M * h ^ (4 - k.val) := by
  sorry

/-- A finite list of distinct vectors admits a direction along which their inner
products are distinct, by the finite union theorem for proper subspaces. -/
theorem exists_injective_inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (x : Fin n → E) (hx : Function.Injective x) :
    ∃ v : E, Function.Injective (fun i ↦ inner ℝ (x i) v) := by
  classical
  let H (ij : Fin n × Fin n) := (innerSL ℝ (x ij.1 - x ij.2)).ker
  let S := (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 ≠ ij.2).image H
  have hS : ⊤ ∉ S := by
    intro h
    obtain ⟨⟨i, j⟩, hij, htop⟩ := Finset.mem_image.mp h
    have hd : x i - x j ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hij).2)
    have hm : x i - x j ∈ H (i, j) := by rw [htop]; exact Submodule.mem_top
    have hz : inner ℝ (x i - x j) (x i - x j) = 0 := LinearMap.mem_ker.mp hm
    exact hd (inner_self_eq_zero.mp hz)
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem hS)
  refine ⟨v, fun i j hij ↦ ?_⟩
  by_contra h
  apply hv
  refine Set.mem_iUnion₂.mpr ⟨H (i, j),
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, ?_⟩
  apply LinearMap.mem_ker.mpr
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left, sub_eq_zero]
    using hij

/-- A step small enough to stay in the open ball and to avoid wrapping the scalar
Fourier phases. -/
private theorem exists_fourier_sample_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin n → ℝ) (v w : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), (∀ i, |δ * t i| < Real.pi) ∧
      ∀ k : Fin n, w + ((k.val : ℝ) * δ) • v ∈ Metric.ball w ε := by
  classical
  let M := ∑ i, |t i|
  let δ := min (ε / (((n : ℝ) + 1) * (‖v‖ + 1))) (Real.pi / (M + 1))
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos Real.pi_pos (by positivity))
  have harg (i : Fin n) : |δ * t i| < Real.pi := by
    have hi : |t i| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i)
    have hp : 0 < M + 1 := by positivity
    rw [abs_mul, abs_of_pos hδ]
    calc
      δ * |t i| ≤ (Real.pi / (M + 1)) * M :=
        mul_le_mul (min_le_right _ _) hi (abs_nonneg _) (by positivity)
      _ < Real.pi := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
        linarith only [Real.pi_pos]
  have hsample (k : Fin n) : w + ((k.val : ℝ) * δ) • v ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hk : (k.val : ℝ) < (n : ℝ) + 1 :=
      (Nat.cast_lt.mpr k.isLt).trans (lt_add_one _)
    have hprod : (k.val : ℝ) * ‖v‖ < ((n : ℝ) + 1) * (‖v‖ + 1) :=
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg v)).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity))
    calc
      _ = δ * ((k.val : ℝ) * ‖v‖) := by ring
      _ < δ * (((n : ℝ) + 1) * (‖v‖ + 1)) :=
        mul_lt_mul_of_pos_left hprod hδ
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  exact ⟨δ, hδ, harg, hsample⟩

/-- A finite exponential sum with distinct vector frequencies cannot vanish on an open set
unless all of its coefficients vanish. A short line segment with separated scalar frequencies
gives a nonsingular Vandermonde system. -/
theorem eq_zero_of_fourier_sum_eqOn_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E} (hx : Function.Injective x)
    {c : Fin n → ℂ} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ w ∈ U, ∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ)) = 0) :
    c = 0 := by
  classical
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨v, hv⟩ := exists_injective_inner_right x hx
  let t (i : Fin n) := inner ℝ (x i) v
  obtain ⟨δ, hδ, harg, hsample⟩ := exists_fourier_sample_step t v w hε
  let z (i : Fin n) : ℂ := Complex.exp (-Complex.I * (δ * t i : ℝ))
  have hz : Function.Injective z := by
    intro i j hij
    have him (l : Fin n) : (-Complex.I * (δ * t l : ℝ)).im = -(δ * t l) := by
      simp [Complex.mul_im]
    have hmem (l : Fin n) : (-Complex.I * (δ * t l : ℝ)).im ∈ Ico (-Real.pi) Real.pi := by
      rw [him]
      have ha := abs_lt.mp (harg l)
      exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
    have he := congrArg Complex.im (exp_injOn_im_mem_Ico (hmem i) (hmem j) hij)
    rw [him, him, neg_inj] at he
    exact hv (mul_left_cancel₀ hδ.ne' he)
  let b (i : Fin n) := c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  let A := (Matrix.vandermonde z)ᵀ
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hb : A *ᵥ b = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) (h _ (hball (hsample k)))
    simp only [A, Matrix.transpose_apply, Matrix.vandermonde_apply, b, z, t, ← Complex.exp_nat_mul,
      mul_comm _ (c i * _), mul_assoc, ← Complex.exp_add, inner_add_right, real_inner_smul_right]
    congr 2
    push_cast
    ring
  have hb0 := Matrix.mulVec_injective_of_det_ne_zero hA
    (hb.trans (Matrix.mulVec_zero A).symm)
  funext i
  exact (mul_eq_zero.mp (congrFun hb0 i)).resolve_right (Complex.exp_ne_zero _)

/-- A real Fourier phase has unit modulus. -/
private theorem norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero]

/-- The norm squared of a finite Fourier sum integrates to the real part of its Gram form. -/
private theorem integral_norm_sq_fourier_sum_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (μ : Measure E) [IsFiniteMeasure μ] (x : Fin n → E) (c : Fin n → ℂ) :
    (∫ w, ‖∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))‖ ^ 2 ∂μ) =
      (∑ i, ∑ j, c i * star (c j) *
        ∫ w, Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ)) ∂μ).re := by
  let a (i : Fin n) (w : E) := c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  let d (i j : Fin n) (w : E) := c i * star (c j) *
    Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ))
  have hterm (i j : Fin n) (w : E) : a i w * star (a j w) = d i j w := by
    simp only [a, d, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, neg_neg, inner_sub_left, Complex.ofReal_sub]
    calc
      _ = c i * starRingEnd ℂ (c j) * (Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ)) *
          Complex.exp (Complex.I * (inner ℝ (x j) w : ℂ))) := by ac_rfl
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        ring_nf
  have hint (i j : Fin n) : Integrable (d i j) μ := by
    have hcont : Continuous (d i j) := by dsimp only [d]; fun_prop
    apply Integrable.mono' (integrable_const (‖c i * star (c j)‖)) hcont.aestronglyMeasurable
    exact ae_of_all _ fun w ↦ by
      simp only [d, norm_mul (c i * star (c j)), norm_exp_neg_I_mul_ofReal, mul_one, le_rfl]
  have hintegral : (∫ w, ∑ i, ∑ j, d i j w ∂μ) = ∑ i, ∑ j, ∫ w, d i j w ∂μ := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  have hpoint (w : E) : (∑ i, ∑ j, d i j w) = (‖∑ i, a i w‖ ^ 2 : ℝ) := by
    simp_rw [← hterm, ← Finset.mul_sum, ← star_sum, ← Finset.sum_mul, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  have hI : (∫ w, (‖∑ i, a i w‖ ^ 2 : ℝ) ∂μ) =
      (∑ i, ∑ j, c i * star (c j) *
        ∫ w, Complex.exp (-Complex.I * (inner ℝ (x i - x j) w : ℂ)) ∂μ).re := by
    have he : (∫ w, ((‖∑ i, a i w‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        Complex.ofReal (∫ w, ‖∑ i, a i w‖ ^ 2 ∂μ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun w ↦ ‖∑ i, a i w‖ ^ 2)
    rw [← Complex.ofReal_re (∫ w, (‖∑ i, a i w‖ ^ 2 : ℝ) ∂μ), ← he]
    simp only [← hpoint, hintegral, d, integral_const_mul]
  exact hI

/-- **Gap 11.9.** An open subset of the support of the spectral measure forces strict
positivity of finite Fourier Gram forms. -/
theorem fourier_gram_pos_of_spectral_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ μ.support)
    (x : Fin n → E) (hx : Function.Injective x)
    (c : Fin n → ℂ) (hc : c ≠ 0) :
    let Φ := fun z : E ↦
      ∫ w, Complex.exp (-Complex.I * (inner ℝ z w : ℂ)) ∂μ
    0 < (∑ i, ∑ j, c i * star (c j) * Φ (x i - x j)).re := by
  intro Φ
  rw [← integral_norm_sq_fourier_sum_eq μ x c]
  obtain ⟨U, hU, hUne, hUs⟩ := hμ
  let g (w : E) := ∑ i, c i * Complex.exp (-Complex.I * (inner ℝ (x i) w : ℂ))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hb (w : E) : ‖g w‖ ≤ ∑ i, ‖c i‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one, le_rfl]
  have hI : Integrable (fun w ↦ ‖g w‖ ^ 2) μ := by
    apply Integrable.mono' (integrable_const ((∑ i, ‖c i‖) ^ 2))
      ((hg.norm.pow 2).aestronglyMeasurable)
    exact ae_of_all _ fun w ↦ by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using
        pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
  have hnn : 0 ≤ fun w ↦ ‖g w‖ ^ 2 := fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hnn) fun he ↦ hc ?_
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hI).mp he.symm
  have hG : {w | g w = 0} ∈ ae μ :=
    hzero.mono fun w hw ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
  have hsupport := Measure.support_subset_of_isClosed
    (isClosed_eq hg continuous_const) hG
  exact eq_zero_of_fourier_sum_eqOn_open hx hU hUne fun w hw ↦ hsupport (hUs hw)

/-- Integration of a compactly supported radial profile, with support bounded by one. -/
def radialIntegral (p : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioc r 1, t * p t

/-- The defining formula of `radialIntegral`. -/
theorem radialIntegral_apply (p : ℝ → ℝ) (r : ℝ) :
    radialIntegral p r = ∫ t in Ioc r 1, t * p t := by
  rfl

/-- **Gap 11.10.** Wendland's compactly supported radial profiles are strictly
positive definite in the specified Euclidean dimension (at `d = 0` only `n ≤ 1` points are
distinct and `p 0 > 0`). -/
theorem wendland_gram_pos {d n : ℕ} (k : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x)
    (c : Fin n → ℝ) (hc : c ≠ 0) :
    let p := radialIntegral^[k] (fun t : ℝ ↦ (max (1 - t) 0) ^ (d / 2 + k + 1))
    0 < ∑ i, ∑ j, c i * c j * p ‖x i - x j‖ := by
  sorry

/-- Conditional positive semidefiniteness for radial kernels on Euclidean space. -/
def ConditionallyPosSemidefRadial (m d : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ), Function.Injective x →
    (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree < m →
      (∑ i, c i * MvPolynomial.eval (x i).ofLp P) = 0) →
    0 ≤ ∑ i, ∑ j, c i * c j * p (‖x i - x j‖ ^ 2)

/-- The defining property of `ConditionallyPosSemidefRadial`. -/
theorem conditionallyPosSemidefRadial_iff (m d : ℕ) (p : ℝ → ℝ) :
    ConditionallyPosSemidefRadial m d p ↔
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ), Function.Injective x →
        (∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree < m →
          (∑ i, c i * MvPolynomial.eval (x i).ofLp P) = 0) →
        0 ≤ ∑ i, ∑ j, c i * c j * p (‖x i - x j‖ ^ 2) :=
  Iff.rfl

/-- **Gap 11.11.** Micchelli's criterion relates dimension-independent conditional
positive semidefiniteness to the alternating derivative signs. -/
theorem conditionallyPosSemidefRadial_iff_derivative_nonneg (p : ℝ → ℝ) (m : ℕ)
    (hc : ContinuousOn p (Ici 0)) (hs : ContDiffOn ℝ ∞ p (Ioi 0)) :
    (∀ d, ConditionallyPosSemidefRadial m d p) ↔
      ∀ j : ℕ, ∀ r > (0 : ℝ), 0 ≤ (-1 : ℝ) ^ (m + j) * iteratedDeriv (m + j) p r := by
  sorry

/-- **Gap 11.13.** The power function is the length of the residual feature vector.
This residual controls the pointwise error of orthogonal kernel interpolation. -/
theorem abs_kernelInterpolation_error_le {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (feature : X → H) {ι : Type*} (sites : ι → X) (u : H) (x : X) :
    let V := Submodule.span ℝ (range (feature ∘ sites))
    let P := V.topologicalClosure.starProjection
    |inner ℝ u (feature x) - inner ℝ (P u) (feature x)| ≤ ‖feature x - P (feature x)‖ * ‖u‖ := by
  dsimp only
  rw [Submodule.inner_starProjection_left_eq_right, ← inner_sub_right]
  exact (abs_real_inner_le_norm u _).trans_eq (mul_comm _ _)

end NASC

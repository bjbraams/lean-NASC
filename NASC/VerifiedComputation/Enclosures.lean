/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import NASC.VerifiedComputation.IntervalArithmetic
public import NASC.IterativeMethods
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import NASC.Support.Analysis
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.MeasureTheory.Integral.DominatedConvergence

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

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Interval NNReal

/-- A secant slope between two points in an interval belongs to any interval enclosing
all derivatives. For a repeated point one may take any member of the derivative interval. -/
theorem exists_intervalSlope {f : ℝ → ℝ} (X D : NonemptyInterval ℝ)
    (hderiv : ∀ x ∈ X, ∃ d ∈ D, HasDerivWithinAt f d (X : Set ℝ) x)
    {a b : ℝ} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ d ∈ D, f b - f a = d * (b - a) := by
  have hf : ContinuousOn f (X : Set ℝ) := continuousOn_of_forall_hasDerivWithinAt hderiv
  have ho {u v : ℝ} (hu : u ∈ X) (hv : v ∈ X) (huv : u < v) :
      ∃ d ∈ D, f v - f u = d * (v - u) := by
    have hs : Icc u v ⊆ (X : Set ℝ) := Icc_subset_Icc hu.1 hv.2
    have hd {x : ℝ} (hx : x ∈ Ioo u v) :
        ∃ d ∈ D, HasDerivAt f d x := by
      obtain ⟨d, hdD, hd⟩ := hderiv x (hs (Ioo_subset_Icc_self hx))
      exact ⟨d, hdD, hd.hasDerivAt <|
        Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs⟩
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f huv (hf.mono hs)
      (fun x hx ↦ (hd hx).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨d, hdD, hd⟩ := hd hx
    rw [hd.deriv] at he
    exact ⟨d, hdD, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he).symm⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ho ha hb hlt
  · exact ⟨D.fst, ⟨le_rfl, D.fst_le_snd⟩, by simp⟩
  · obtain ⟨d, hd, he⟩ := ho hb ha hgt
    exact ⟨d, hd, by linarith only [he]⟩

/-- A real interval that does not contain zero lies on one side of it. -/
theorem forall_pos_or_forall_neg_of_zero_notMem {D : NonemptyInterval ℝ} (hD : 0 ∉ D) :
    (∀ d ∈ D, 0 < d) ∨ (∀ d ∈ D, d < 0) := by
  by_cases h : D.snd < 0
  · exact Or.inr fun d hd ↦ hd.2.trans_lt h
  · have hp : 0 < D.fst := lt_of_not_ge fun he ↦ hD ⟨he, le_of_not_gt h⟩
    exact Or.inl fun d hd ↦ hp.trans_le hd.1

/-- A function whose derivatives on an interval lie in an interval avoiding zero is injective
there. -/
theorem injOn_of_forall_hasDerivWithinAt {f : ℝ → ℝ} (X D : NonemptyInterval ℝ) (hD : 0 ∉ D)
    (hderiv : ∀ x ∈ X, ∃ d ∈ D, HasDerivWithinAt f d (X : Set ℝ) x) :
    InjOn f (X : Set ℝ) := by
  intro a ha b hb hab
  obtain ⟨d, hd, hs⟩ := exists_intervalSlope X D hderiv ha hb
  have he : d * (b - a) = 0 := by rw [← hs, hab, sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left fun h ↦ hD (h ▸ hd))).symm

/-- **Gap 7.8.** The interval Newton image encloses all zeros, and inclusion of that
image in the input interval certifies a unique zero. -/
theorem zeros_subset_intervalNewton_and_existsUnique {f : ℝ → ℝ} (X D : NonemptyInterval ℝ)
    {x₀ : ℝ} (hx : x₀ ∈ X) (hD : 0 ∉ D)
    (hderiv : ∀ x ∈ X, ∃ d ∈ D, HasDerivWithinAt f d (X : Set ℝ) x) :
    let N := (fun d ↦ x₀ - f x₀ / d) '' (D : Set ℝ)
    {x ∈ (X : Set ℝ) | f x = 0} ⊆ N ∧
      (N ⊆ (X : Set ℝ) → ∃! x, x ∈ X ∧ f x = 0) := by
  have hd0 {d : ℝ} (hd : d ∈ D) : d ≠ 0 := fun he ↦ hD (he ▸ hd)
  have hf : ContinuousOn f (X : Set ℝ) := continuousOn_of_forall_hasDerivWithinAt hderiv
  have hsl {a b : ℝ} (ha : a ∈ X) (hb : b ∈ X) := exists_intervalSlope X D hderiv ha hb
  refine ⟨?_, fun hN ↦ ?_⟩
  · rintro y ⟨hy, hry⟩
    obtain ⟨d, hd, hs⟩ := hsl hx hy
    refine ⟨d, hd, ?_⟩
    have he : f x₀ / d * d = f x₀ := div_mul_cancel₀ _ (hd0 hd)
    have hmul : d * (x₀ - f x₀ / d - y) = 0 := by linarith only [hs, hry, he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hd0 hd))
  have hsignAt {y : ℝ} (hy : y ∈ X) :
      ∃ d ∈ D, x₀ - f x₀ / d ∈ X ∧ f y = d * (y - (x₀ - f x₀ / d)) := by
    obtain ⟨d, hd, hs⟩ := hsl hx hy
    refine ⟨d, hd, hN ⟨d, hd, rfl⟩, ?_⟩
    linarith only [hs, div_mul_cancel₀ (f x₀) (hd0 hd)]
  obtain ⟨dl, hdl, hl, hl'⟩ := hsignAt ⟨le_rfl, X.fst_le_snd⟩
  obtain ⟨dr, hdr, hr, hr'⟩ := hsignAt ⟨X.fst_le_snd, le_rfl⟩
  have hz : (0 : ℝ) ∈ f '' (X : Set ℝ) := by
    rcases forall_pos_or_forall_neg_of_zero_notMem hD with hpos | hneg
    · apply intermediate_value_Icc X.fst_le_snd hf
      exact ⟨by rw [hl']; exact mul_nonpos_of_nonneg_of_nonpos (hpos _ hdl).le
                 (sub_nonpos.mpr hl.1),
        by rw [hr']; exact mul_nonneg (hpos _ hdr).le (sub_nonneg.mpr hr.2)⟩
    · apply intermediate_value_Icc' X.fst_le_snd hf
      exact ⟨by rw [hr']; exact mul_nonpos_of_nonpos_of_nonneg (hneg _ hdr).le
                 (sub_nonneg.mpr hr.2),
        by rw [hl']; exact mul_nonneg_of_nonpos_of_nonpos (hneg _ hdl).le
                 (sub_nonpos.mpr hl.1)⟩
  obtain ⟨z, hzX, hzf⟩ := hz
  exact ⟨z, ⟨hzX, hzf⟩, fun y hy ↦
    injOn_of_forall_hasDerivWithinAt X D hD hderiv hy.1 hzX (hy.2.trans hzf.symm)⟩

/-- The matrix of the derivative averaged along the segment from `x` to `y`. -/
def averagedJacobian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x y : ι → ℝ) : Matrix κ ι ℝ :=
  ((∫ t in (0 : ℝ)..1, fderiv ℝ f (AffineMap.lineMap x y t)) :
    (ι → ℝ) →L[ℝ] (κ → ℝ)).toLinearMap.toMatrix'

/-- The averaged Jacobian is the coordinate matrix of the integrated derivative. -/
theorem averagedJacobian_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x y : ι → ℝ) :
    averagedJacobian f x y =
      ((∫ t in (0 : ℝ)..1, fderiv ℝ f (AffineMap.lineMap x y t)) :
        (ι → ℝ) →L[ℝ] (κ → ℝ)).toLinearMap.toMatrix' := by
  unfold averagedJacobian
  rfl

/-- Multiplication by the averaged Jacobian integrates the derivative applied to a fixed vector. -/
theorem averagedJacobian_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x y v : ι → ℝ)
    (hint : IntervalIntegrable (fun t ↦ fderiv ℝ f (AffineMap.lineMap x y t)) volume 0 1) :
    averagedJacobian f x y *ᵥ v = ∫ t in (0 : ℝ)..1, fderiv ℝ f (AffineMap.lineMap x y t) v := by
  rw [averagedJacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact ContinuousLinearMap.intervalIntegral_apply hint v

/-- The averaged Jacobian varies continuously in the second endpoint on a convex set
where the derivative is continuous. -/
theorem continuousOn_averagedJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {s : Set (ι → ℝ)} (hs : Convex ℝ s)
    (hf : ContinuousOn (fderiv ℝ f) s) {x : ι → ℝ} (hx : x ∈ s) :
    ContinuousOn (averagedJacobian f x) s := by
  have hline : Continuous (fun z : (ι → ℝ) × ℝ ↦ AffineMap.lineMap x z.1 z.2) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hmaps : MapsTo (fun z : (ι → ℝ) × ℝ ↦ AffineMap.lineMap x z.1 z.2)
      (s ×ˢ uIcc (0 : ℝ) 1) s :=
    fun z hz ↦ hs.lineMap_mem hx hz.1 (by simpa only [uIcc_of_le zero_le_one] using hz.2)
  -- Use continuity of parameter-dependent interval integrals on the product.
  have hcont : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ f (AffineMap.lineMap x y t)) s :=
    TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
      (hf.comp hline.continuousOn hmaps)
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  let a : ι → ℝ := Pi.single j 1
  have hc := (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) a).continuous
  have hrestrict := continuousOn_iff_continuous_domRestrict.mp hcont
  simpa only [Function.comp_def, Set.domRestrict, averagedJacobian, a, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply] using hc.comp hrestrict

/-- An interval enclosure of the derivative matrices also encloses every segment-average
Jacobian. The average gives the exact difference of the endpoint values. -/
theorem averagedJacobian_mem_and_mulVec_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {f : (ι → ℝ) → (κ → ℝ)} {s : Set (ι → ℝ)} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (J : κ → ι → NonemptyInterval ℝ)
    (hJ : ∀ x ∈ s, ∃ A ∈ intervalMatrix J, ∀ v, fderiv ℝ f x v = A *ᵥ v)
    {x y : ι → ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    averagedJacobian f x y ∈ intervalMatrix J ∧
      averagedJacobian f x y *ᵥ (y - x) = f y - f x := by
  let L : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap x y
  let D (t : ℝ) := fderiv ℝ f (L t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ s := hs.lineMap_mem hx hy ht
  have hf' : ContinuousOn (fderiv ℝ f) s :=
    fun z hz ↦ ((hf z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hc : ContinuousOn D (Icc 0 1) :=
    hf'.comp (AffineMap.lineMap_continuous (p := x) (q := y)).continuousOn hmem
  have hint : IntervalIntegrable D volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  constructor
  · refine mem_intervalMatrix.mpr fun i j ↦ ?_
    let a : ι → ℝ := Pi.single j 1
    let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i
    have hc' : ContinuousOn (fun t ↦ D t a) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ (κ → ℝ) a).continuous.comp_continuousOn hc
    have hi : IntervalIntegrable (fun t ↦ D t a i) volume 0 1 :=
      ((continuous_apply i).comp_continuousOn hc').intervalIntegrable_of_Icc zero_le_one
    have hcoeff (t : ℝ) (ht : t ∈ Icc 0 1) : D t a i ∈ J i j := by
      obtain ⟨A, hA, hEq⟩ := hJ (L t) (hmem t ht)
      have hentry : D t a i = A i j := by
        change fderiv ℝ f (L t) a i = A i j
        rw [hEq]
        simp [a, Matrix.mulVec_single]
      rw [hentry]
      exact mem_intervalMatrix.mp hA i j
    have hav : averagedJacobian f x y i j = ∫ t in (0 : ℝ)..1, D t a i := by
      rw [averagedJacobian, LinearMap.toMatrix'_apply]
      dsimp only [ContinuousLinearMap.coe_coe]
      rw [ContinuousLinearMap.intervalIntegral_apply hint]
      exact (E.intervalIntegral_comp_comm (hc'.intervalIntegrable_of_Icc zero_le_one)).symm
    rw [hav]
    have h₁ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
      (fun t ht ↦ (hcoeff t ht).1)
    have h₂ := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
      (fun t ht ↦ (hcoeff t ht).2)
    exact ⟨by simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h₁,
      by simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h₂⟩
  · rw [averagedJacobian_mulVec f x y (y - x) hint]
    have hd (t : ℝ) (ht : t ∈ uIcc 0 1) :
        HasDerivAt (f ∘ L) (D t (y - x)) t :=
      (hf (L t) (hmem t (by simpa only [uIcc_of_le zero_le_one] using ht))).differentiableAt
        one_ne_zero |>.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have hcont := (ContinuousLinearMap.apply ℝ (κ → ℝ) (y - x)).continuous.comp_continuousOn hc
    have hi := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    simpa only [D, L, Function.comp_apply, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

/-- **Gap 7.7.** The excess width of the mean-value enclosure is quadratic
when each derivative interval has width linear in the box diameter. The function is `C¹`
near the box. -/
theorem meanValueEnclosure_excessWidth_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (X D : ι → NonemptyInterval ℝ)
    (hf : ∀ x ∈ intervalBox X, ContDiffAt ℝ 1 f x) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ intervalBox X, ∀ i, fderiv ℝ f x (Pi.single i 1) ∈ D i)
    (hwidth : ∀ i, (D i).snd - (D i).fst ≤ L * ‖fun j ↦ (X j).snd - (X j).fst‖) :
    let m := fun i ↦ ((X i).fst + (X i).snd) / 2
    let F := {y : ℝ | ∃ (a x : ι → ℝ), (∀ i, a i ∈ D i) ∧ x ∈ intervalBox X ∧
      y = f m + ∑ i, a i * (x i - m i)}
    let R := f '' intervalBox X
    R ⊆ F ∧
      (sSup F - sInf F) - (sSup R - sInf R) ≤
        2 * Fintype.card ι * L * ‖fun i ↦ (X i).snd - (X i).fst‖ ^ 2 := by
  dsimp only
  let m (i : ι) := ((X i).fst + (X i).snd) / 2
  let F := {y : ℝ | ∃ (a x : ι → ℝ), (∀ i, a i ∈ D i) ∧ x ∈ intervalBox X ∧
    y = f m + ∑ i, a i * (x i - m i)}
  let S := f '' intervalBox X
  let w := ‖fun i ↦ (X i).snd - (X i).fst‖
  let ε := (Fintype.card ι : ℝ) * L * w ^ 2
  change S ⊆ F ∧ (sSup F - sInf F) - (sSup S - sInf S) ≤
    2 * (Fintype.card ι : ℝ) * L * w ^ 2
  rw [show 2 * (Fintype.card ι : ℝ) * L * w ^ 2 = 2 * ε by dsimp only [ε]; ring]
  have hm : m ∈ intervalBox X := mem_intervalBox.mpr fun i ↦ by
    have hi := (X i).fst_le_snd
    exact ⟨by dsimp only [m]; linarith only [hi], by dsimp only [m]; linarith only [hi]⟩
  let g (x : ι → ℝ) (_ : Unit) := f x
  have hg (x : ι → ℝ) (hx : x ∈ intervalBox X) : ContDiffAt ℝ 1 g x :=
    contDiffAt_pi.mpr fun _ ↦ hf x hx
  have hJ (x : ι → ℝ) (hx : x ∈ intervalBox X) :
      ∃ A ∈ intervalMatrix (fun (_ : Unit) ↦ D), ∀ v, fderiv ℝ g x v = A *ᵥ v := by
    let a (i : ι) : ι → ℝ := Pi.single i 1
    let A : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ fderiv ℝ f x (a i)
    refine ⟨A, mem_intervalMatrix.mpr (fun _ i ↦ hD x hx i), fun v ↦ ?_⟩
    have hv : (∑ i, v i • a i) = v := by
      simpa only [a, ← Pi.single_smul', smul_eq_mul, mul_one] using
        (Finset.univ_sum_single v : ∑ i, Pi.single i (v i) = v)
    funext u
    have hd := fderiv_pi (φ := fun _ : Unit ↦ f)
      (fun _ ↦ (hf x hx).differentiableAt one_ne_zero)
    change (fderiv ℝ (fun x (_ : Unit) ↦ f x) x) v u = _
    rw [hd, ContinuousLinearMap.pi_apply]
    calc
      fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (a i) := by
        conv_lhs => rw [← hv]
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = (A *ᵥ v) u := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, mul_comm]
  have hsec (x : ι → ℝ) (hx : x ∈ intervalBox X) :
      ∃ a : ι → ℝ, (∀ i, a i ∈ D i) ∧ f x = f m + ∑ i, a i * (x i - m i) := by
    obtain ⟨hA, hEq⟩ := averagedJacobian_mem_and_mulVec_sub
      (convex_intervalBox X) hg (fun (_ : Unit) ↦ D) hJ hm hx
    let A := averagedJacobian g m x
    refine ⟨A (), mem_intervalMatrix.mp hA (), ?_⟩
    have he : (∑ i, A () i * (x i - m i)) = f x - f m := congrFun hEq ()
    linarith only [he]
  have hSF : S ⊆ F := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, he⟩ := hsec x hx
    exact ⟨a, x, ha, hx, he⟩
  refine ⟨hSF, ?_⟩
  have hdist {I : NonemptyInterval ℝ} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      |x - y| ≤ I.snd - I.fst := by
    rw [abs_le]
    constructor
    · linarith only [hx.1, hy.2]
    · linarith only [hx.2, hy.1]
  have hnear (y : ℝ) (hy : y ∈ F) : ∃ z ∈ S, dist y z ≤ ε := by
    obtain ⟨a, x, ha, hx, rfl⟩ := hy
    obtain ⟨b, hb, he⟩ := hsec x hx
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    have hdiff : dist (f m + ∑ i, a i * (x i - m i)) (f x) =
        |∑ i, (a i - b i) * (x i - m i)| := by
      rw [Real.dist_eq, he, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [sub_mul]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      ∑ i, |(a i - b i) * (x i - m i)| ≤ ∑ _i : ι, (L * w) * w := by
        apply Finset.sum_le_sum
        intro i _
        have h₁ : |a i - b i| ≤ L * w := (hdist (ha i) (hb i)).trans (hwidth i)
        have h₂ : |x i - m i| ≤ w := by
          refine (hdist (mem_intervalBox.mp hx i) (mem_intervalBox.mp hm i)).trans ?_
          exact (le_abs_self _).trans (norm_le_pi_norm (fun j ↦ (X j).snd - (X j).fst) i)
        rw [abs_mul]
        exact mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; dsimp only [ε]; ring
  have hbS : Bornology.IsBounded S := ((isCompact_intervalBox X).image_of_continuousOn
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)).isBounded
  have hdiam {y z : ℝ} (hy : y ∈ F) (hz : z ∈ F) :
      dist y z ≤ Metric.diam S + 2 * ε := by
    obtain ⟨a, ha, hd₁⟩ := hnear y hy
    obtain ⟨b, hb, hd₂⟩ := hnear z hz
    have hab := Metric.dist_le_diam_of_mem hbS ha hb
    have htri := dist_triangle4 y a b z
    rw [dist_comm b z] at htri
    linarith only [hd₁, hd₂, hab, htri]
  have hmS : f m ∈ S := ⟨m, hm, rfl⟩
  have hbF : Bornology.IsBounded F := Metric.isBounded_closedBall.subset
    (fun y hy ↦ Metric.mem_closedBall.mpr (hdiam hy (hSF hmS)))
  rw [← Real.diam_eq hbF, ← Real.diam_eq hbS]
  apply sub_le_iff_le_add'.mpr
  exact Metric.diam_le_of_forall_dist_le_of_nonempty ⟨f m, hSF hmS⟩ fun y hy z hz ↦ hdiam hy hz

/-- **Gap 7.9.** The interval Newton operator in finite dimensions gives a unique
root when the image is contained in the initial box. The map is `C¹` near the box. -/
theorem zeros_subset_intervalNewtonBox_and_existsUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (X : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ)
    {x₀ : ι → ℝ} (hx : x₀ ∈ intervalBox X) (hf : ∀ x ∈ intervalBox X, ContDiffAt ℝ 1 f x)
    (hJ : ∀ x ∈ intervalBox X, ∃ A ∈ intervalMatrix J,
      ∀ v, fderiv ℝ f x v = A *ᵥ v)
    (hnon : ∀ A ∈ intervalMatrix J, A.det ≠ 0) :
    let N := (fun A : Matrix ι ι ℝ ↦ x₀ - A⁻¹ *ᵥ f x₀) '' intervalMatrix J
    {x ∈ intervalBox X | f x = 0} ⊆ N ∧
      (N ⊆ intervalBox X → ∃! x, x ∈ intervalBox X ∧ f x = 0) := by
  have hav {x y : ι → ℝ} (hx : x ∈ intervalBox X) (hy : y ∈ intervalBox X) :=
    averagedJacobian_mem_and_mulVec_sub (convex_intervalBox X) hf J hJ hx hy
  have hinv {A : Matrix ι ι ℝ} (hA : A ∈ intervalMatrix J) (v : ι → ℝ) :
      A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hnon _ hA)),
      Matrix.one_mulVec]
  have hinj : InjOn f (intervalBox X) := by
    intro x hx y hy he
    obtain ⟨hA, hh⟩ := hav hx hy
    have hh' := congrArg (fun v ↦ (averagedJacobian f x y)⁻¹ *ᵥ v) hh
    rw [hinv hA, he, sub_self, Matrix.mulVec_zero] at hh'
    exact (sub_eq_zero.mp hh').symm
  refine ⟨?_, fun hN ↦ ?_⟩
  · rintro y ⟨hy, hfy⟩
    obtain ⟨hA, he⟩ := hav hx hy
    refine ⟨averagedJacobian f x₀ y, hA, ?_⟩
    have he' := congrArg (fun v ↦ (averagedJacobian f x₀ y)⁻¹ *ᵥ v) he
    rw [hinv hA, hfy, zero_sub, Matrix.mulVec_neg] at he'
    change x₀ - (averagedJacobian f x₀ y)⁻¹ *ᵥ f x₀ = y
    calc
      _ = x₀ + (y - x₀) := by rw [he', sub_eq_add_neg]
      _ = y := by abel
  let M (x : ι → ℝ) := averagedJacobian f x₀ x
  let G (x : ι → ℝ) := x₀ - (M x)⁻¹ *ᵥ f x₀
  have hM : ContinuousOn M (intervalBox X) :=
    continuousOn_averagedJacobian (convex_intervalBox X)
      (fun x hx ↦ ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt) hx
  have hcInv : ContinuousOn (fun x ↦ (M x)⁻¹) (intervalBox X) := by
    intro x hx'
    have hunit : IsUnit (M x) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hnon _ (hav hx hx').1))
    obtain ⟨u, hu⟩ := hunit
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp_continuousWithinAt (hM x hx')
  have hmv : Continuous fun A : Matrix ι ι ℝ ↦ A *ᵥ f x₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hG : ContinuousOn G (intervalBox X) :=
    continuousOn_const.sub (hmv.comp_continuousOn hcInv)
  -- Apply Brouwer's theorem to the interval Newton map determined by the segment average.
  obtain ⟨y, hy, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_intervalBox X) (convex_intervalBox X) ⟨x₀, hx⟩ hG
    (fun y hy ↦ hN ⟨M y, (hav hx hy).1, rfl⟩)
  have he : M y *ᵥ (y - x₀) = f y - f x₀ := (hav hx hy).2
  have he' : y - x₀ = -((M y)⁻¹ *ᵥ f x₀) := by
    have hfix' : x₀ - (M y)⁻¹ *ᵥ f x₀ = y := hfix.eq
    calc
      y - x₀ = (x₀ - (M y)⁻¹ *ᵥ f x₀) - x₀ := congrArg (· - x₀) hfix'.symm
      _ = _ := by abel
  rw [he', Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (hnon _ (hav hx hy).1)), Matrix.one_mulVec] at he
  have hyzero : f y = 0 := by
    have hh : f y - f x₀ = (0 : ι → ℝ) - f x₀ := he.symm.trans (zero_sub (f x₀)).symm
    exact (sub_left_inj).mp hh
  exact ⟨y, ⟨hy, hyzero⟩, fun z hz ↦ hinj hz.1 hy (hz.2.trans hyzero.symm)⟩

open scoped Matrix.Norms.Operator in
/-- If the weighted absolute row sums are strictly less than the weights, scaling the
coordinates by the weights gives an operator norm strictly less than one. -/
theorem exists_weighted_conjugate_lt_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] (A : Matrix ι ι 𝕜) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ i, ∑ j, ‖A i j‖ * w j < w i) :
    letI : NormedRing (Matrix ι ι 𝕜) := Matrix.linftyOpNormedRing
    ∃ D : (Matrix ι ι 𝕜)ˣ, ‖(↑(D⁻¹) : Matrix ι ι 𝕜) * A * (D : Matrix ι ι 𝕜)‖₊ < 1 := by
  let _ : NormedRing (Matrix ι ι 𝕜) := Matrix.linftyOpNormedRing
  let d (i : ι) : 𝕜 := w i
  have hd (i : ι) : d i ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
  let D : (Matrix ι ι 𝕜)ˣ :=
    ⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hd i)),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
         exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))⟩
  let B := (↑(D⁻¹) : Matrix ι ι 𝕜) * A * (D : Matrix ι ι 𝕜)
  have hb (i j : ι) : B i j = (d i)⁻¹ * A i j * d j := by
    dsimp only [B, D]
    -- Unfold the chosen inverse rather than computing the matrix inverse by determinants.
    change (Matrix.diagonal (fun i ↦ (d i)⁻¹) * A * Matrix.diagonal d) i j = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hn : ‖B‖₊ < (1 : ℝ≥0) := by
    rw [Matrix.linfty_opNNNorm_def]
    refine (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0) < 1)).2 fun i _ ↦ ?_
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_sum, coe_nnNorm, NNReal.coe_one, hb, norm_mul, norm_inv, d,
      RCLike.norm_ofReal, abs_of_pos (hw _), mul_assoc, ← Finset.mul_sum]
    exact (inv_mul_lt_iff₀ (hw i)).2 (by simpa only [mul_one] using h i)
  exact ⟨D, hn⟩

/-- The side lengths of a box mapped strictly inside itself by an affine map give
positive weights that strictly bound the weighted absolute row sums of its linear part. -/
theorem exists_weighted_row_sum_lt_of_affine_image_subset_interior
    {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (X : ι → NonemptyInterval ℝ) (b : ι → ℝ)
    (h : (fun x ↦ b + A *ᵥ x) '' intervalBox X ⊆ interior (intervalBox X)) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, ∑ j, ‖A i j‖ * w j < w i := by
  have hin (x : ι → ℝ) (hx : x ∈ intervalBox X) (i : ι) :
      (b + A *ᵥ x) i ∈ Ioo (X i).fst (X i).snd := by
    have hz := h ⟨x, hx, rfl⟩
    simp only [intervalBox_def, interior_pi_set finite_univ, mem_univ_pi,
      NonemptyInterval.coe_def, interior_Icc] at hz
    exact hz i
  let w (i : ι) := (X i).snd - (X i).fst
  have hw (i : ι) : 0 < w i := by
    obtain ⟨hl, hr⟩ := hin _ (fst_mem_intervalBox X) i
    exact sub_pos.mpr (hl.trans hr)
  refine ⟨w, hw, fun i ↦ ?_⟩
  let u (j : ι) := if 0 ≤ A i j then (X j).snd else (X j).fst
  let l (j : ι) := if 0 ≤ A i j then (X j).fst else (X j).snd
  have hu : u ∈ intervalBox X := mem_intervalBox.mpr fun j ↦ by
    by_cases hj : 0 ≤ A i j
    · dsimp only [u]; rw [ite_eq_left hj]; exact ⟨(X j).fst_le_snd, le_rfl⟩
    · dsimp only [u]; rw [ite_eq_right hj]; exact ⟨le_rfl, (X j).fst_le_snd⟩
  have hl : l ∈ intervalBox X := mem_intervalBox.mpr fun j ↦ by
    by_cases hj : 0 ≤ A i j
    · dsimp only [l]; rw [ite_eq_left hj]; exact ⟨le_rfl, (X j).fst_le_snd⟩
    · dsimp only [l]; rw [ite_eq_right hj]; exact ⟨(X j).fst_le_snd, le_rfl⟩
  have hwidth : (b + A *ᵥ u) i - (b + A *ᵥ l) i < w i := by
    dsimp only [w]
    exact sub_lt_sub (hin u hu i).2 (hin l hl i).1
  have he : (b + A *ᵥ u) i - (b + A *ᵥ l) i =
      ∑ j, ‖A i j‖ * w j := by
    simp only [Pi.add_apply, add_sub_add_left_eq_sub, Matrix.mulVec, dotProduct,
      ← Finset.sum_sub_distrib, ← mul_sub, Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_or_gt 0 (A i j) with hj | hj
    · simp only [u, l, w, ite_eq_left hj, abs_of_nonneg hj]
    · simp only [u, l, w, ite_eq_right hj.not_ge, abs_of_neg hj]
      ring
  exact he ▸ hwidth

open scoped Matrix.Norms.Operator in
/-- **Gap 7.10.** Strict inclusion of the Krawczyk image certifies nonsingularity,
uniqueness and a root enclosure. The map is `C¹` near the shifted box `x₀ + X`. -/
theorem existsUnique_zero_of_krawczyk_subset_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (X : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (R : Matrix ι ι ℝ)
    (hx : 0 ∈ intervalBox X) (hf : ∀ y ∈ intervalBox X, ContDiffAt ℝ 1 f (x₀ + y))
    (hJ : ∀ y ∈ intervalBox X, ∃ A ∈ intervalMatrix J,
      ∀ v, fderiv ℝ f (x₀ + y) v = A *ᵥ v) :
    let K := {z | ∃ A ∈ intervalMatrix J, ∃ y ∈ intervalBox X,
      z = -(R *ᵥ f x₀) + (1 - R * A) *ᵥ y}
    K ⊆ interior (intervalBox X) →
      R.det ≠ 0 ∧ (∀ A ∈ intervalMatrix J, A.det ≠ 0) ∧
      (∃! y, y ∈ intervalBox X ∧ f (x₀ + y) = 0) ∧
      ∀ y ∈ intervalBox X, f (x₀ + y) = 0 → y ∈ K := by
  dsimp only
  intro hK
  have hunit (A : Matrix ι ι ℝ) (hA : A ∈ intervalMatrix J) : IsUnit (R * A) := by
    let T : Matrix ι ι ℝ := 1 - R * A
    have ht : (fun y ↦ -(R *ᵥ f x₀) + T *ᵥ y) '' intervalBox X ⊆
        interior (intervalBox X) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hK ⟨A, hA, y, hy, rfl⟩
    obtain ⟨w, hw, hrow⟩ := exists_weighted_row_sum_lt_of_affine_image_subset_interior T X _ ht
    obtain ⟨D, hD⟩ := exists_weighted_conjugate_lt_one T w hw hrow
    let U : Matrix ι ι ℝ := D
    let V : Matrix ι ι ℝ := ↑(D⁻¹)
    have hsmall : ‖V * T * U‖ < 1 := hD
    have hconj : IsUnit (1 - V * T * U) := isUnit_one_sub_of_norm_lt_one hsmall
    have he : 1 - V * T * U = V * (R * A) * U := by
      dsimp only [T]
      rw [mul_sub, sub_mul, mul_one, show V * U = 1 from D.inv_mul, sub_sub_cancel]
    rw [he] at hconj
    have he' : R * A = U * (V * (R * A) * U) * V := by
      simp only [← mul_assoc, show U * V = 1 from D.mul_inv, one_mul]
      rw [mul_assoc, show U * V = 1 from D.mul_inv, mul_one]
    rw [he']
    exact (D.isUnit.mul hconj).mul (D⁻¹).isUnit
  have hdet (A : Matrix ι ι ℝ) (hA : A ∈ intervalMatrix J) : R.det * A.det ≠ 0 := by
    simpa only [Matrix.det_mul, isUnit_iff_ne_zero] using
      (Matrix.isUnit_iff_isUnit_det _).mp (hunit A hA)
  obtain ⟨A₀, hA₀, _⟩ := hJ 0 hx
  have hR : R.det ≠ 0 := left_ne_zero_of_mul (hdet A₀ hA₀)
  have hA (A : Matrix ι ι ℝ) (hA₁ : A ∈ intervalMatrix J) : A.det ≠ 0 :=
    right_ne_zero_of_mul (hdet A hA₁)
  refine ⟨hR, hA, ?_⟩
  let g (y : ι → ℝ) := f (x₀ + y)
  have hg (y : ι → ℝ) (hy : y ∈ intervalBox X) : ContDiffAt ℝ 1 g y :=
    (hf y hy).comp y (contDiffAt_const.add contDiffAt_id)
  have hJg (y : ι → ℝ) (hy : y ∈ intervalBox X) :
      ∃ A ∈ intervalMatrix J, ∀ v, fderiv ℝ g y v = A *ᵥ v := by
    obtain ⟨A, hA, hD⟩ := hJ y hy
    refine ⟨A, hA, fun v ↦ ?_⟩
    have hderiv : HasFDerivAt g (fderiv ℝ f (x₀ + y)) y := by
      simpa only [g, Function.comp_def, ContinuousLinearMap.comp_id] using
        ((hf y hy).differentiableAt one_ne_zero).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_add x₀)
    rw [hderiv.fderiv, hD]
  have hsec {x y : ι → ℝ} (hx : x ∈ intervalBox X) (hy : y ∈ intervalBox X) :=
    averagedJacobian_mem_and_mulVec_sub (convex_intervalBox X) hg J hJg hx hy
  let G (y : ι → ℝ) := y - R *ᵥ g y
  have hG (y : ι → ℝ) (hy : y ∈ intervalBox X) : G y ∈
      {z | ∃ A ∈ intervalMatrix J, ∃ u ∈ intervalBox X,
        z = -(R *ᵥ f x₀) + (1 - R * A) *ᵥ u} := by
    obtain ⟨hM, hsec'⟩ := hsec hx hy
    refine ⟨averagedJacobian g 0 y, hM, y, hy, ?_⟩
    rw [sub_zero] at hsec'
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hsec',
      Matrix.mulVec_sub]
    have hg₀ : g 0 = f x₀ := by simp only [g, add_zero]
    rw [← hg₀]
    dsimp only [G]
    abel
  have hcMul : Continuous fun v ↦ R *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have hGc : ContinuousOn G (intervalBox X) :=
    continuousOn_id.sub (hcMul.comp_continuousOn
      (fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt))
  -- Brouwer gives a fixed point of the preconditioned residual map inside the box.
  obtain ⟨y, hy, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_intervalBox X) (convex_intervalBox X) ⟨0, hx⟩ hGc
    (fun z hz ↦ interior_subset (hK (hG z hz)))
  have hinj {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : Function.Injective (A *ᵥ ·) :=
    Matrix.mulVec_injective_iff_isUnit.mpr <|
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  have hyzero : g y = 0 := by
    have hEq : y - R *ᵥ g y = y := hfix.eq
    apply hinj hR
    change R *ᵥ g y = R *ᵥ (0 : ι → ℝ)
    rw [Matrix.mulVec_zero]
    exact sub_eq_self.mp hEq
  refine ⟨⟨y, ⟨hy, hyzero⟩, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hM, hEq⟩ := hsec hy hz.1
    have hz0 : g z = 0 := hz.2
    rw [hz0, hyzero, sub_self, ← Matrix.mulVec_zero (A := averagedJacobian g y z)] at hEq
    exact sub_eq_zero.mp (hinj (hA _ hM) hEq)
  · intro z hz hz0
    change g z = 0 at hz0
    have hEq : G z = z := by simp only [G, hz0, Matrix.mulVec_zero, sub_zero]
    exact hEq ▸ hG z hz

/-- A preconditioned residual bounds the error of an approximate solution of `A y = b` when the
approximate inverse `R` has defect `1 - R ∘ A` of norm less than one. No completeness or
invertibility is needed. -/
theorem norm_sub_le_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (R : F →L[𝕜] E) {b : F} {x y : E} (hy : A y = b)
    (h : ‖(1 : E →L[𝕜] E) - R.comp A‖ < 1) :
    ‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖(1 : E →L[𝕜] E) - R.comp A‖) := by
  have hsplit : y - x = R (b - A x) + ((1 : E →L[𝕜] E) - R.comp A) (y - x) := by
    rw [← hy, ← map_sub, sub_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, add_sub_cancel]
  have hbound := ((1 : E →L[𝕜] E) - R.comp A).le_opNorm (y - x)
  have htri := norm_add_le (R (b - A x)) (((1 : E →L[𝕜] E) - R.comp A) (y - x))
  rw [← hsplit] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **Gap 7.11.** A preconditioned residual yields a rigorous normwise error bound
when the approximate inverse has defect of norm less than one. -/
theorem norm_error_le_of_approximateInverse {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n))
    (h : ‖1 - R * A‖ < 1) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧
      ‖(A⁻¹).toEuclideanLin b - x‖ ≤
        ‖R.toEuclideanLin (b - A.toEuclideanLin x)‖ / (1 - ‖1 - R * A‖) := by
  have hRA : IsUnit (R * A) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  have hdet : R.det * A.det ≠ 0 := by
    simpa only [Matrix.det_mul, isUnit_iff_ne_zero] using
      (Matrix.isUnit_iff_isUnit_det _).mp hRA
  have hA := right_ne_zero_of_mul hdet
  have hR := left_ne_zero_of_mul hdet
  refine ⟨hA, hR, ?_⟩
  have hAx : A.toEuclideanLin ((A⁻¹).toEuclideanLin b) = b := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hE : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - R * A) =
      1 - (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) := by
    rw [map_sub, map_one, map_mul]
    rfl
  have hnorm : ‖1 - R * A‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 - R * A)‖ := rfl
  have hAx' : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A ((A⁻¹).toEuclideanLin b) = b := hAx
  have hres : ‖R.toEuclideanLin (b - A.toEuclideanLin x)‖ =
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R
        (b - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x)‖ := rfl
  rw [hnorm, hE] at h ⊢
  rw [hres]
  exact norm_sub_le_of_norm_one_sub_comp_lt_one _ _ hAx' h

open scoped Matrix.Norms.Operator in
/-- **Gap 7.12.** A strict interior affine enclosure forces the linear part to
have spectral radius less than one. -/
theorem realMatrixSpectralRadius_lt_one_of_image_subset_interior {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → NonemptyInterval ℝ) (b : Fin n → ℝ)
    (h : (fun x ↦ b + A *ᵥ x) '' intervalBox X ⊆ interior (intervalBox X)) :
    realMatrixSpectralRadius A < 1 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  obtain ⟨w, hw, hrow⟩ := exists_weighted_row_sum_lt_of_affine_image_subset_interior A X b h
  let M := A.map Complex.ofReal
  obtain ⟨D, hD⟩ := exists_weighted_conjugate_lt_one M w hw (fun i ↦ by
    simpa only [M, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs] using hrow i)
  let B := (↑(D⁻¹) : Matrix (Fin n) (Fin n) ℂ) * M * (D : Matrix (Fin n) (Fin n) ℂ)
  have hs : spectrum ℂ B = spectrum ℂ M := spectrum.units_conjugate (u := D⁻¹)
  have hr : spectralRadius ℂ M = spectralRadius ℂ B := by
    simp only [spectralRadius_eq_of_unital, hs]
  rw [realMatrixSpectralRadius_def, show A.map Complex.ofReal = M from rfl, hr]
  exact (spectralRadius_le_nnNorm B).trans_lt (ENNReal.coe_lt_coe.mpr hD)

/-- Integrating a monotone radial bound on the variation of the derivative bounds the
linearization remainder on a ball. -/
theorem norm_sub_sub_fderiv_le_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (ω : E) {g : ℝ → ℝ}
    (hg : Monotone g) (hg₀ : g 0 = 0)
    (hvar : ∀ v, ‖fderiv ℝ f (ω + v) - fderiv ℝ f ω‖ ≤ g ‖v‖)
    {v : E} {r : ℝ} (hv : ‖v‖ ≤ r) :
    ‖f (ω + v) - f ω - fderiv ℝ f ω v‖ ≤ ∫ t in (0 : ℝ)..r, g t := by
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  have hgpos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := hg₀ ▸ hg ht
  by_cases hv₀ : v = 0
  · simp only [hv₀, add_zero, sub_self, map_zero, norm_zero]
    exact intervalIntegral.integral_nonneg hr fun t ht ↦ hgpos ht.1
  let u := ‖v‖⁻¹ • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have hscale : ‖v‖ • u = v := by
    simp only [u, smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  let R : ℝ → F := (fun t ↦ f (ω + t • u)) - (fun t ↦ fderiv ℝ f ω (t • u))
  let R' (t : ℝ) := (fderiv ℝ f (ω + t • u) - fderiv ℝ f ω) u
  have hR (t : ℝ) : HasDerivAt R (R' t) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const u
    have h₁ := ((hf (ω + t • u)).hasFDerivAt.comp_hasDerivAt t (hl.const_add ω))
    have h₂ := (fderiv ℝ f ω).hasFDerivAt.comp_hasDerivAt t hl
    simpa only [R, R', Function.comp_def, sub_apply] using h₁.sub h₂
  -- Mathlib's integrated derivative bound applies to the radial path.
  have hlin : ‖R ‖v‖ - R 0‖ ≤ ∫ t in (0 : ℝ)..‖v‖, g t :=
    norm_sub_le_integral_of_norm_deriv_le_of_le hvpos.le
      (fun t _ ↦ (hR t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hR t).differentiableAt.differentiableWithinAt)
      (Eventually.of_forall fun t ht ↦ by
        rw [(hR t).deriv]
        have htu : ‖t • u‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu, mul_one]
        simpa only [hu, mul_one, htu, R'] using
          ((fderiv ℝ f (ω + t • u) - fderiv ℝ f ω).le_opNorm u).trans (by
            rw [hu, mul_one]
            simpa only [htu] using hvar (t • u)))
      hg.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hvpos.le hv
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ hgpos ht.1.le)
    hg.intervalIntegrable
  simpa only [R, Pi.sub_apply, hscale, zero_smul, add_zero, map_zero, sub_zero, sub_right_comm]
    using hlin.trans hmono

/-- The frozen Newton step has Lipschitz constant at most the product of the inverse norm
bound and the derivative variation on a convex set. -/
theorem lipschitzOnWith_frozenNewton {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (D : E ≃L[ℝ] F) {K L : ℝ≥0}
    (hK : ‖(D.symm : F →L[ℝ] E)‖ ≤ K)
    {s : Set E} (hs : Convex ℝ s)
    (hL : ∀ x ∈ s, ‖fderiv ℝ f x - (D : E →L[ℝ] F)‖ ≤ L) :
    LipschitzOnWith (K * L) (fun x ↦ x - D.symm (f x)) s := by
  let G (x : E) := x - D.symm (f x)
  have hG' (x : E) :
      HasFDerivAt G ((D.symm : F →L[ℝ] E).comp ((D : E →L[ℝ] F) - fderiv ℝ f x)) x := by
    have h := (hasFDerivAt_id x).sub
      ((D.symm : F →L[ℝ] E).hasFDerivAt.comp x (hf x).hasFDerivAt)
    have hDcomp : (D.symm : F →L[ℝ] E).comp (D : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E := by
      ext v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, D.symm_apply_apply, ContinuousLinearMap.id_apply]
    rw [ContinuousLinearMap.comp_sub, hDcomp]
    exact h
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hG' x).differentiableAt) (fun x hx ↦ ?_) hs
  rw [← NNReal.coe_le_coe, (hG' x).fderiv, NNReal.coe_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hK (by rw [norm_sub_rev]; exact hL x hx) (norm_nonneg _) K.coe_nonneg)

/-- **Gap 7.13.** Plum's quantitative enclosure in the dense-range case. The
derivative lower bound, density and completeness of `E` ensure invertibility at the center,
so `F` need not be complete. -/
theorem exists_zero_mem_closedBall_of_plum_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (ω : E) (g : ℝ → ℝ) {K δ α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hg : Monotone g) (hg₀ : g 0 = 0)
    (hf : Differentiable ℝ f) (hω : ‖f ω‖ ≤ δ)
    (hinv : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ f ω v‖) (hdense : DenseRange (fderiv ℝ f ω))
    (hvar : ∀ v, ‖fderiv ℝ f (ω + v) - fderiv ℝ f ω‖ ≤ g ‖v‖)
    (hδ : δ ≤ α / K - ∫ t in (0 : ℝ)..α, g t) (hsmall : K * g α < 1) :
    ∃ u ∈ Metric.closedBall ω α, f u = 0 ∧ Function.Bijective (fderiv ℝ f u) := by
  let D₀ := fderiv ℝ f ω
  have hanti : AntilipschitzWith ⟨K, hK.le⟩ D₀ := D₀.antilipschitz_of_bound hinv
  have he : IsUniformInducing D₀ := hanti.isUniformInducing D₀.uniformContinuous
  have hsurj : Function.Surjective D₀ := by
    have hclosed := hanti.isClosed_range D₀.uniformContinuous
    exact Set.range_eq_univ.mp (hclosed.closure_eq.symm.trans hdense.closure_range)
  let _ : CompleteSpace F := he.completeSpace_congr hsurj |>.mp ‹CompleteSpace E›
  let D : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective D₀
    (LinearMap.ker_eq_bot.mpr hanti.injective) (LinearMap.range_eq_top.mpr hsurj)
  have hD : (D : E →L[ℝ] F) = D₀ := rfl
  have hInv : ‖(D.symm : F →L[ℝ] E)‖ ≤ K := by
    refine (D.symm : F →L[ℝ] E).opNorm_le_bound hK.le fun y ↦ ?_
    have h : ‖D.symm y‖ ≤ K * ‖D₀ (D.symm y)‖ := hinv (D.symm y)
    rw [← hD, ContinuousLinearEquiv.coe_coe, D.apply_symm_apply] at h
    exact h
  let G (x : E) := x - D.symm (f x)
  let q : ℝ≥0 := ⟨K * g α, mul_nonneg hK.le (hg₀ ▸ hg hα.le)⟩
  have hvar' {x : E} (hx : x ∈ Metric.closedBall ω α) : ‖fderiv ℝ f x - D₀‖ ≤ g α := by
    have hb : ‖x - ω‖ ≤ α := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hωx : ω + (x - ω) = x := by rw [add_comm ω, sub_add_cancel]
    simpa only [hωx, D₀] using (hvar (x - ω)).trans (hg hb)
  have hLip : LipschitzOnWith q G (Metric.closedBall ω α) := by
    let L : ℝ≥0 := ⟨g α, hg₀ ▸ hg hα.le⟩
    exact lipschitzOnWith_frozenNewton (K := ⟨K, hK.le⟩) (L := L) hf D hInv
      (convex_closedBall ω α) fun _ hx ↦ hD.symm ▸ hvar' hx
  have hmaps : MapsTo G (Metric.closedBall ω α) (Metric.closedBall ω α) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have hrem := norm_sub_sub_fderiv_le_integral hf ω hg hg₀ hvar hx
    have hωx : ω + (x - ω) = x := by rw [add_comm ω, sub_add_cancel]
    rw [hωx] at hrem
    have hsplit : G x - ω = -D.symm (f x - f ω - D₀ (x - ω) + f ω) := by
      have hsum : f x - f ω - D₀ (x - ω) + f ω = f x - D₀ (x - ω) := by abel
      dsimp only [G]
      rw [hsum, ← hD, ContinuousLinearEquiv.coe_coe, map_sub, D.symm_apply_apply]
      abel
    rw [hsplit, norm_neg]
    refine ((D.symm : F →L[ℝ] E).le_opNorm _).trans ?_
    refine (mul_le_mul hInv ((norm_add_le _ _).trans (add_le_add hrem hω))
      (norm_nonneg _) hK.le).trans ?_
    rw [← le_div_iff₀' hK]
    linarith only [hδ]
  have hcontract : ContractingWith q (hmaps.restrict G _ _) :=
    ⟨hsmall, hLip.mapsToRestrict hmaps⟩
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontract
    (Metric.mem_closedBall_self hα.le) (edist_ne_top _ _)
  have hzero : f x = 0 := by
    have h := sub_eq_self.mp hfix.eq
    exact D.symm.injective (h.trans (map_zero _).symm)
  exact ⟨x, hx, hzero, (bijective_and_norm_le_of_inverse_perturbation D (fderiv ℝ f x)
    hInv hsmall (mul_le_mul_of_nonneg_left (hD ▸ hvar' hx) hK.le)).1⟩

end NASC

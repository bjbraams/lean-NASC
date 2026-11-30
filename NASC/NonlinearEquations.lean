module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NASC.NonlinearEquations.Scalar

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import NASC.Support.Analysis

/-!
# Nonlinear equations and algorithmic differentiation

Bisection, secant and Newton convergence (local quadratic convergence, Newton--Kantorovich,
damped and inexact Newton), Gauss--Newton, tangent predictors, and forward and reverse mode
algorithmic differentiation of register programs. See section 8 of the gap catalogue.
The local error estimates use Mathlib's integrated derivative bound and Neumann-series
invertibility criterion. Damped Newton convergence uses Mathlib's continuity of inversion
at units in a normed ring and the squared-norm derivative in a real inner product space.

## Main definitions

* `NASC.bisect`, `NASC.secantStep`, `NASC.newtonStep`: one step of each method.
* `NASC.ScalarInstruction 𝕜 ι`: one instruction of a register program, with its value
  `ScalarInstruction.eval` and tangent rule `ScalarInstruction.tangent`.
* `NASC.ScalarInstruction.evalProgram`, `forwardProgram`, `reverseProgram`: the run of a
  program, its forward (tangent) sweep and its reverse (adjoint) sweep.

## Main results

* `NASC.exists_bisection_root`: nested bisection intervals and the midpoint error.
* `NASC.secant_error_le_rpow`: the golden-ratio order of the secant method.
* `NASC.newtonStep_iterate_quadratic`: local quadratic convergence of Newton's method.
* `NASC.exists_newtonKantorovich_root`: the Newton--Kantorovich theorem.
* `NASC.eq_zero_of_mapClusterPt_dampedNewton`, `NASC.exists_inexactNewton_linear_bound`:
  damped and inexact Newton methods.
* `NASC.norm_gaussNewtonStep_sub_le`: the local Gauss--Newton error.
* `NASC.norm_sub_tangentPredictor_le`: the tangent predictor error.
* `NASC.ScalarInstruction.fderiv_evalProgram_apply`,
  `NASC.ScalarInstruction.sum_reverseProgram_mul_eq_sum_mul_fderiv`: forward and reverse mode.
* `NASC.ScalarInstruction.sum_reverseWork_le`: the reverse-mode cost bound in the unit-cost
  model.
-/

public section

noncomputable section

namespace NASC

open Filter Set

section Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Newton step at a point where the derivative is bijective. Theorems using it give
the bijectivity needed for the inverse function to be the linear inverse. -/
def newtonStep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : E :=
  x - Function.invFun (fderiv ℝ f x) (f x)

/-- The defining formula for one Newton step. -/
theorem newtonStep_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (x : E) : newtonStep f x = x - Function.invFun (fderiv ℝ f x) (f x) := by
  unfold newtonStep
  rfl

/-- When the derivative is surjective, the Newton correction solves the linearized equation. -/
theorem fderiv_sub_newtonStep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {x : E} (h : Function.Surjective (fderiv ℝ f x)) :
    fderiv ℝ f x (x - newtonStep f x) = f x := by
  rw [newtonStep_def, sub_sub_cancel]
  exact Function.invFun_eq (h (f x))

/-- When the derivative is bijective, the Newton step is `x - d` for the unique solution `d`
of the linearized equation. -/
theorem newtonStep_eq_sub_of_bijective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x d : E} (h : Function.Bijective (fderiv ℝ f x))
    (hd : fderiv ℝ f x d = f x) : newtonStep f x = x - d := by
  have he := h.1 ((fderiv_sub_newtonStep h.2).trans hd.symm)
  rw [← he, sub_sub_cancel]

/-- The local Newton error is the tangent-model error multiplied by the inverse derivative. -/
private theorem norm_newtonStep_sub_le_of_derivative_lipschitz {f : E → E} {x z : E}
    {C L R : ℝ} (hC : 0 ≤ C) (hz : f z = 0) (hx : x ∈ Metric.ball z R)
    (hf : ∀ y ∈ Metric.ball z R, DifferentiableAt ℝ f y)
    (hLip : ∀ y ∈ Metric.ball z R, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ L * ‖y - x‖)
    (hbij : Function.Bijective (fderiv ℝ f x))
    (hinv : ∀ v, ‖v‖ ≤ (2 * C) * ‖fderiv ℝ f x v‖) :
    ‖newtonStep f x - z‖ ≤ C * L * ‖x - z‖ ^ 2 := by
  let d := z - x
  let D := fderiv ℝ f x
  let y := fun t : ℝ ↦ x + t • d
  let e : ℝ → E := fun t ↦ f (y t) - f x - t • D d
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y t ∈ Metric.ball z R := by
    have he : y t - z = (1 - t) • (x - z) := by
      simp only [y, d, sub_smul, one_smul, smul_sub]
      abel
    rw [mem_ball_iff_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht.1])).trans_lt
      (mem_ball_iff_norm.mp hx)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt e ((fderiv ℝ f (y t) - D) d) t := by
    have h := HasFDerivAt.hasDerivAt_comp_add_smul (hf (y t) (hmem t ht)).hasFDerivAt
    simpa only [e, y, sub_apply, one_smul, id_eq] using
      (h.sub_const (f x)).fun_sub ((hasDerivAt_id t).smul_const (D d))
  have herror : ‖e 1 - e 0‖ ≤ (L * ‖d‖ ^ 2) / 2 := by
    apply norm_sub_endpoints_le_half hderiv
    intro t ht
    have h := hLip (y t) (hmem t ht)
    have htd : y t - x = t • d := add_sub_cancel_left _ _
    rw [htd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    calc
      _ ≤ ‖fderiv ℝ f (y t) - D‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring
  have hlinear : D (x - newtonStep f x) = f x := fderiv_sub_newtonStep hbij.2
  have heq : e 1 - e 0 = D (newtonStep f x - z) := by
    have hy : y 1 = z := by simp only [y, d, one_smul, add_sub_cancel]
    have h₁ : e 1 = -f x - D d := by
      dsimp only [e]
      rw [hy, hz, zero_sub, one_smul]
    have h₀ : e 0 = 0 := by simp only [e, y, zero_smul, add_zero, sub_self]
    rw [map_sub] at hlinear
    rw [h₁, h₀, sub_zero, ← hlinear]
    simp only [d, map_sub]
    abel
  calc
    _ ≤ (2 * C) * ‖D (newtonStep f x - z)‖ := hinv _
    _ ≤ (2 * C) * ((L * ‖d‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left
      (heq ▸ herror) (mul_nonneg two_pos.le hC)
    _ = _ := by
      have hd : ‖d‖ = ‖x - z‖ := norm_sub_rev z x
      rw [hd]
      ring

/-- **Gap 8.5.** Local quadratic Newton convergence on the guaranteed ball around a
nondegenerate root, with uniform Lipschitz control of the derivative. -/
theorem newtonStep_iterate_quadratic [CompleteSpace E] {f : E → E} {z x₀ : E} {C L R : ℝ}
    (D : E ≃L[ℝ] E) (hD : HasFDerivAt f (D : E →L[ℝ] E) z)
    (hC : 0 < C) (hCi : ‖(D.symm : E →L[ℝ] E)‖ ≤ C)
    (hL : 0 < L) (hR : 0 < R) (hz : f z = 0)
    (hf : ∀ x ∈ Metric.ball z R, DifferentiableAt ℝ f x)
    (hLip : ∀ x ∈ Metric.ball z R, ∀ y ∈ Metric.ball z R,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    (hx : x₀ ∈ Metric.ball z (min R (1 / (2 * C * L)))) :
    let x := fun k ↦ (newtonStep f)^[k] x₀
    Tendsto x atTop (nhds z) ∧ ∀ k : ℕ, x k ∈ Metric.ball z (min R (1 / (2 * C * L))) ∧
      Function.Bijective (fderiv ℝ f (x k)) ∧ ‖x (k + 1) - z‖ ≤ C * L * ‖x k - z‖ ^ 2 := by
  intro x
  let r := min R (1 / (2 * C * L))
  have hzR : z ∈ Metric.ball z R := Metric.mem_ball_self hR
  have hlocal (y : E) (hy : y ∈ Metric.ball z r) :
      Function.Bijective (fderiv ℝ f y) ∧
      ‖newtonStep f y - z‖ ≤ C * L * ‖y - z‖ ^ 2 ∧
      ‖newtonStep f y - z‖ ≤ (1 / 2) * ‖y - z‖ := by
    have hyR : y ∈ Metric.ball z R := Metric.ball_subset_ball (min_le_left _ _) hy
    have hclose := hLip y hyR z hzR
    rw [hD.fderiv] at hclose
    have hnear : C * L * ‖y - z‖ ≤ 1 / 2 := by
      have hy' := (mem_ball_iff_norm.mp hy).le.trans (min_le_right R (1 / (2 * C * L)))
      have h := (le_div_iff₀ (by positivity : 0 < 2 * C * L)).mp hy'
      linarith only [h]
    have hperturb : C * ‖fderiv ℝ f y - (D : E →L[ℝ] E)‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hclose hC.le).trans (by simpa only [mul_assoc] using hnear)
    obtain ⟨hb, hi⟩ := bijective_and_norm_le_of_inverse_perturbation D (fderiv ℝ f y)
      hCi (by norm_num) hperturb
    have hbound := norm_newtonStep_sub_le_of_derivative_lipschitz hC.le hz hyR hf
      (fun w hw ↦ hLip w hw y hyR) hb (by convert hi using 2; ring)
    refine ⟨hb, hbound, hbound.trans ?_⟩
    simpa only [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_right hnear (norm_nonneg (y - z))
  have hx_succ (k : ℕ) : x (k + 1) = newtonStep f (x k) := Function.iterate_succ_apply' ..
  have hball (k : ℕ) : x k ∈ Metric.ball z r := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [hx_succ, mem_ball_iff_norm]
      exact ((hlocal (x k) ih).2.2.trans (by linarith only [norm_nonneg (x k - z)])).trans_lt
        (mem_ball_iff_norm.mp ih)
  refine ⟨?_, fun k ↦ ⟨hball k, (hlocal (x k) (hball k)).1, hx_succ k ▸
    (hlocal (x k) (hball k)).2.1⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom (k : ℕ) : ‖x k - z‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - z‖ := by
    induction k with
    | zero => simp only [pow_zero, one_mul, x, Function.iterate_zero_apply, le_refl]
    | succ k ih =>
      rw [hx_succ, pow_succ']
      exact ((hlocal (x k) (hball k)).2.2.trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by ring)
  refine squeeze_zero (fun k ↦ norm_nonneg _) hgeom ?_
  have hp : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul] using hp.mul_const ‖x₀ - z‖

/-- Scalar majorant `(L / 2) * t ^ 2 - t + a`, with roots at the Kantorovich radii. -/
private def kantorovichMajorant (a L t : ℝ) : ℝ := (L / 2) * t ^ 2 - t + a

/-- The smaller Kantorovich radius `(1 - √(1 - 2 a L)) / L`. -/
private def kantorovichLower (a L : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * a * L)) / L

/-- The larger Kantorovich radius `(1 + √(1 - 2 a L)) / L`. -/
private def kantorovichUpper (a L : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 2 * a * L)) / L

/-- One Newton step of the scalar majorant. -/
private def kantorovichNewton (a L t : ℝ) : ℝ :=
  t - kantorovichMajorant a L t / (L * t - 1)

/-- Newton iterates of the scalar majorant, started at `0`. -/
private def kantorovichIter (a L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => kantorovichNewton a L (kantorovichIter a L n)

@[simp] private theorem kantorovichIter_zero (a L : ℝ) : kantorovichIter a L 0 = 0 := rfl

@[simp] private theorem kantorovichIter_succ (a L : ℝ) (n : ℕ) :
    kantorovichIter a L (n + 1) = kantorovichNewton a L (kantorovichIter a L n) := rfl

private theorem kantorovichMajorant_def (a L t : ℝ) :
    kantorovichMajorant a L t = (L / 2) * t ^ 2 - t + a := rfl

private theorem kantorovichLower_def (a L : ℝ) :
    kantorovichLower a L = (1 - Real.sqrt (1 - 2 * a * L)) / L := rfl

private theorem kantorovichUpper_def (a L : ℝ) :
    kantorovichUpper a L = (1 + Real.sqrt (1 - 2 * a * L)) / L := rfl

private theorem kantorovichNewton_def (a L t : ℝ) :
    kantorovichNewton a L t = t - kantorovichMajorant a L t / (L * t - 1) := rfl

private theorem kantorovich_disc_nonneg {a L : ℝ} (h : a * L ≤ 1 / 2) :
    0 ≤ 1 - 2 * a * L := by linarith

private theorem sq_sqrt_disc {a L : ℝ} (h : a * L ≤ 1 / 2) :
    Real.sqrt (1 - 2 * a * L) ^ 2 = 1 - 2 * a * L :=
  Real.sq_sqrt (kantorovich_disc_nonneg h)

private theorem kantorovichLower_pos {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hsmall : a * L ≤ 1 / 2) : 0 < kantorovichLower a L := by
  have hδ : Real.sqrt (1 - 2 * a * L) < Real.sqrt 1 := by
    have hlt : 1 - 2 * a * L < 1 := by
      have : 0 < a * L := mul_pos ha hL
      linarith
    exact Real.sqrt_lt_sqrt (kantorovich_disc_nonneg hsmall) hlt
  rw [Real.sqrt_one] at hδ
  exact div_pos (sub_pos.mpr hδ) hL

private theorem kantorovichLower_le_inv {a L : ℝ} (hL : 0 < L) :
    kantorovichLower a L ≤ 1 / L := by
  rw [kantorovichLower_def, div_le_div_iff_of_pos_right hL]
  have hδ : 0 ≤ Real.sqrt (1 - 2 * a * L) := Real.sqrt_nonneg _
  linarith

private theorem kantorovichLower_le_upper {a L : ℝ} (hL : 0 < L) :
    kantorovichLower a L ≤ kantorovichUpper a L := by
  rw [kantorovichLower_def, kantorovichUpper_def, div_le_div_iff_of_pos_right hL]
  have hδ : 0 ≤ Real.sqrt (1 - 2 * a * L) := Real.sqrt_nonneg _
  linarith

private theorem kantorovichMajorant_lower {a L : ℝ} (hL : L ≠ 0) (hsmall : a * L ≤ 1 / 2) :
    kantorovichMajorant a L (kantorovichLower a L) = 0 := by
  rw [kantorovichMajorant_def, kantorovichLower_def]
  set δ := Real.sqrt (1 - 2 * a * L)
  have hδ : δ ^ 2 = 1 - 2 * a * L := by simpa [δ] using sq_sqrt_disc hsmall
  field_simp
  ring_nf
  rw [hδ]
  ring

private theorem kantorovichMajorant_eq_mul {a L t : ℝ} (hL : L ≠ 0) (hsmall : a * L ≤ 1 / 2) :
    kantorovichMajorant a L t =
      (L / 2) * (t - kantorovichLower a L) * (t - kantorovichUpper a L) := by
  set r0 := kantorovichLower a L with hr0
  set r1 := kantorovichUpper a L with hr1
  have hlow := kantorovichMajorant_lower hL hsmall
  rw [← hr0] at hlow
  have hsum : r0 + r1 = 2 / L := by
    rw [hr0, hr1, kantorovichLower_def, kantorovichUpper_def]
    field_simp
    ring
  rw [kantorovichMajorant_def] at hlow ⊢
  have ha : a = r0 - (L / 2) * r0 ^ 2 := by linear_combination hlow
  have hr1s : r1 = 2 / L - r0 := by linear_combination hsum
  rw [ha, hr1s]
  field_simp
  ring_nf

/-- The majorant is nonnegative only up to the smaller root, below the larger root. -/
private theorem le_kantorovichLower_of_majorant_nonneg {a L τ : ℝ} (hL : 0 < L)
    (hsmall : a * L ≤ 1 / 2) (hψ : 0 ≤ kantorovichMajorant a L τ)
    (hup : τ < kantorovichUpper a L) : τ ≤ kantorovichLower a L := by
  have hfac := kantorovichMajorant_eq_mul hL.ne' hsmall (t := τ)
  have hhalf : 0 < L / 2 := by positivity
  have hψ' : 0 ≤ (L / 2) * ((τ - kantorovichLower a L) * (τ - kantorovichUpper a L)) := by
    rw [← mul_assoc, ← hfac]
    exact hψ
  have hprod : 0 ≤ (τ - kantorovichLower a L) * (τ - kantorovichUpper a L) :=
    nonneg_of_mul_nonneg_right hψ' hhalf
  rcases le_or_gt τ (kantorovichLower a L) with hle | hgt
  · exact hle
  · have hpos : 0 < τ - kantorovichLower a L := sub_pos.mpr hgt
    have hup' : 0 ≤ τ - kantorovichUpper a L := by
      have hle : (τ - kantorovichLower a L) * 0 ≤
          (τ - kantorovichLower a L) * (τ - kantorovichUpper a L) := by
        simpa using hprod
      exact le_of_mul_le_mul_of_pos_left hle hpos
    linarith

private theorem kantorovichNewton_lower_sub {a L t : ℝ} (hL : 0 < L) (hsmall : a * L ≤ 1 / 2)
    (ht : t < 1 / L) : kantorovichLower a L - kantorovichNewton a L t =
      (kantorovichLower a L - t) ^ 2 / (2 * (1 / L - t)) := by
  have hroot := kantorovichMajorant_lower hL.ne' hsmall
  set r0 := kantorovichLower a L
  rw [kantorovichMajorant_def] at hroot
  have ha : a = r0 - (L / 2) * r0 ^ 2 := by linear_combination hroot
  rw [kantorovichNewton_def, kantorovichMajorant_def, ha]
  have hlt : t * L < 1 := (lt_div_iff₀ hL).mp ht
  have hden : t * L - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hgap : 1 / L - t ≠ 0 := sub_ne_zero.mpr ht.ne.symm
  rw [show 1 / L - t = (1 - t * L) / L by field_simp]
  field_simp
  ring_nf

private theorem kantorovichMajorant_newton {a L t : ℝ} (ht : L * t ≠ 1) :
    kantorovichMajorant a L (kantorovichNewton a L t) =
      (L / 2) * (kantorovichNewton a L t - t) ^ 2 := by
  simp only [kantorovichNewton_def, kantorovichMajorant_def]
  have hden : L * t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp
  ring_nf

private theorem kantorovichIter_lt_lower {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hsmall : a * L ≤ 1 / 2) (n : ℕ) :
    0 ≤ kantorovichIter a L n ∧ kantorovichIter a L n < kantorovichLower a L ∧
      kantorovichIter a L n < kantorovichIter a L (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [kantorovichIter_zero], kantorovichLower_pos ha hL hsmall, ?_⟩
    have hnewton : kantorovichNewton a L 0 = a := by
      simp only [kantorovichNewton_def, kantorovichMajorant_def]
      field_simp
      ring
    simpa [kantorovichIter_succ, kantorovichIter_zero, hnewton] using ha
  | succ n ih =>
    have ht := ih.2.1.trans_le (kantorovichLower_le_inv hL)
    have hstep := kantorovichNewton_lower_sub hL hsmall ht
    have hden : 0 < 2 * (1 / L - kantorovichIter a L n) := by
      have : 0 < 1 / L - kantorovichIter a L n := sub_pos.mpr ht
      positivity
    have hpos : 0 < kantorovichLower a L - kantorovichNewton a L (kantorovichIter a L n) := by
      rw [hstep]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr ih.2.1)) hden
    have hlt : kantorovichIter a L (n + 1) < kantorovichLower a L := by
      simpa [kantorovichIter_succ] using sub_pos.mp hpos
    refine ⟨ih.1.trans ih.2.2.le, hlt, ?_⟩
    · have ht1 : kantorovichIter a L (n + 1) < 1 / L :=
        hlt.trans_le (kantorovichLower_le_inv hL)
      have hψ : 0 < kantorovichMajorant a L (kantorovichIter a L (n + 1)) := by
        rw [kantorovichMajorant_eq_mul hL.ne' hsmall]
        have hlow : kantorovichIter a L (n + 1) - kantorovichLower a L < 0 := sub_neg.mpr hlt
        have hup : kantorovichIter a L (n + 1) - kantorovichUpper a L < 0 :=
          sub_neg.mpr (hlt.trans_le (kantorovichLower_le_upper hL))
        have hhalf : 0 < L / 2 := by positivity
        have hneg := mul_pos_of_neg_of_neg hlow hup
        have : (L / 2) * (kantorovichIter a L (n + 1) - kantorovichLower a L) *
            (kantorovichIter a L (n + 1) - kantorovichUpper a L) =
            (L / 2) * ((kantorovichIter a L (n + 1) - kantorovichLower a L) *
              (kantorovichIter a L (n + 1) - kantorovichUpper a L)) := by ring
        rw [this]
        exact mul_pos hhalf hneg
      have hderiv : L * kantorovichIter a L (n + 1) - 1 < 0 := by
        have hmul : kantorovichIter a L (n + 1) * L < 1 := (lt_div_iff₀ hL).mp ht1
        rw [mul_comm] at hmul
        linarith
      rw [kantorovichIter_succ a L (n + 1), kantorovichNewton_def]
      linarith [div_neg_of_pos_of_neg hψ hderiv]

private theorem kantorovichIter_lower_sub {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hsmall : a * L ≤ 1 / 2) (n : ℕ) :
    kantorovichLower a L - kantorovichIter a L (n + 1) =
      (kantorovichLower a L - kantorovichIter a L n) ^ 2 /
        (2 * (1 / L - kantorovichIter a L n)) := by
  have ht := (kantorovichIter_lt_lower ha hL hsmall n).2.1.trans_le
    (kantorovichLower_le_inv hL)
  simpa [kantorovichIter_succ] using kantorovichNewton_lower_sub hL hsmall ht

private theorem one_sub_pow_le_mul {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    1 - α ^ m ≤ (m : ℝ) * (1 - α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      1 - α ^ (m + 1) = 1 - α ^ m + α ^ m * (1 - α) := by ring
      _ ≤ (m : ℝ) * (1 - α) + α ^ m * (1 - α) := add_le_add ih le_rfl
      _ ≤ (m : ℝ) * (1 - α) + 1 * (1 - α) := by
        gcongr
        exact pow_le_one₀ hα0 hα1
      _ = ↑(m + 1) * (1 - α) := by
        rw [Nat.cast_succ]
        ring

private theorem sq_div_two_add_mono {d e₁ e₂ : ℝ} (hd : 0 ≤ d) (he₁ : 0 ≤ e₁) (hle : e₁ ≤ e₂) :
    e₁ ^ 2 / (2 * (d + e₁)) ≤ e₂ ^ 2 / (2 * (d + e₂)) := by
  have he₂ : 0 ≤ e₂ := le_trans he₁ hle
  have hsq : e₁ * e₁ ≤ e₂ * e₂ := mul_self_le_mul_self he₁ hle
  have hmul : e₁ ^ 2 * (d + e₂) ≤ e₂ ^ 2 * (d + e₁) := by
    calc
      e₁ ^ 2 * (d + e₂) = e₁ * e₁ * d + e₁ * (e₁ * e₂) := by ring
      _ ≤ e₂ * e₂ * d + e₁ * (e₂ * e₂) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hsq hd) ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle he₂) he₁
      _ = e₂ ^ 2 * (d + e₁) := by ring
  by_cases h0 : d + e₁ = 0
  · have he0 : e₁ = 0 := by linarith
    rw [he0, zero_pow (by decide), zero_div]
    exact div_nonneg (sq_nonneg _) (by linarith [h0, hle])
  · have hsum1 : 0 < d + e₁ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hsum2 : 0 < d + e₂ := by linarith
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (d + e₁)) (by positivity : 0 < 2 * (d + e₂))]
    calc
      e₁ ^ 2 * (2 * (d + e₂)) = 2 * (e₁ ^ 2 * (d + e₂)) := by ring
      _ ≤ 2 * (e₂ ^ 2 * (d + e₁)) := mul_le_mul_of_nonneg_left hmul zero_le_two
      _ = e₂ ^ 2 * (2 * (d + e₁)) := by ring

private theorem kantorovichBound_succ_le {r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (n : ℕ) :
    (r / 2 ^ n * α ^ (2 ^ n)) ^ 2 / (2 * (r * (1 - α) + r / 2 ^ n * α ^ (2 ^ n))) ≤
      r / 2 ^ (n + 1) * α ^ (2 ^ (n + 1)) := by
  set p := α ^ (2 ^ n) with hp
  set q := (2 : ℝ) ^ n with hqdef
  have hq : 0 < q := by positivity
  have hgap : 0 ≤ q * (1 - α) - (1 - p) := by
    have hkey := one_sub_pow_le_mul hα0 hα1 (2 ^ n)
    have hcast : ((2 ^ n : ℕ) : ℝ) = q := by
      rw [hqdef, Nat.cast_pow]
      rfl
    rw [← hp, hcast] at hkey
    linarith
  have hden : 0 < r * (1 - α) + r * p / q := by
    by_cases hα : α = 1
    · have hp1 : p = 1 := by simp [hp, hα]
      simp [hα, hp1]
      positivity
    · have : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 hα)
      positivity
  have hden2 : 0 < 2 * (r * (1 - α) + r * p / q) := by positivity
  have hBn : r / 2 ^ n * α ^ (2 ^ n) = r * p / q := by
    rw [hp, hqdef]
    ring
  have hsucc : r / 2 ^ (n + 1) * α ^ (2 ^ (n + 1)) = r * p ^ 2 / (q * 2) := by
    have h2 : (2 : ℝ) ^ (n + 1) = q * 2 := by rw [pow_succ, hqdef, mul_comm]
    have hαpow : α ^ (2 ^ (n + 1)) = p ^ 2 := by
      rw [pow_succ, pow_mul, hp]
    rw [h2, hαpow]
    ring
  rw [hBn, hsucc, div_le_iff₀ hden2]
  field_simp
  nlinarith [hgap, sq_nonneg (r * p)]

private theorem kantorovichIter_error_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hsmall : a * L ≤ 1 / 2) (n : ℕ) :
    kantorovichLower a L - kantorovichIter a L n ≤
      (1 / L) / 2 ^ n * (kantorovichLower a L * L) ^ (2 ^ n) := by
  have hr : 0 < 1 / L := div_pos one_pos hL
  set r := 1 / L with hrdef
  set α := kantorovichLower a L * L with hαdef
  have hα0 : 0 ≤ α := by
    have := (kantorovichLower_pos ha hL hsmall).le
    positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef, kantorovichLower_def]
    field_simp
    have hδ : 0 ≤ Real.sqrt (1 - 2 * a * L) := Real.sqrt_nonneg _
    linarith
  have hd : r * (1 - α) = r - kantorovichLower a L := by
    rw [hαdef, hrdef]
    field_simp
  induction n with
  | zero =>
    simp only [kantorovichIter_zero, sub_zero, pow_zero, pow_one, div_one]
    rw [hαdef, hrdef]
    field_simp
    exact le_rfl
  | succ n ih =>
    have he : 0 ≤ kantorovichLower a L - kantorovichIter a L n :=
      sub_nonneg.mpr (kantorovichIter_lt_lower ha hL hsmall n).2.1.le
    have hrec := kantorovichIter_lower_sub ha hL hsmall n
    have hshift : r - kantorovichIter a L n =
        r * (1 - α) + (kantorovichLower a L - kantorovichIter a L n) := by
      linear_combination -hd
    calc
      kantorovichLower a L - kantorovichIter a L (n + 1) =
          (kantorovichLower a L - kantorovichIter a L n) ^ 2 /
            (2 * (r - kantorovichIter a L n)) := by
        simpa [r] using hrec
      _ = (kantorovichLower a L - kantorovichIter a L n) ^ 2 /
            (2 * (r * (1 - α) + (kantorovichLower a L - kantorovichIter a L n))) := by
        rw [hshift]
      _ ≤ (r / 2 ^ n * α ^ (2 ^ n)) ^ 2 /
            (2 * (r * (1 - α) + r / 2 ^ n * α ^ (2 ^ n))) :=
        sq_div_two_add_mono (mul_nonneg hr.le (sub_nonneg.mpr hα1)) he ih
      _ ≤ r / 2 ^ (n + 1) * α ^ (2 ^ (n + 1)) :=
        kantorovichBound_succ_le hr hα0 hα1 n

private theorem tendsto_kantorovichBound {r α : ℝ} (hr : 0 ≤ r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun n : ℕ => r / 2 ^ n * α ^ (2 ^ n)) atTop (nhds 0) := by
  have hle (n : ℕ) : r / 2 ^ n * α ^ (2 ^ n) ≤ r * (1 / 2) ^ n := by
    have hpow : α ^ (2 ^ n) ≤ 1 := pow_le_one₀ hα0 hα1
    calc
      r / 2 ^ n * α ^ (2 ^ n) ≤ r / 2 ^ n * 1 := by gcongr
      _ = r * (1 / 2) ^ n := by
        rw [mul_one, div_eq_mul_inv, ← one_div, ← one_div_pow]
  refine squeeze_zero (fun n => by positivity) hle ?_
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).const_mul r

/-- The quadratic Taylor remainder along a segment, with the derivative controlled on the open
segment and the map continuous up to the endpoint. -/
private theorem norm_segment_taylor_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {u d : E} {c : ℝ}
    (hcont : ContinuousOn (fun s : ℝ => f (u + s • d)) (Icc (0 : ℝ) 1))
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f (u + s • d))
    (hLip : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ f (u + s • d) - fderiv ℝ f u‖ ≤ c * s * ‖d‖) :
    ‖f (u + d) - f u - fderiv ℝ f u d‖ ≤ (c / 2) * ‖d‖ ^ 2 := by
  let e : ℝ → F := fun s => f (u + s • d) - f u - s • (fderiv ℝ f u) d
  let C := c * ‖d‖ ^ 2
  have hcont_e : ContinuousOn e (Icc (0 : ℝ) 1) :=
    (hcont.sub continuousOn_const).sub
      (continuous_id.smul continuous_const).continuousOn
  have hdiff : DifferentiableOn ℝ e (Ioo (0 : ℝ) 1) := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => u + t • d) d s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const d).const_add u
    have hf' := (hf s hs).hasFDerivAt.comp_hasDerivAt s hline
    exact ((hf'.sub_const (f u)).fun_sub
      ((hasDerivAt_id s).smul_const ((fderiv ℝ f u) d))).differentiableAt.differentiableWithinAt
  have hspeed : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv e s‖ ≤ C * s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => u + t • d) d s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const d).const_add u
    have hf' := (hf s hs).hasFDerivAt.comp_hasDerivAt s hline
    have hde : HasDerivAt e ((fderiv ℝ f (u + s • d) - fderiv ℝ f u) d) s := by
      simpa [e] using (hf'.sub_const (f u)).fun_sub
        ((hasDerivAt_id s).smul_const ((fderiv ℝ f u) d))
    rw [hde.deriv]
    calc
      _ ≤ ‖fderiv ℝ f (u + s • d) - fderiv ℝ f u‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c * s * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right (hLip s hs) (norm_nonneg _)
      _ = C * s := by
        dsimp only [C]
        ring
  have hint := norm_sub_le_integral_of_norm_deriv_le_of_le (B := fun s : ℝ => C * s) zero_le_one
    hcont_e hdiff (Filter.Eventually.of_forall hspeed)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, integral_id, one_pow, zero_pow (by decide),
    sub_zero] at hint
  have he0 : e 0 = 0 := by simp [e]
  have he1 : e 1 = f (u + d) - f u - fderiv ℝ f u d := by simp [e]
  rw [he0, he1, sub_zero] at hint
  linarith
/-- One Newton step of the majorant advances by `ψ(t) / (1 - L * t)`. -/
private theorem kantorovichNewton_sub (a L t : ℝ) :
    kantorovichNewton a L t - t = kantorovichMajorant a L t / (1 - L * t) := by
  have hneg : L * t - 1 = -(1 - L * t) := by ring
  rw [kantorovichNewton_def, hneg, div_neg, sub_neg_eq_add]
  abel

/-- The quadratic Taylor remainder between two points of an open ball on which `f'` is
`c`-Lipschitz. -/
private theorem norm_sub_taylor_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z x y : E} {c R : ℝ} (hx : x ∈ Metric.ball z R) (hy : y ∈ Metric.ball z R)
    (hf : ∀ w ∈ Metric.ball z R, DifferentiableAt ℝ f w)
    (hLip : ∀ u ∈ Metric.ball z R, ∀ v ∈ Metric.ball z R,
      ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ c * ‖u - v‖) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (c / 2) * ‖y - x‖ ^ 2 := by
  let d := y - x
  let γ : ℝ → E := fun s ↦ x + s • d
  let e : ℝ → F := fun s ↦ f (γ s) - f x - s • (fderiv ℝ f x) d
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ Metric.ball z R := by
    have hseg : γ s ∈ segment ℝ x y := by
      refine ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, ?_⟩
      simp only [γ, d, sub_smul, one_smul, smul_sub]
      abel
    exact (convex_ball z R).segment_subset hx hy hseg
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt e ((fderiv ℝ f (γ s) - fderiv ℝ f x) d) s := by
    have h := HasFDerivAt.hasDerivAt_comp_add_smul (hf _ (hmem s hs)).hasFDerivAt
    simpa only [e, γ, sub_apply, one_smul, id_eq] using
      (h.sub_const (f x)).fun_sub ((hasDerivAt_id s).smul_const ((fderiv ℝ f x) d))
  have hC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(fderiv ℝ f (γ s) - fderiv ℝ f x) d‖ ≤ c * ‖d‖ ^ 2 * s := by
    have hpath : ‖γ s - x‖ = s * ‖d‖ := by
      simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc
      _ ≤ ‖fderiv ℝ f (γ s) - fderiv ℝ f x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c * ‖γ s - x‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hLip _ (hmem s hs) _ hx) (norm_nonneg _)
      _ = c * ‖d‖ ^ 2 * s := by rw [hpath]; ring
  have herr := norm_sub_endpoints_le_half hd hC
  have he0 : e 0 = 0 := by simp [e, γ]
  have he1 : e 1 = f y - f x - (fderiv ℝ f x) d := by simp [e, γ, d]
  rw [he0, he1, sub_zero] at herr
  simpa [d, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using herr

/-- A derivative within distance `t` of an invertible derivative stays invertible, with an
explicit bound on the composed inverse. -/
private theorem bijective_and_norm_newtonStep [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ x : E} {b c t : ℝ}
    (D : E ≃L[ℝ] F) (hD : HasFDerivAt f (D : E →L[ℝ] F) x₀)
    (hb : 0 ≤ b) (hq : b * c * t < 1) (hinv : ‖(D.symm : F →L[ℝ] E)‖ ≤ b)
    (hx : ‖x - x₀‖ ≤ t) (hc : 0 ≤ c)
    (hLip : ‖fderiv ℝ f x - fderiv ℝ f x₀‖ ≤ c * ‖x - x₀‖) :
    Function.Bijective (fderiv ℝ f x) ∧ ∀ v, ‖v‖ ≤ (1 / (1 - b * c * t)) *
      ‖(D.symm : F →L[ℝ] E) ((fderiv ℝ f x) v)‖ := by
  set A := (D.symm : F →L[ℝ] E).comp (fderiv ℝ f x)
  set q := b * c * t
  have hDx : fderiv ℝ f x₀ = (D : E →L[ℝ] F) := hD.fderiv
  have hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ q := by
    have hsub : A - ContinuousLinearMap.id ℝ E =
        (D.symm : F →L[ℝ] E).comp (fderiv ℝ f x - (D : E →L[ℝ] F)) := by
      ext v
      simp only [A, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hsub]
    calc
      _ ≤ ‖(D.symm : F →L[ℝ] E)‖ * ‖fderiv ℝ f x - (D : E →L[ℝ] F)‖ :=
        (D.symm : F →L[ℝ] E).opNorm_comp_le _
      _ ≤ b * (c * ‖x - x₀‖) := by
        rw [← hDx]
        exact mul_le_mul hinv hLip (norm_nonneg _) hb
      _ ≤ b * (c * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hc) hb
      _ = q := by
        dsimp only [q]
        ring
  have hC : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.norm_id_le
  have hperturb : 1 * ‖A - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)‖ ≤ q := by
    rw [ContinuousLinearEquiv.coe_refl, one_mul]
    exact hA
  obtain ⟨hAb, hv⟩ := bijective_and_norm_le_of_inverse_perturbation
    (ContinuousLinearEquiv.refl ℝ E) A hC hq hperturb
  refine ⟨(Function.Bijective.of_comp_iff' D.symm.bijective (⇑(fderiv ℝ f x))).mp ?_, fun v ↦ ?_⟩
  · convert hAb using 1
    ext v
    simp [A, ContinuousLinearMap.comp_apply]
  · simpa [A, ContinuousLinearMap.comp_apply] using hv v

section KantorovichBanach

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x₀ : E} {a b c : ℝ}
/-- The Newton correction is at most the corresponding majorant step. -/
private theorem norm_newton_increment_le (D : E ≃L[ℝ] F)
    (hD : HasFDerivAt f (D : E →L[ℝ] F) x₀) (hb : 0 < b) (hc : 0 < c)
    (hinv : ‖(D.symm : F →L[ℝ] E)‖ ≤ b) {x : E} {t : ℝ}
    (hLip : ‖fderiv ℝ f x - fderiv ℝ f x₀‖ ≤ c * ‖x - x₀‖)
    (ht : t < 1 / (b * c)) (hx : ‖x - x₀‖ ≤ t)
    (hg : ‖(D.symm : F →L[ℝ] E) (f x)‖ ≤ kantorovichMajorant a (b * c) t) :
    ‖newtonStep f x - x‖ ≤ kantorovichNewton a (b * c) t - t := by
  have hL : 0 < b * c := mul_pos hb hc
  have hq : b * c * t < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp ht
  obtain ⟨hbij, hv⟩ := bijective_and_norm_newtonStep D hD hb.le hq hinv hx hc.le hLip
  have hsolve := fderiv_sub_newtonStep (x := x) hbij.2
  have hle : ‖x - newtonStep f x‖ ≤
      (1 / (1 - b * c * t)) * kantorovichMajorant a (b * c) t := by
    calc
      ‖x - newtonStep f x‖ ≤ (1 / (1 - b * c * t)) *
          ‖(D.symm : F →L[ℝ] E) ((fderiv ℝ f x) (x - newtonStep f x))‖ := hv _
      _ = (1 / (1 - b * c * t)) * ‖(D.symm : F →L[ℝ] E) (f x)‖ := by rw [hsolve]
      _ ≤ (1 / (1 - b * c * t)) * kantorovichMajorant a (b * c) t :=
        mul_le_mul_of_nonneg_left hg (by positivity)
  rw [norm_sub_rev] at hle
  refine hle.trans_eq ?_
  rw [kantorovichNewton_sub, div_eq_mul_inv, mul_comm]
  ring

omit [CompleteSpace E] in
private theorem norm_symm_newtonImage_le {b c δ : ℝ} (D : E ≃L[ℝ] F) (hc : 0 ≤ c)
    (hinv : ‖(D.symm : F →L[ℝ] E)‖ ≤ b) {x : E}
    (hbij : Function.Bijective (fderiv ℝ f x))
    (hTay : ‖f (newtonStep f x) - f x - (fderiv ℝ f x) (newtonStep f x - x)‖ ≤
      (c / 2) * ‖newtonStep f x - x‖ ^ 2)
    (hstep : ‖newtonStep f x - x‖ ≤ δ) :
    ‖(D.symm : F →L[ℝ] E) (f (newtonStep f x))‖ ≤ (b * c / 2) * δ ^ 2 := by
  set x' := newtonStep f x
  have hsolve := fderiv_sub_newtonStep (x := x) hbij.2
  have hA : (fderiv ℝ f x) (x' - x) = -f x := by rw [← neg_sub, map_neg, hsolve]
  have hrem : (D.symm : F →L[ℝ] E) (f x' - f x - (fderiv ℝ f x) (x' - x)) =
      (D.symm : F →L[ℝ] E) (f x') := by
    rw [map_sub, map_sub, hA, map_neg, sub_neg_eq_add, sub_add_cancel]
  have hsq : ‖x' - x‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hinv
  calc
    ‖(D.symm : F →L[ℝ] E) (f x')‖ =
        ‖(D.symm : F →L[ℝ] E) (f x' - f x - (fderiv ℝ f x) (x' - x))‖ := by rw [hrem]
    _ ≤ ‖(D.symm : F →L[ℝ] E)‖ * ‖f x' - f x - (fderiv ℝ f x) (x' - x)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ b * ((c / 2) * ‖x' - x‖ ^ 2) := mul_le_mul hinv hTay (norm_nonneg _) hb0
    _ = (b * c / 2) * ‖x' - x‖ ^ 2 := by ring
    _ ≤ (b * c / 2) * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem norm_symm_iterate_le (D : E ≃L[ℝ] F)
    (hD : HasFDerivAt f (D : E →L[ℝ] F) x₀) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsmall : a * b * c ≤ 1 / 2) (hinit : ‖D.symm (f x₀)‖ ≤ a)
    (hinv : ‖(D.symm : F →L[ℝ] E)‖ ≤ b)
    (hf : ∀ x ∈ Metric.ball x₀ (1 / (b * c)), DifferentiableAt ℝ f x)
    (hLip : ∀ x ∈ Metric.ball x₀ (1 / (b * c)), ∀ y ∈ Metric.ball x₀ (1 / (b * c)),
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) (n : ℕ) :
    ‖(newtonStep f)^[n] x₀ - x₀‖ ≤ kantorovichIter a (b * c) n ∧
      ‖(D.symm : F →L[ℝ] E) (f ((newtonStep f)^[n] x₀))‖ ≤
        kantorovichMajorant a (b * c) (kantorovichIter a (b * c) n) := by
  have hL : 0 < b * c := mul_pos hb hc
  have hsmallL : a * (b * c) ≤ 1 / 2 := by simpa [mul_assoc] using hsmall
  induction n with
  | zero =>
    refine ⟨by simp [Function.iterate_zero_apply, kantorovichIter_zero], ?_⟩
    simpa [kantorovichIter_zero, kantorovichMajorant_def] using hinit
  | succ n ih =>
    set x := (newtonStep f)^[n] x₀
    set t := kantorovichIter a (b * c) n
    set x' := newtonStep f x
    set t' := kantorovichNewton a (b * c) t
    have hiter : x' = (newtonStep f)^[n + 1] x₀ := by
      simp [x, x', Function.iterate_succ_apply']
    have ht' : t' = kantorovichIter a (b * c) (n + 1) := by simp [t, t']
    have htlt : t < 1 / (b * c) :=
      (kantorovichIter_lt_lower ha hL hsmallL n).2.1.trans_le (kantorovichLower_le_inv hL)
    have hxball : x ∈ Metric.ball x₀ (1 / (b * c)) :=
      mem_ball_iff_norm.mpr (lt_of_le_of_lt ih.1 htlt)
    have hstep := norm_newton_increment_le D hD hb hc hinv
      (hLip x hxball x₀ (Metric.mem_ball_self (div_pos one_pos hL))) htlt ih.1 ih.2
    have htri : ‖x' - x₀‖ ≤ t' := by
      calc
        ‖x' - x₀‖ ≤ ‖x' - x‖ + ‖x - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - x₀)
        _ ≤ (t' - t) + t := add_le_add hstep ih.1
        _ = t' := by ring
    have ht'lt : t' < 1 / (b * c) := by
      have hden : 0 < 2 * (1 / (b * c) - t) := by
        have : 0 < 1 / (b * c) - t := sub_pos.mpr htlt
        positivity
      have hpos : 0 < kantorovichLower a (b * c) - t' := by
        rw [kantorovichNewton_lower_sub hL hsmallL htlt]
        exact div_pos (sq_pos_of_pos
          (sub_pos.mpr (kantorovichIter_lt_lower ha hL hsmallL n).2.1)) hden
      exact (sub_pos.mp hpos).trans_le (kantorovichLower_le_inv hL)
    have hx'ball : x' ∈ Metric.ball x₀ (1 / (b * c)) :=
      mem_ball_iff_norm.mpr (htri.trans_lt ht'lt)
    have hLipx := hLip x hxball x₀ (Metric.mem_ball_self (div_pos one_pos hL))
    have hq : (b * c) * t < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp htlt
    have hbij := (bijective_and_norm_newtonStep D hD hb.le hq hinv ih.1 hc.le hLipx).1
    have hg' := norm_symm_newtonImage_le D hc.le hinv hbij
      (norm_sub_taylor_ball hxball hx'ball hf hLip) hstep
    have hψ : kantorovichMajorant a (b * c) t' = (b * c / 2) * (t' - t) ^ 2 := by
      simpa [t'] using kantorovichMajorant_newton (a := a) (L := b * c) (t := t) hq.ne
    refine ⟨by simpa [hiter, ht'] using htri, ?_⟩
    calc
      ‖(D.symm : F →L[ℝ] E) (f ((newtonStep f)^[n + 1] x₀))‖ =
          ‖(D.symm : F →L[ℝ] E) (f x')‖ := by rw [hiter]
      _ ≤ (b * c / 2) * (t' - t) ^ 2 := hg'
      _ = kantorovichMajorant a (b * c) (kantorovichIter a (b * c) (n + 1)) := by
        rw [← ht', hψ]

end KantorovichBanach

/-- **Gap 8.6.** The Newton--Kantorovich majorant gives a root and a quantitative
iteration bound. Continuity holds on the closed majorant ball, including in the critical case. -/
theorem exists_newtonKantorovich_root [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x₀ : E} (D : E ≃L[ℝ] F)
    (hD : HasFDerivAt f (D : E →L[ℝ] F) x₀) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsmall : a * b * c ≤ 1 / 2)
    (hinit : ‖D.symm (f x₀)‖ ≤ a) (hinv : ‖(D.symm : F →L[ℝ] E)‖ ≤ b)
    (hf : ∀ x ∈ Metric.ball x₀ (1 / (b * c)), DifferentiableAt ℝ f x)
    (hcont : ContinuousOn f
      (Metric.closedBall x₀ ((1 - Real.sqrt (1 - 2 * a * b * c)) / (b * c))))
    (hLip : ∀ x ∈ Metric.ball x₀ (1 / (b * c)),
      ∀ y ∈ Metric.ball x₀ (1 / (b * c)), ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) :
    let r := 1 / (b * c)
    let r₀ := (1 - Real.sqrt (1 - 2 * a * b * c)) * r
    let r₁ := (1 + Real.sqrt (1 - 2 * a * b * c)) * r
    (∀ y ∈ Metric.ball x₀ r, Function.Bijective (fderiv ℝ f y)) ∧
    ∃ z ∈ Metric.closedBall x₀ r₀, f z = 0 ∧
      (∀ k : ℕ, let x := (newtonStep f)^[k] x₀
        x ∈ Metric.ball x₀ r₀ ∧ ‖x - z‖ ≤ r / 2 ^ k * (r₀ / r) ^ (2 ^ k)) ∧
      Tendsto (fun k : ℕ ↦ (newtonStep f)^[k] x₀) atTop (nhds z) ∧
      (a * b * c = 1 / 2 → ∀ y ∈ Metric.closedBall x₀ r, f y = 0 → y = z) ∧
      (a * b * c < 1 / 2 →
        (∀ x ∈ Metric.ball x₀ r₁, DifferentiableAt ℝ f x) →
        (∀ x ∈ Metric.ball x₀ r₁, ∀ y ∈ Metric.ball x₀ r₁,
          ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) →
        ∀ y ∈ Metric.ball x₀ r₁, f y = 0 → y = z) := by
  sorry

/-- The Newton correction varies continuously near a point with an invertible derivative. -/
private theorem continuousAt_newtonCorrection {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : H → H} {z : H}
    (hf : ContDiff ℝ 1 f) (hz : Function.Bijective (fderiv ℝ f z)) :
    ContinuousAt (fun y ↦ Function.invFun (fderiv ℝ f y) (f y)) z := by
  let A := fderiv ℝ f
  have hA : ContinuousAt A z := (hf.continuous_fderiv (by norm_num)).continuousAt
  have hU : IsUnit (A z) := ContinuousLinearMap.isUnit_iff_bijective.mpr hz
  have hInv := NormedRing.inverse_continuousAt hU.unit
  rw [hU.unit_spec] at hInv
  have hcont := (hInv.comp hA).clm_apply (hf.continuous.continuousAt (x := z))
  apply hcont.congr
  filter_upwards [hA.tendsto (Units.isOpen.eventually_mem hU)] with y hy
  obtain ⟨u, hu⟩ := hy
  have hbij : Function.Bijective (A y) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (hu ▸ u.isUnit)
  apply hbij.injective
  rw [Function.rightInverse_invFun hbij.surjective]
  change A y (Ring.inverse (A y) (f y)) = f y
  rw [← hu, Ring.inverse_unit, ← mul_apply_eq_comp, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_apply_eq_self]

/-- A sufficiently short dyadic step along the Newton direction strictly passes the
squared-residual Armijo test at a point with nonzero residual. -/
private theorem exists_dyadic_armijo_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → H} {z d : H} {σ : ℝ}
    (hf : DifferentiableAt ℝ f z) (hd : fderiv ℝ f z d = f z)
    (hz : f z ≠ 0) (hσ : σ < 1) :
    ∃ j : ℕ, ‖f (z - ((2 : ℝ)⁻¹ ^ j) • d)‖ ^ 2 <
      (1 - σ * (2 : ℝ)⁻¹ ^ j) * ‖f z‖ ^ 2 := by
  let g (t : ℝ) := ‖f (z - t • d)‖ ^ 2 - (1 - σ * t) * ‖f z‖ ^ 2
  have hline : HasDerivAt (fun t : ℝ ↦ z - t • d) (-d) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_sub z
  have hfun : HasDerivAt (fun t : ℝ ↦ f (z - t • d)) (-f z) 0 := by
    change HasDerivAt (f ∘ fun t : ℝ ↦ z - t • d) (-f z) 0
    simpa only [zero_smul, sub_zero, map_neg, hd] using
      (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp : z = z - (0 : ℝ) • d))
  have htest : HasDerivAt (fun t : ℝ ↦ (1 - σ * t) * ‖f z‖ ^ 2) (-σ * ‖f z‖ ^ 2) 0 := by
    simpa only [zero_sub, id_eq, mul_one, Pi.sub_apply] using
      ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul σ)).mul_const (‖f z‖ ^ 2)
  have hderiv : HasDerivAt g ((σ - 2) * ‖f z‖ ^ 2) 0 := by
    convert hfun.norm_sq.sub htest using 1
    simp only [zero_smul, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hneg : (σ - 2) * ‖f z‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hlim :
      Tendsto (slope g 0) (nhdsWithin 0 (Ioi 0)) (nhds ((σ - 2) * ‖f z‖ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE _)
  have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun j ↦ by exact pow_pos (by norm_num) j⟩
  obtain ⟨j, hj⟩ := ((hlim.comp hpow).eventually_lt_const hneg).exists
  change slope g 0 ((2 : ℝ)⁻¹ ^ j) < 0 at hj
  have hg₀ : g 0 = 0 := by simp [g]
  rw [slope_def_field, hg₀, sub_zero, sub_zero] at hj
  exact ⟨j, sub_neg.mp (neg_of_div_neg_left hj (pow_nonneg (by norm_num) j))⟩

/-- **Gap 8.8.** Any damped Newton sequence with Armijo backtracking on the squared
residual has only zeros as cluster points under the compact-level-set hypotheses. -/
theorem eq_zero_of_mapClusterPt_dampedNewton {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hf : ContDiff ℝ 1 f)
    (hK : IsCompact {y | ‖f y‖ ≤ ‖f (x 0)‖})
    (hD : ∀ y, ‖f y‖ ≤ ‖f (x 0)‖ → Function.Bijective (fderiv ℝ f y))
    (hstep : ∀ k, ∃ j : ℕ,
      let d := Function.invFun (fderiv ℝ f (x k)) (f (x k))
      let y := fun i : ℕ ↦ x k - ((2 : ℝ)⁻¹ ^ i) • d
      x (k + 1) = y j ∧
        ‖f (y j)‖ ^ 2 ≤ (1 - σ * (2 : ℝ)⁻¹ ^ j) * ‖f (x k)‖ ^ 2 ∧
        ∀ i < j, (1 - σ * (2 : ℝ)⁻¹ ^ i) * ‖f (x k)‖ ^ 2 < ‖f (y i)‖ ^ 2)
    (hz : MapClusterPt z atTop x) : f z = 0 := by
  let r (y : EuclideanSpace ℝ (Fin n)) := ‖f y‖ ^ 2
  let d (y : EuclideanSpace ℝ (Fin n)) := Function.invFun (fderiv ℝ f y) (f y)
  let t (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j
  let trial (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) := y - t j • d y
  have ht (j : ℕ) : 0 < t j := pow_pos (by norm_num) _
  have hr (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ r y := sq_nonneg _
  have hm : Antitone (fun j ↦ r (x j)) := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨j, he, hdec, _⟩ := hstep k
    have hbound : r (x (k + 1)) ≤ (1 - σ * t j) * r (x k) := by
      rw [he]
      exact hdec
    nlinarith only [hbound, mul_nonneg (mul_nonneg hσ.le (ht j).le) (hr (x k))]
  have hx (k : ℕ) : x k ∈ {y | ‖f y‖ ≤ ‖f (x 0)‖} :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm (Nat.zero_le k))
  have hzD := hD z (hK.isClosed.mem_of_mapClusterPt hz (Eventually.of_forall hx))
  by_contra hz₀
  have hd := Function.rightInverse_invFun hzD.surjective (f z)
  obtain ⟨j, hj⟩ := exists_dyadic_armijo_lt
    (hf.differentiable (by norm_num) z) hd hz₀ hσ'
  have hR : Continuous r := hf.continuous.norm.pow _
  have htrial : ContinuousAt (trial j) z := by
    exact continuousAt_id.sub ((continuousAt_newtonCorrection hf hzD).const_smul (t j))
  have hpert : ∀ᶠ y in nhds z, r (trial j y) < (1 - σ * t j) * r y :=
    ((hR.continuousAt.comp htrial).tendsto.eventually_lt
      (continuousAt_const.mul hR.continuousAt).tendsto hj)
  have hrz : 0 < r z := sq_pos_of_pos (norm_pos_iff.mpr hz₀)
  have hrpos := hR.continuousAt.tendsto.eventually_const_lt (half_lt_self hrz)
  have hfreq := hz.frequently (hpert.and hrpos)
  have hlim := tendsto_atTop_ciInf hm
    (show BddBelow (range fun k ↦ r (x k)) from ⟨0, by rintro - ⟨k, rfl⟩; exact hr _⟩)
  have hdrop := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hdrop
  have hsmall := hdrop.eventually_lt_const (show 0 < σ * t j * (r z / 2) by positivity)
  obtain ⟨k, ⟨ha, hp⟩, hs⟩ := (hfreq.and_eventually hsmall).exists
  obtain ⟨i, he, hdec, hfirst⟩ := hstep k
  have hij : i ≤ j := by
    by_contra! h
    exact (not_lt_of_ge (hfirst j h).le) ha
  have hti : t j ≤ t i :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)
  have hb : r (x (k + 1)) ≤ (1 - σ * t i) * r (x k) := by
    rw [he]
    exact hdec
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hti hσ.le) (hr (x k))
  have hmul' := mul_le_mul_of_nonneg_left hp.le (mul_nonneg hσ.le (ht j).le)
  change r (x k) - r (x (k + 1)) < σ * t j * (r z / 2) at hs
  nlinarith only [hmul, hmul', hb, hs]

/-- The norm of one inexact Newton iterate is controlled by its linear solve error and
the error of the tangent model. -/
private theorem norm_add_sub_le_of_inexactNewton {f : E → E} {y z p : E}
    (D : E →L[ℝ] E) {C K ε η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hmodel : ‖f y - D (y - z)‖ ≤ ε * ‖y - z‖)
    (hclose : ‖fderiv ℝ f y - D‖ ≤ ε)
    (hinv : ∀ v, ‖v‖ ≤ (2 * C) * ‖fderiv ℝ f y v‖)
    (hK : ‖D‖ + ε ≤ K) (hsolve : ‖f y + fderiv ℝ f y p‖ ≤ η * ‖f y‖) :
    ‖y + p - z‖ ≤ (2 * C * (η * K + 2 * ε)) * ‖y - z‖ := by
  let d := y - z
  let A := fderiv ℝ f y
  let u := f y - D d
  let v := (D - A) d
  let w := f y + A p
  have hnorm : ‖f y‖ ≤ K * ‖d‖ := calc
    _ = ‖u + D d‖ := by rw [sub_add_cancel]
    _ ≤ ‖u‖ + ‖D d‖ := norm_add_le _ _
    _ ≤ ε * ‖d‖ + ‖D‖ * ‖d‖ := add_le_add hmodel (D.le_opNorm _)
    _ ≤ K * ‖d‖ := by
      rw [← add_mul, add_comm ε]
      exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hv : ‖v‖ ≤ ε * ‖d‖ :=
    ((D - A).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev]) (norm_nonneg _))
  have he : A (y + p - z) = w - u - v := by
    simp only [w, u, v, d, map_add, map_sub, sub_apply]
    abel
  have hw : ‖w‖ ≤ η * (K * ‖d‖) := hsolve.trans (mul_le_mul_of_nonneg_left hnorm hη)
  have hbound : ‖A (y + p - z)‖ ≤ (η * K + 2 * ε) * ‖d‖ := calc
    _ = ‖w - u - v‖ := by rw [he]
    _ ≤ (‖w‖ + ‖u‖) + ‖v‖ := (norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (η * (K * ‖d‖) + ε * ‖d‖) + ε * ‖d‖ := add_le_add (add_le_add hw hmodel) hv
    _ = _ := by ring
  exact ((hinv _).trans (mul_le_mul_of_nonneg_left hbound (by positivity))).trans_eq
    (by ring)

/-- **Gap 8.9.** Inexact Newton iterates close to a nondegenerate zero converge with
a uniform linear factor when their forcing terms are sufficiently small. The map is `C¹` on a
neighbourhood of the zero. -/
theorem exists_inexactNewton_linear_bound [CompleteSpace E] {f : E → E} {z : E}
    (hf : ContDiffAt ℝ 1 f z)
    (hz : f z = 0) (hD : Function.Bijective (fderiv ℝ f z)) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ q ∈ Ioo (0 : ℝ) 1,
      ∀ x p : ℕ → E, x 0 ∈ Metric.ball z δ →
      (∀ k, x (k + 1) = x k + p k ∧
        ‖f (x k) + fderiv ℝ f (x k) (p k)‖ ≤ η * ‖f (x k)‖) →
      ∀ k, ‖x (k + 1) - z‖ ≤ q * ‖x k - z‖ := by
  let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hD' : (D : E →L[ℝ] E) = fderiv ℝ f z := ContinuousLinearEquiv.coe_ofBijective ..
  let C := ‖(D.symm : E →L[ℝ] E)‖ + 1
  let ε := 1 / (8 * C)
  let K := ‖(D : E →L[ℝ] E)‖ + 1
  let η := ε / K
  have hC : 0 < C := by dsimp only [C]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hη : 0 < η := div_pos hε hK
  have hscale : C * ε = 1 / 8 := by dsimp only [ε]; field_simp
  have hηK : η * K = ε := div_mul_cancel₀ _ hK.ne'
  have hε₁ : ε ≤ 1 := by
    have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [norm_nonneg (D.symm : E →L[ℝ] E)]
    apply (div_le_iff₀ (mul_pos (by norm_num) hC)).mpr
    linarith only [hC₁]
  have hdiff : HasFDerivAt f (D : E →L[ℝ] E) z := hD' ▸
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hmodel : ∀ᶠ y in nhds z, ‖f y - (D : E →L[ℝ] E) (y - z)‖ ≤ ε * ‖y - z‖ := by
    simpa only [hz, sub_zero] using hdiff.isLittleO.bound hε
  have ht : Tendsto (fun y ↦ ‖fderiv ℝ f y - (D : E →L[ℝ] E)‖) (nhds z) (nhds 0) := by
    rw [hD']
    simpa only [sub_self, norm_zero] using
      ((hf.continuousAt_fderiv (by norm_num)).tendsto.sub
        (tendsto_const_nhds (x := fderiv ℝ f z))).norm
  have hclose := ((tendsto_order.1 ht).2 _ hε).mono fun _ h ↦ h.le
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hmodel.and hclose)
  refine ⟨δ, hδ, η, hη, 3 / 4, by norm_num, fun x p hx hstep ↦ ?_⟩
  have hlocal (j : ℕ) (hj : x j ∈ Metric.ball z δ) :
      ‖x (j + 1) - z‖ ≤ (3 / 4) * ‖x j - z‖ := by
    obtain ⟨hm, hd⟩ := hb (x j) hj
    have hc : ‖(D.symm : E →L[ℝ] E)‖ ≤ C := le_add_of_nonneg_right zero_le_one
    have hp : C * ‖fderiv ℝ f (x j) - (D : E →L[ℝ] E)‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hd hC.le).trans (by rw [hscale]; norm_num)
    have hinv := (bijective_and_norm_le_of_inverse_perturbation D (fderiv ℝ f (x j))
      hc (by norm_num) hp).2
    rw [(hstep j).1]
    refine (norm_add_sub_le_of_inexactNewton (D : E →L[ℝ] E) hC.le hη.le hm hd
      (by convert hinv using 2; ring) (add_le_add le_rfl hε₁) (hstep j).2).trans_eq ?_
    rw [hηK]
    linear_combination (6 * ‖x j - z‖) * hscale
  have hstay (j : ℕ) : x j ∈ Metric.ball z δ := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [mem_ball_iff_norm]
      exact ((hlocal j ih).trans (by linarith only [norm_nonneg (x j - z)])).trans_lt
        (mem_ball_iff_norm.mp ih)
  exact fun j ↦ hlocal j (hstay j)

end Newton

/-- **Gap 8.11.** The local Gauss--Newton error follows from the scaled Jacobian
variation bound and the small stationary-residual term. -/
theorem norm_gaussNewtonStep_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x z : E} (P : F →L[ℝ] E) {ω κ : ℝ}
    (hf : Differentiable ℝ f) (hP : ∀ v, P (fderiv ℝ f x v) = v)
    (hres : ‖P (f z)‖ ≤ κ * ‖x - z‖)
    (hvar : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖P ((fderiv ℝ f (x + s • (z - x)) - fderiv ℝ f x) (z - x))‖ ≤
        s * ω * ‖z - x‖ ^ 2) :
    ‖x - P (f x) - z‖ ≤ (ω / 2) * ‖x - z‖ ^ 2 + κ * ‖x - z‖ := by
  let d := z - x
  let e := fun t : ℝ ↦ P (f (x + t • d) - f x - t • fderiv ℝ f x d)
  have hde (t : ℝ) : HasDerivAt e
      (P ((fderiv ℝ f (x + t • d) - fderiv ℝ f x) d)) t := by
    have h := HasFDerivAt.hasDerivAt_comp_add_smul (hf (x + t • d)).hasFDerivAt
    simpa only [e, sub_apply, one_smul, Function.comp_def, Pi.sub_apply, id_eq] using
      P.hasFDerivAt.comp_hasDerivAt t
        ((h.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (fderiv ℝ f x d)))
  have hnorm : ‖e 1 - e 0‖ ≤ (ω * ‖d‖ ^ 2) / 2 :=
    norm_sub_endpoints_le_half (fun t _ ↦ hde t) (fun t ht ↦ by
      simpa only [mul_assoc, mul_comm t] using hvar t ht)
  have heq : e 1 - e 0 = (x - P (f x) - z) + P (f z) := by
    simp only [e, d, one_smul, zero_smul, add_sub_cancel, add_zero, sub_self, sub_zero,
      map_zero, map_sub, hP]
    abel
  rw [heq] at hnorm
  have hsplit : x - P (f x) - z =
      ((x - P (f x) - z) + P (f z)) + (-P (f z)) := by abel
  calc
    _ ≤ ‖(x - P (f x) - z) + P (f z)‖ + ‖P (f z)‖ := by
      conv_lhs => rw [hsplit]
      simpa only [norm_neg] using norm_add_le ((x - P (f x) - z) + P (f z)) (-P (f z))
    _ ≤ (ω * ‖d‖ ^ 2) / 2 + κ * ‖x - z‖ := add_le_add hnorm hres
    _ = _ := by rw [norm_sub_rev z x]; ring

/-- **Gap 8.13.** The tangent predictor has a quadratic error with the half-curvature
constant. -/
theorem norm_sub_tangentPredictor_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {r C t : ℝ} (hf : ContDiff ℝ 2 f) (ht : |t| ≤ r)
    (hC : ∀ s ∈ Icc (-r) r, ‖iteratedDeriv 2 f s‖ ≤ C) :
    ‖f t - (f 0 + t • deriv f 0)‖ ≤ C / 2 * |t| ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
  have hdd (y : ℝ) : deriv (deriv f) y = iteratedDeriv 2 f y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0 : (0 : ℝ) ∈ Icc (-r) r := by
    have hr := (abs_nonneg t).trans ht
    exact ⟨neg_nonpos_of_nonneg hr, hr⟩
  let e := fun s : ℝ ↦ f (s * t) - f 0 - (s * t) • deriv f 0
  have hde (s : ℝ) : HasDerivAt e (t • (deriv f (s * t) - deriv f 0)) s := by
    have hp : HasDerivAt (fun u : ℝ ↦ u * t) t s := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const t
    simpa only [e, smul_sub, Function.comp_def] using
      (((hfd (s * t)).hasDerivAt.scomp s hp).sub_const (f 0)).fun_sub
        (hp.smul_const (deriv f 0))
  have hn : ‖e 1 - e 0‖ ≤ (C * |t| ^ 2) / 2 := by
    apply norm_sub_endpoints_le_half (fun s _ ↦ hde s)
    intro s hs
    have hsabs : |s| = s := abs_of_nonneg hs.1
    have htmem : s * t ∈ Icc (-r) r := abs_le.mp <| calc
      |s * t| = s * |t| := by rw [abs_mul, hsabs]
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
      _ ≤ r := by simpa only [one_mul] using ht
    have hsub := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hg y) (fun y hy ↦ by rw [hdd]; exact hC y hy) h0 htmem
    rw [sub_zero, Real.norm_eq_abs, abs_mul, hsabs] at hsub
    calc
      _ = |t| * ‖deriv f (s * t) - deriv f 0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * (C * (s * |t|)) := mul_le_mul_of_nonneg_left hsub (abs_nonneg t)
      _ = _ := by ring
  simp only [e, one_mul, zero_mul, sub_self, zero_smul, sub_zero] at hn
  rw [sub_sub] at hn
  linarith only [hn]

/-- One scalar instruction of an arithmetic program over a field `𝕜`. Register indices of type
`ι` appear as operands. -/
inductive ScalarInstruction (𝕜 : Type*) (ι : Type*)
  /-- A constant. -/
  | constant (x : 𝕜)
  /-- The sum of two registers. -/
  | add (left right : ι)
  /-- The product of two registers. -/
  | mul (left right : ι)
  /-- A unary primitive applied to one register. -/
  | unary (f : 𝕜 → 𝕜) (input : ι)

namespace ScalarInstruction

variable {𝕜 : Type*} {ι : Type*}

/-- Primal and reverse work of one instruction in the unit-cost scalar arithmetic model, as
counted for `adjointStep`: an addition costs two additions, a product two multiplications and
two additions, and a unary primitive one derivative evaluation, one multiplication and one
addition. -/
def reverseWork : ScalarInstruction 𝕜 ι → ℕ × ℕ
  | .constant _ => (0, 0)
  | .add _ _ => (1, 2)
  | .mul _ _ => (1, 4)
  | .unary _ _ => (1, 3)

/-- A constant costs no work. -/
@[simp] theorem reverseWork_constant (a : 𝕜) :
    (constant a : ScalarInstruction 𝕜 ι).reverseWork = (0, 0) := by
  unfold reverseWork
  rfl

/-- The work of an addition. -/
@[simp] theorem reverseWork_add (i j : ι) :
    (add i j : ScalarInstruction 𝕜 ι).reverseWork = (1, 2) := by
  unfold reverseWork
  rfl

/-- The work of a product. -/
@[simp] theorem reverseWork_mul (i j : ι) :
    (mul i j : ScalarInstruction 𝕜 ι).reverseWork = (1, 4) := by
  unfold reverseWork
  rfl

/-- The work of a unary primitive. -/
@[simp] theorem reverseWork_unary (f : 𝕜 → 𝕜) (i : ι) :
    (unary f i : ScalarInstruction 𝕜 ι).reverseWork = (1, 3) := by
  unfold reverseWork
  rfl

/-- **Gap 8.15.** In the unit-cost model `reverseWork`, the reverse sweep of a program costs
at most four times the primal operation count, in addition to the primal pass. This is a
property of the cost table; it does not count the operations of `reverseProgram` itself. -/
theorem sum_reverseWork_le (program : List (ScalarInstruction 𝕜 ι)) :
    (program.map fun a ↦ a.reverseWork.2).sum ≤ 4 * (program.map fun a ↦ a.reverseWork.1).sum := by
  induction program with
  | nil => simp
  | cons a rest ih =>
    cases a <;> simp_all [reverseWork, Nat.mul_add] <;> omega

variable [NontriviallyNormedField 𝕜]

/-- Evaluate an instruction using the current register state. -/
def eval (x : ι → 𝕜) : ScalarInstruction 𝕜 ι → 𝕜
  | .constant a => a
  | .add i j => x i + x j
  | .mul i j => x i * x j
  | .unary f i => f (x i)

/-- A constant instruction evaluates to its constant. -/
@[simp] theorem eval_constant (x : ι → 𝕜) (a : 𝕜) :
    (constant a : ScalarInstruction 𝕜 ι).eval x = a := by
  unfold eval
  rfl

/-- An addition instruction adds its two registers. -/
@[simp] theorem eval_add (x : ι → 𝕜) (i j : ι) :
    (add i j : ScalarInstruction 𝕜 ι).eval x = x i + x j := by
  unfold eval
  rfl

/-- A multiplication instruction multiplies its two registers. -/
@[simp] theorem eval_mul (x : ι → 𝕜) (i j : ι) :
    (mul i j : ScalarInstruction 𝕜 ι).eval x = x i * x j := by
  unfold eval
  rfl

/-- A unary instruction applies its primitive to its register. -/
@[simp] theorem eval_unary (x : ι → 𝕜) (f : 𝕜 → 𝕜) (i : ι) :
    (unary f i : ScalarInstruction 𝕜 ι).eval x = f (x i) := by
  unfold eval
  rfl

/-- Propagate a tangent through one instruction. -/
def tangent (x dx : ι → 𝕜) : ScalarInstruction 𝕜 ι → 𝕜
  | .constant _ => 0
  | .add i j => dx i + dx j
  | .mul i j => dx i * x j + x i * dx j
  | .unary f i => deriv f (x i) * dx i

/-- A constant instruction has zero tangent. -/
@[simp] theorem tangent_constant (x dx : ι → 𝕜) (a : 𝕜) :
    (constant a : ScalarInstruction 𝕜 ι).tangent x dx = 0 := by
  unfold tangent
  rfl

/-- The tangent of an addition is the sum of the tangents. -/
@[simp] theorem tangent_add (x dx : ι → 𝕜) (i j : ι) :
    (add i j : ScalarInstruction 𝕜 ι).tangent x dx = dx i + dx j := by
  unfold tangent
  rfl

/-- The tangent of a product follows the Leibniz rule. -/
@[simp] theorem tangent_mul (x dx : ι → 𝕜) (i j : ι) :
    (mul i j : ScalarInstruction 𝕜 ι).tangent x dx = dx i * x j + x i * dx j := by
  unfold tangent
  rfl

/-- The tangent of a unary primitive follows the chain rule. -/
@[simp] theorem tangent_unary (x dx : ι → 𝕜) (f : 𝕜 → 𝕜) (i : ι) :
    (unary f i : ScalarInstruction 𝕜 ι).tangent x dx = deriv f (x i) * dx i := by
  unfold tangent
  rfl

/-- The unary operations have differentiable primitives. -/
def DifferentiablePrimitive : ScalarInstruction 𝕜 ι → Prop
  | .unary f _ => Differentiable 𝕜 f
  | _ => True

/-- The defining property of `DifferentiablePrimitive`: only unary primitives are
constrained. -/
theorem differentiablePrimitive_iff (a : ScalarInstruction 𝕜 ι) :
    a.DifferentiablePrimitive ↔ ∀ f i, a = unary f i → Differentiable 𝕜 f := by
  cases a <;> simp [DifferentiablePrimitive]

/-- The tangent of a scalar instruction as a continuous linear map of register increments. -/
def tangentMap (x : ι → 𝕜) : ScalarInstruction 𝕜 ι → (ι → 𝕜) →L[𝕜] 𝕜
  | .constant _ => 0
  | .add i j => ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i +
    ContinuousLinearMap.proj j
  | .mul i j => x j • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i +
    x i • ContinuousLinearMap.proj j
  | .unary f i => deriv f (x i) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i

/-- The continuous linear tangent map applies the instruction's tangent rule. -/
theorem tangentMap_apply (a : ScalarInstruction 𝕜 ι) (x dx : ι → 𝕜) :
    a.tangentMap x dx = a.tangent x dx := by
  cases a <;> simp [tangentMap, tangent, mul_comm]

/-- Differentiating the scalar evaluation gives the instruction's tangent map. -/
theorem hasFDerivAt_eval [Fintype ι] (a : ScalarInstruction 𝕜 ι)
    (ha : a.DifferentiablePrimitive) (x : ι → 𝕜) :
    HasFDerivAt (fun v ↦ a.eval v) (a.tangentMap x) x := by
  cases a with
  | constant c => simpa only [eval, tangentMap] using hasFDerivAt_const (𝕜 := 𝕜) c x
  | add i j => exact (hasFDerivAt_apply (𝕜 := 𝕜) i x).add (hasFDerivAt_apply j x)
  | mul i j =>
    simpa only [eval, tangentMap, add_comm] using
      (hasFDerivAt_apply (𝕜 := 𝕜) i x).fun_mul (hasFDerivAt_apply j x)
  | unary f i =>
    exact ((ha (x i)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply i x))

section Program

variable [DecidableEq ι]

/-- One register write: the instruction `a.2` stores its value in register `a.1`. -/
def evalStep (x : ι → 𝕜) (a : ι × ScalarInstruction 𝕜 ι) : ι → 𝕜 :=
  Function.update x a.1 (a.2.eval x)

/-- The defining formula for one register write. -/
theorem evalStep_def (x : ι → 𝕜) (a : ι × ScalarInstruction 𝕜 ι) :
    evalStep x a = Function.update x a.1 (a.2.eval x) := by
  unfold evalStep
  rfl

/-- The run of an ordered register program; registers may be overwritten. -/
def evalProgram (program : List (ι × ScalarInstruction 𝕜 ι)) (x : ι → 𝕜) : ι → 𝕜 :=
  program.foldl evalStep x

/-- The empty program is the identity. -/
@[simp] theorem evalProgram_nil (x : ι → 𝕜) : evalProgram [] x = x := by
  unfold evalProgram
  rfl

/-- A program runs its first instruction, then the rest. -/
@[simp] theorem evalProgram_cons (a : ι × ScalarInstruction 𝕜 ι)
    (program : List (ι × ScalarInstruction 𝕜 ι)) (x : ι → 𝕜) :
    evalProgram (a :: program) x = evalProgram program (evalStep x a) := by
  unfold evalProgram
  rfl

/-- The forward (tangent) sweep: each register write also updates the tangent register. -/
def forwardProgram : List (ι × ScalarInstruction 𝕜 ι) → (ι → 𝕜) → (ι → 𝕜) → ι → 𝕜
  | [], _, dx => dx
  | a :: rest, x, dx =>
    forwardProgram rest (evalStep x a) (Function.update dx a.1 (a.2.tangent x dx))

/-- The forward sweep of the empty program returns the input tangent. -/
@[simp] theorem forwardProgram_nil (x dx : ι → 𝕜) : forwardProgram [] x dx = dx := by
  rw [forwardProgram]

/-- The forward sweep processes the first instruction, then the rest. -/
@[simp] theorem forwardProgram_cons (a : ι × ScalarInstruction 𝕜 ι)
    (program : List (ι × ScalarInstruction 𝕜 ι)) (x dx : ι → 𝕜) :
    forwardProgram (a :: program) x dx =
      forwardProgram program (evalStep x a) (Function.update dx a.1 (a.2.tangent x dx)) := by
  rw [forwardProgram]

/-- Pullback of an adjoint vector `c` through one register write at state `x`: the written
register is cleared and its adjoint is distributed through the instruction's partial
derivatives. -/
def adjointStep (a : ι × ScalarInstruction 𝕜 ι) (x c : ι → 𝕜) : ι → 𝕜 :=
  fun j ↦ (if j = a.1 then 0 else c j) + c a.1 * a.2.tangent x (Pi.single j 1)

/-- The entries of the pulled-back adjoint. -/
theorem adjointStep_apply (a : ι × ScalarInstruction 𝕜 ι) (x c : ι → 𝕜) (j : ι) :
    adjointStep a x c j = (if j = a.1 then 0 else c j) + c a.1 * a.2.tangent x (Pi.single j 1) := by
  unfold adjointStep
  rfl

/-- The reverse (adjoint) sweep: the seed is pulled back through the last instruction first,
at the register states of the forward run. -/
def reverseProgram : List (ι × ScalarInstruction 𝕜 ι) → (ι → 𝕜) → (ι → 𝕜) → ι → 𝕜
  | [], _, c => c
  | a :: rest, x, c => adjointStep a x (reverseProgram rest (evalStep x a) c)

/-- The reverse sweep of the empty program returns the seed. -/
@[simp] theorem reverseProgram_nil (x c : ι → 𝕜) : reverseProgram [] x c = c := by
  rw [reverseProgram]

/-- The reverse sweep pulls back through the rest of the program, then the first
instruction. -/
@[simp] theorem reverseProgram_cons (a : ι × ScalarInstruction 𝕜 ι)
    (program : List (ι × ScalarInstruction 𝕜 ι)) (x c : ι → 𝕜) :
    reverseProgram (a :: program) x c =
      adjointStep a x (reverseProgram program (evalStep x a) c) := by
  rw [reverseProgram]

/-- The tangent map for an instruction writing to one register. -/
def updateTangentMap (a : ι × ScalarInstruction 𝕜 ι) (x : ι → 𝕜) :
    (ι → 𝕜) →L[𝕜] (ι → 𝕜) :=
  ContinuousLinearMap.pi (Function.update ContinuousLinearMap.proj a.1 (a.2.tangentMap x))

/-- The derivative of a single register write updates the same coordinate of the tangent. -/
theorem updateTangentMap_apply (a : ι × ScalarInstruction 𝕜 ι) (x dx : ι → 𝕜) :
    updateTangentMap a x dx = Function.update dx a.1 (a.2.tangent x dx) := by
  funext i
  simp only [updateTangentMap, ContinuousLinearMap.pi_apply]
  by_cases hi : i = a.1
  · subst i
    simp only [Function.update_self, tangentMap_apply]
  · simp only [Function.update_of_ne hi, ContinuousLinearMap.proj_apply]

/-- The derivative of a register write retains all untouched register coordinates. -/
theorem hasFDerivAt_evalStep [Fintype ι] (a : ι × ScalarInstruction 𝕜 ι)
    (ha : a.2.DifferentiablePrimitive) (x : ι → 𝕜) :
    HasFDerivAt (evalStep · a) (updateTangentMap a x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = a.1
  · subst i
    simpa only [evalStep, Function.update_self] using a.2.hasFDerivAt_eval ha x
  · simpa only [evalStep, Function.update_of_ne hi] using hasFDerivAt_apply i x

/-- A program of instructions with differentiable primitives is differentiable. -/
theorem differentiable_evalProgram [Fintype ι] (program : List (ι × ScalarInstruction 𝕜 ι))
    (h : ∀ a ∈ program, a.2.DifferentiablePrimitive) :
    Differentiable 𝕜 (evalProgram program) := by
  induction program with
  | nil => exact differentiable_id
  | cons a rest ih =>
    intro v
    exact (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) _).comp v
      (hasFDerivAt_evalStep a (h a List.mem_cons_self) v).differentiableAt

/-- **Gap 8.14.** Forward propagation through an ordered register program computes the
Fréchet derivative applied to the input tangent. Overwriting is allowed here. -/
theorem fderiv_evalProgram_apply [Fintype ι] (program : List (ι × ScalarInstruction 𝕜 ι))
    (h : ∀ a ∈ program, a.2.DifferentiablePrimitive) (x dx : ι → 𝕜) :
    fderiv 𝕜 (evalProgram program) x dx = forwardProgram program x dx := by
  induction program generalizing x dx with
  | nil => exact congrFun (congrArg DFunLike.coe (fderiv_id (𝕜 := 𝕜) (x := x))) dx
  | cons a rest ih =>
    have hrest : ∀ b ∈ rest, (b : ι × ScalarInstruction 𝕜 ι).2.DifferentiablePrimitive :=
      fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    have hcomp := ((differentiable_evalProgram rest hrest) (evalStep x a)).hasFDerivAt.comp x
      (hasFDerivAt_evalStep a (h a List.mem_cons_self) x)
    have heq := congrFun (congrArg DFunLike.coe hcomp.fderiv) dx
    rw [ContinuousLinearMap.comp_apply, updateTangentMap_apply] at heq
    exact heq.trans (ih hrest (evalStep x a) _)

/-- Pullback through one register write preserves the pairing with the updated tangent. -/
theorem sum_adjointStep_mul [Fintype ι] (a : ι × ScalarInstruction 𝕜 ι) (x dx c : ι → 𝕜) :
    ∑ j, adjointStep a x c j * dx j = ∑ j, c j * Function.update dx a.1 (a.2.tangent x dx) j := by
  have hsingle : (∑ j : ι, dx j • Pi.single j (1 : 𝕜)) = dx := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_zero, mul_one]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hlin : (∑ j, a.2.tangent x (Pi.single j 1) * dx j) = a.2.tangent x dx := by
    simp_rw [← tangentMap_apply, mul_comm ((a.2.tangentMap x) _), ← smul_eq_mul, ← map_smul]
    rw [← map_sum, hsingle]
  simp_rw [adjointStep_apply, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, hlin]
  have hone : c a.1 * a.2.tangent x dx =
      ∑ j : ι, if j = a.1 then c j * a.2.tangent x dx else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hone, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = a.1
  · subst j
    simp only [ite_true, zero_mul, zero_add, Function.update_self]
  · simp only [hj, ite_false, add_zero, Function.update_of_ne hj]

/-- Pullback through the whole program pairs with forward propagation through the same writes. -/
theorem sum_reverseProgram_mul_eq_sum_mul_forwardProgram [Fintype ι]
    (program : List (ι × ScalarInstruction 𝕜 ι)) (x dx seed : ι → 𝕜) :
    ∑ j, reverseProgram program x seed j * dx j = ∑ j, seed j * forwardProgram program x dx j := by
  induction program generalizing x dx with
  | nil => rfl
  | cons a rest ih =>
    rw [reverseProgram_cons, sum_adjointStep_mul, forwardProgram_cons]
    exact ih _ _

/-- **Gap 8.14.** Reverse accumulation computes the transposed derivative of a
register program. Retaining the old register state handles overwrites and repeated operands. -/
theorem sum_reverseProgram_mul_eq_sum_mul_fderiv [Fintype ι]
    (program : List (ι × ScalarInstruction 𝕜 ι))
    (hp : ∀ a ∈ program, a.2.DifferentiablePrimitive) (x dx seed : ι → 𝕜) :
    ∑ j, reverseProgram program x seed j * dx j =
      ∑ j, seed j * fderiv 𝕜 (evalProgram program) x dx j := by
  rw [fderiv_evalProgram_apply program hp]
  exact sum_reverseProgram_mul_eq_sum_mul_forwardProgram program x dx seed

end Program

end ScalarInstruction

end NASC

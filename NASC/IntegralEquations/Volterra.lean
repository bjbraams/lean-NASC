/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import NASC.Support.Analysis
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Volterra integral equations

Resolvent kernels and collocation estimates for equations of the second kind.
-/

public section

noncomputable section

namespace NASC

open Set Filter MeasureTheory Polynomial
open scoped Topology Interval Matrix NNReal

section Volterra
/-- The closed triangle `a ≤ s ≤ t ≤ b`. -/
private def volterraTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}
/-- The Volterra triangle is closed. -/
private theorem isClosed_volterraTriangle (a b : ℝ) : IsClosed (volterraTriangle a b) := by
  have hset : volterraTriangle a b =
      {p : ℝ × ℝ | a ≤ p.2} ∩ ({p | p.2 ≤ p.1} ∩ {p | p.1 ≤ b}) := by
    ext p
    simp only [volterraTriangle, mem_ofPred_eq, mem_inter_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))
/-- The Volterra triangle is compact. -/
private theorem isCompact_volterraTriangle (a b : ℝ) : IsCompact (volterraTriangle a b) := by
  refine ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_Icc (a := a) (b := b))).of_isClosed_subset
    (isClosed_volterraTriangle a b) fun p hp => ?_
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
/-- A smaller time horizon embeds the triangle. -/
private theorem volterraTriangle_mono {a b c : ℝ} (hbc : b ≤ c) :
    volterraTriangle a b ⊆ volterraTriangle a c :=
  fun _p hp => ⟨hp.1, hp.2.1, hp.2.2.trans hbc⟩
/-- Retraction of the plane onto the triangle `a ≤ s ≤ t ≤ b`. -/
private def volterraClamp (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max a (min b p.1), max a (min (max a (min b p.1)) p.2))
/-- The triangle retraction is continuous. -/
private theorem continuous_volterraClamp (a b : ℝ) : Continuous (volterraClamp a b) := by
  unfold volterraClamp
  fun_prop
/-- The retraction lands in the triangle whenever `a ≤ b`. -/
private theorem volterraClamp_mem {a b : ℝ} (hab : a ≤ b) (p : ℝ × ℝ) :
    volterraClamp a b p ∈ volterraTriangle a b := by
  dsimp [volterraTriangle, volterraClamp]
  exact ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _),
    max_le hab (min_le_left _ _)⟩
/-- The retraction fixes the triangle. -/
private theorem volterraClamp_eq_of_mem {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ volterraTriangle a b) : volterraClamp a b p = p := by
  rw [volterraClamp, min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1),
    min_eq_right hp.2.1, max_eq_right hp.1]
/-- Continuous extension of a triangle kernel to the whole plane. -/
private def volterraKernelExtend (a b : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  K (volterraClamp a b (t, s)).1 (volterraClamp a b (t, s)).2
/-- The extended kernel is continuous on the plane. -/
private theorem continuous_uncurry_volterraKernelExtend {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle a b)) :
    Continuous (Function.uncurry (volterraKernelExtend a b K)) :=
  (hK.comp_continuous (continuous_volterraClamp a b) (volterraClamp_mem hab)).congr fun _ => rfl
/-- The extension agrees with the kernel on the triangle. -/
private theorem volterraKernelExtend_eq {a b : ℝ} {K : ℝ → ℝ → ℝ} {t s : ℝ}
    (hp : (t, s) ∈ volterraTriangle a b) : volterraKernelExtend a b K t s = K t s := by
  rw [volterraKernelExtend, volterraClamp_eq_of_mem hp]
/-- A continuous kernel on a nonempty triangle is globally bounded after extension. -/
private theorem exists_volterraKernelExtend_bound {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s, ‖volterraKernelExtend a b K t s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle a b).exists_bound_of_continuousOn hK
  refine ⟨M, (norm_nonneg _).trans (hM (a, a) ⟨le_rfl, le_rfl, hab⟩), fun t s => ?_⟩
  rw [volterraKernelExtend,
    ← congr_fun (Function.uncurry_def K) (volterraClamp a b (t, s))]
  exact hM _ (volterraClamp_mem hab (t, s))
/-- Iterated Volterra kernels, beginning with the kernel itself. -/
private def volterraIteratedKernel (H : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, s => H t s
  | n + 1, t, s => ∫ v in s..t, H t v * volterraIteratedKernel H n v s
/-- Affine reparameterization of an interval integral. -/
private theorem intervalIntegral_segment (g : ℝ → ℝ) (s t : ℝ) :
    (t - s) * ∫ u in (0 : ℝ)..1, g (s + (t - s) * u) = ∫ v in s..t, g v := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g (t - s) s
  rw [smul_eq_mul] at h
  have h0 : s + (t - s) * 0 = s := by rw [mul_zero, add_zero]
  have h1 : s + (t - s) * 1 = t := by rw [mul_one, add_comm, sub_add_cancel]
  rw [h0, h1] at h
  exact h
/-- Every iterated kernel is jointly continuous. -/
private theorem continuous_uncurry_volterraIteratedKernel {H : ℝ → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) (n : ℕ) :
    Continuous (Function.uncurry (volterraIteratedKernel H n)) := by
  induction n with
  | zero => simpa [Function.uncurry, volterraIteratedKernel] using hH
  | succ n ih =>
    let f : ℝ × ℝ → ℝ → ℝ := fun p u =>
      H p.1 (p.2 + (p.1 - p.2) * u) *
        volterraIteratedKernel H n (p.2 + (p.1 - p.2) * u) p.2
    have hf : Continuous (Function.uncurry f) := by
      have hlin : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 + (q.1.1 - q.1.2) * q.2 := by
        fun_prop
      have hHc : Continuous fun q : (ℝ × ℝ) × ℝ =>
          H q.1.1 (q.1.2 + (q.1.1 - q.1.2) * q.2) :=
        hH.comp ((continuous_fst.comp continuous_fst).prodMk hlin)
      have hIc : Continuous fun q : (ℝ × ℝ) × ℝ =>
          volterraIteratedKernel H n (q.1.2 + (q.1.1 - q.1.2) * q.2) q.1.2 :=
        ih.comp (hlin.prodMk (continuous_snd.comp continuous_fst))
      exact (hHc.mul hIc).congr fun _ => rfl
    have hint : Continuous fun p : ℝ × ℝ => (p.1 - p.2) * ∫ u in (0 : ℝ)..1, f p u :=
      (continuous_fst.sub continuous_snd).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hf 0 1)
    refine hint.congr fun p => ?_
    simpa [f, Function.uncurry, volterraIteratedKernel] using intervalIntegral_segment
      (fun v => H p.1 v * volterraIteratedKernel H n v p.2) p.2 p.1
/-- Integral of a monomial shifted to the left endpoint. -/
private theorem integral_sub_pow (n : ℕ) (s t : ℝ) :
    ∫ v in s..t, (v - s) ^ n = (t - s) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ n) s, sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
/-- The product of a kernel bound with an iterated-kernel bound. -/
private theorem volterra_integrand_mul (M x : ℝ) (n : ℕ) :
    M * (M ^ (n + 1) * x ^ n / (n.factorial : ℝ)) =
      M ^ (n + 2) / (n.factorial : ℝ) * x ^ n := by
  field_simp
  ring
/-- The factorial step relating consecutive Neumann majorants. -/
private theorem mul_div_factorial_succ (c L : ℝ) (n : ℕ) :
    c / (n.factorial : ℝ) * (L / (↑n + 1)) = c * L / ((n + 1).factorial : ℝ) := by
  have hfact : ((n + 1).factorial : ℝ) = (↑n + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  rw [hfact]
  field_simp
/-- A pure power of `M` matches the geometric-factorial majorant. -/
private theorem volterra_majorant_mul (M L : ℝ) (n : ℕ) :
    M ^ (n + 1) * L ^ n / (n.factorial : ℝ) = M * (M * L) ^ n / (n.factorial : ℝ) := by
  rw [pow_succ', mul_assoc, ← mul_pow]
/-- The integrated tail of an iterated kernel is a factorial series. -/
private theorem volterra_tail_majorant (M L : ℝ) (n : ℕ) :
    L * (M ^ (n + 2) * L ^ n / (n.factorial : ℝ)) =
      (L * M ^ 2) * (M * L) ^ n / (n.factorial : ℝ) := by
  field_simp
  ring
/-- Scalar multiples of the exponential series are summable. -/
private theorem summable_mul_pow_div_factorial (c x : ℝ) :
    Summable fun n : ℕ => c * x ^ n / (n.factorial : ℝ) := by
  simpa [mul_div_assoc] using (Real.summable_pow_div_factorial x).mul_left c
/-- The integrand bound for a homogeneous Volterra iterate. -/
private theorem volterra_homogeneous_integrand (M B s : ℝ) (n : ℕ) :
    M * (B * (M * s) ^ n / (n.factorial : ℝ)) =
      B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n := by
  field_simp
  ring
/-- Factorial bound for the iterated kernels of a bounded continuous kernel. -/
private theorem norm_volterraIteratedKernel_le {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hM0 : 0 ≤ M) (hbound : ∀ t s, ‖H t s‖ ≤ M) :
    ∀ n : ℕ, ∀ t s : ℝ, s ≤ t →
      ‖volterraIteratedKernel H n t s‖ ≤
        M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t s _
    rw [volterraIteratedKernel, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one]
    exact hbound t s
  | succ n ih =>
    intro t s hst
    have hslice : Continuous fun v =>
        H t v * volterraIteratedKernel H n v s :=
      (hH.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uncurry_volterraIteratedKernel hH n).comp
          (continuous_id.prodMk continuous_const))
    have hint := hslice.intervalIntegrable (μ := volume) s t
    have hmaj : Continuous fun v =>
        M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow n)
    rw [volterraIteratedKernel]
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
    refine (intervalIntegral.integral_mono_on hst hint.norm (hmaj.intervalIntegrable s t)
      fun v hv => ?_).trans_eq ?_
    · calc
        ‖H t v * volterraIteratedKernel H n v s‖
            = ‖H t v‖ * ‖volterraIteratedKernel H n v s‖ := norm_mul _ _
        _ ≤ M * (M ^ (n + 1) * (v - s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (hbound t v) (ih v s hv.1) (norm_nonneg _) hM0
        _ = M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
            volterra_integrand_mul M (v - s) n
    · rw [intervalIntegral.integral_const_mul, integral_sub_pow, mul_div_factorial_succ]
/-- The Neumann series of iterated kernels. -/
private def volterraResolvent (H : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∑' n, volterraIteratedKernel H n t s
/-- On a time-ordered pair the iterated kernels are absolutely summable. -/
private theorem summable_volterraIteratedKernel {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) : Summable fun n => volterraIteratedKernel H n t s :=
  Summable.of_norm_bounded (summable_mul_pow_div_factorial M (M * (t - s))) fun n => by
    calc
      ‖volterraIteratedKernel H n t s‖
          ≤ M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ) :=
            norm_volterraIteratedKernel_le hH hM0 hbound n t s hst
      _ = M * (M * (t - s)) ^ n / (n.factorial : ℝ) := volterra_majorant_mul M (t - s) n
/-- The resolvent series is continuous on each finite triangle. -/
private theorem continuousOn_uncurry_volterraResolvent {H : ℝ → ℝ → ℝ} {M a b : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M) :
    ContinuousOn (Function.uncurry (volterraResolvent H)) (volterraTriangle a b) := by
  refine (continuousOn_tsum
    (fun n => (continuous_uncurry_volterraIteratedKernel hH n).continuousOn)
    (summable_mul_pow_div_factorial M (M * (b - a))) fun n p hp => ?_).congr fun p _ => ?_
  · calc
      ‖volterraIteratedKernel H n p.1 p.2‖
          ≤ M ^ (n + 1) * (p.1 - p.2) ^ n / (n.factorial : ℝ) :=
            norm_volterraIteratedKernel_le hH hM0 hbound n p.1 p.2 hp.2.1
      _ ≤ M ^ (n + 1) * (b - a) ^ n / (n.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _)
          exact pow_le_pow_left₀ (sub_nonneg.mpr hp.2.1) (by linarith [hp.1, hp.2.2]) n
      _ = M * (M * (b - a)) ^ n / (n.factorial : ℝ) := volterra_majorant_mul M (b - a) n
  · simp [Function.uncurry, volterraResolvent]
/-- Norms of the sliced iterated kernels have summable integrals. -/
private theorem summable_volterra_norm_integral {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    Summable fun n => ∫ v in Ioc s t, ‖H t v * volterraIteratedKernel H n v s‖ := by
  refine Summable.of_nonneg_of_le
      (f := fun n => (t - s) * (M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ)))
      (fun n => ?_) (fun n => ?_) ?_
  · rw [← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _
  · rw [← intervalIntegral.integral_of_le hst]
    have hslice : Continuous fun v => H t v * volterraIteratedKernel H n v s :=
      (hH.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uncurry_volterraIteratedKernel hH n).comp
          (continuous_id.prodMk continuous_const))
    have hmaj : IntervalIntegrable
        (fun _ => M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ)) volume s t :=
      intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on hst
        ((continuous_norm.comp hslice).intervalIntegrable s t) hmaj
      fun v hv => ?_).trans_eq ?_
    · have hpow : (v - s) ^ n ≤ (t - s) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hv.1) (by linarith [hv.2]) n
      calc
        ‖H t v * volterraIteratedKernel H n v s‖
            = ‖H t v‖ * ‖volterraIteratedKernel H n v s‖ := norm_mul _ _
        _ ≤ M * (M ^ (n + 1) * (v - s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (hbound t v) (norm_volterraIteratedKernel_le hH hM0 hbound n v s hv.1)
              (norm_nonneg _) hM0
        _ = M ^ (n + 2) / (n.factorial : ℝ) * (v - s) ^ n :=
            volterra_integrand_mul M (v - s) n
        _ ≤ M ^ (n + 2) / (n.factorial : ℝ) * (t - s) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = M ^ (n + 2) * (t - s) ^ n / (n.factorial : ℝ) := by rw [mul_div_right_comm]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  · have htail := summable_mul_pow_div_factorial ((t - s) * M ^ 2) (M * (t - s))
    simp_rw [← volterra_tail_majorant M (t - s)] at htail
    exact htail
/-- The extended resolvent satisfies the resolvent equation on every ordered pair. -/
private theorem volterraResolvent_eq_extend {H : ℝ → ℝ → ℝ} {M : ℝ}
    (hH : Continuous (Function.uncurry H)) (hbound : ∀ t s, ‖H t s‖ ≤ M) (hM0 : 0 ≤ M)
    {t s : ℝ} (hst : s ≤ t) :
    volterraResolvent H t s =
      H t s + ∫ v in s..t, H t v * volterraResolvent H v s := by
  have hsum := summable_volterraIteratedKernel hH hbound hM0 hst
  have hinter : ∀ n, IntegrableOn (fun v => H t v * volterraIteratedKernel H n v s)
      (Ioc s t) := by
    intro n
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact ((hH.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_uncurry_volterraIteratedKernel hH n).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable s t
  rw [volterraResolvent, hsum.tsum_eq_zero_add, volterraIteratedKernel]
  refine congrArg (H t s + ·) ?_
  simp_rw [volterraIteratedKernel, intervalIntegral.integral_of_le hst]
  rw [integral_tsum_of_summable_integral_norm hinter
    (summable_volterra_norm_integral hH hbound hM0 hst)]
  simp_rw [tsum_mul_left, volterraResolvent]
/-- On the original triangle the resolvent equation is expressed by `K`. -/
private theorem volterraResolvent_on_triangle {K : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) (hM0 : 0 ≤ M)
    (hM : ∀ t s, ‖volterraKernelExtend 0 T K t s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    volterraResolvent (volterraKernelExtend 0 T K) t s = K t s + ∫ v in s..t,
      K t v * volterraResolvent (volterraKernelExtend 0 T K) v s := by
  have hH := continuous_uncurry_volterraKernelExtend hT hK
  rw [volterraResolvent_eq_extend hH hM hM0 hs.2, volterraKernelExtend_eq ⟨hs.1, hs.2, ht.2⟩]
  refine congrArg (K t s + ·) (intervalIntegral.integral_congr fun v hv => ?_)
  have hvI : v ∈ Icc s t := by simpa [uIcc_of_le hs.2] using hv
  rw [volterraKernelExtend_eq ⟨hs.1.trans hvI.1, hvI.2, ht.2⟩]
/-- The continuous extension, cut off outside the triangle. -/
private def volterraTriangleFun (a b : ℝ) (F : ℝ → ℝ → ℝ) (s v : ℝ) : ℝ :=
  (volterraTriangle a b).indicator (fun p => volterraKernelExtend a b F p.1 p.2) (v, s)
/-- Inside the triangle the cutoff extension reproduces `F`. -/
private theorem volterraTriangleFun_eq {a b : ℝ} {F : ℝ → ℝ → ℝ} {s v : ℝ}
    (hp : (v, s) ∈ volterraTriangle a b) : volterraTriangleFun a b F s v = F v s := by
  rw [volterraTriangleFun, indicator_of_mem hp, volterraKernelExtend_eq hp]
/-- Outside the triangle the cutoff extension vanishes. -/
private theorem volterraTriangleFun_of_notMem {a b : ℝ} {F : ℝ → ℝ → ℝ} {s v : ℝ}
    (hp : (v, s) ∉ volterraTriangle a b) : volterraTriangleFun a b F s v = 0 := by
  rw [volterraTriangleFun, indicator_of_notMem hp]
/-- The cutoff extension is strongly measurable on the plane. -/
private theorem stronglyMeasurable_volterraExtendIndicator {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    StronglyMeasurable ((volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2)) :=
  (continuous_uncurry_volterraKernelExtend hab hF).stronglyMeasurable.indicator
    (isClosed_volterraTriangle a b).measurableSet
/-- Slices of the cutoff extension are interval integrable. -/
private theorem intervalIntegrable_volterraIndicator {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b))
    {φ : ℝ → ℝ × ℝ} (hφ : Measurable φ) :
    IntervalIntegrable (fun x => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (φ x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hab hF
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (((stronglyMeasurable_volterraExtendIndicator hab hF).comp_measurable
        hφ).aestronglyMeasurable.restrict)
    M (Eventually.of_forall fun x => ?_)
  rcases indicator_eq_zero_or_self (volterraTriangle a b)
      (fun p => volterraKernelExtend a b F p.1 p.2) (φ x) with hx | hx
  · rw [hx, norm_zero]; exact hM0
  · rw [hx]; exact hM (φ x).1 (φ x).2
/-- The cutoff extension is integrable on the ambient square. -/
private theorem integrableOn_volterraTriangleFun {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    IntegrableOn (Function.uncurry (volterraTriangleFun a b F)) (uIoc a b ×ˢ uIoc a b) := by
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hab hF
  have hsm := (stronglyMeasurable_volterraExtendIndicator hab hF).comp_measurable measurable_swap
  have hfin : volume (Icc a b ×ˢ Icc a b) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hint : IntegrableOn (fun p : ℝ × ℝ => (volterraTriangle a b).indicator
      (fun q => volterraKernelExtend a b F q.1 q.2) p.swap) (Icc a b ×ˢ Icc a b) := by
    refine IntegrableOn.of_bound hfin hsm.aestronglyMeasurable.restrict M
      (Eventually.of_forall fun p => ?_)
    rcases indicator_eq_zero_or_self (volterraTriangle a b)
        (fun q => volterraKernelExtend a b F q.1 q.2) p.swap with hp | hp
    · rw [hp, norm_zero]; exact hM0
    · rw [hp]; exact hM p.2 p.1
  have heq : EqOn (fun p : ℝ × ℝ => (volterraTriangle a b).indicator
      (fun q => volterraKernelExtend a b F q.1 q.2) p.swap)
      (Function.uncurry (volterraTriangleFun a b F)) (Icc a b ×ˢ Icc a b) := by
    intro p _
    simp [Function.uncurry, volterraTriangleFun, Prod.swap]
  rw [integrableOn_congr_fun heq (isClosed_Icc.prod isClosed_Icc).measurableSet] at hint
  exact hint.mono_set (by
    rw [uIoc_of_le hab]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
/-- Integrating the cutoff in the inner variable recovers the triangle integral. -/
private theorem integral_volterraTriangleFun_inner {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ∫ v in a..b, volterraTriangleFun a b F s v = ∫ v in s..b, F v s := by
  have hEq : EqOn (fun v => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (v, s))
      (fun v => volterraTriangleFun a b F s v) (Ι a b) := fun _ _ => rfl
  have hφ := (intervalIntegrable_volterraIndicator hab hF
    (measurable_id.prodMk measurable_const)).congr hEq
  have hleft := hφ.mono_set (by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hs.2)
  have hright := hφ.mono_set (by
    rw [uIcc_of_le hs.2, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 le_rfl)
  have hzero : ∫ v in a..s, volterraTriangleFun a b F s v = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hs.1 fun v hv =>
      volterraTriangleFun_of_notMem fun hmem => (not_le_of_gt hv.2) hmem.2.1,
      intervalIntegral.integral_zero]
  have hpos : ∫ v in s..b, volterraTriangleFun a b F s v = ∫ v in s..b, F v s := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hvI : v ∈ Icc s b := by simpa [uIcc_of_le hs.2] using hv
    exact volterraTriangleFun_eq ⟨hs.1, hvI.1, hvI.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hzero, zero_add, hpos]
/-- Integrating the cutoff in the outer variable recovers the triangle integral. -/
private theorem integral_volterraTriangleFun_outer {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) {v : ℝ}
    (hv : v ∈ Icc a b) :
    ∫ s in a..b, volterraTriangleFun a b F s v = ∫ s in a..v, F v s := by
  have hEq : EqOn (fun s => (volterraTriangle a b).indicator
      (fun p => volterraKernelExtend a b F p.1 p.2) (v, s))
      (fun s => volterraTriangleFun a b F s v) (Ι a b) := fun _ _ => rfl
  have hφ := (intervalIntegrable_volterraIndicator hab hF
    (measurable_const.prodMk measurable_id)).congr hEq
  have hleft := hφ.mono_set (by
    rw [uIcc_of_le hv.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hv.2)
  have hright := hφ.mono_set (by
    rw [uIcc_of_le hv.2, uIcc_of_le hab]
    exact Icc_subset_Icc hv.1 le_rfl)
  have hzero : ∫ s in v..b, volterraTriangleFun a b F s v = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hv.2 fun s hs =>
      volterraTriangleFun_of_notMem fun hmem => (not_le_of_gt hs.1) hmem.2.1,
      intervalIntegral.integral_zero]
  have hpos : ∫ s in a..v, volterraTriangleFun a b F s v = ∫ s in a..v, F v s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsI : s ∈ Icc a v := by simpa [uIcc_of_le hv.1] using hs
    exact volterraTriangleFun_eq ⟨hsI.1, hsI.2, hv.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hpos, hzero, add_zero]
/-- Fubini on the Volterra triangle for a continuous integrand. -/
private theorem intervalIntegral_volterra_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (volterraTriangle a b)) :
    ∫ s in a..b, ∫ v in s..b, F v s = ∫ v in a..b, ∫ s in a..v, F v s := by
  have hswap := intervalIntegral_intervalIntegral_swap (integrableOn_volterraTriangleFun hab hF)
  have hL : ∫ s in a..b, ∫ v in s..b, F v s =
      ∫ s in a..b, ∫ v in a..b, volterraTriangleFun a b F s v := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsI : s ∈ Icc a b := by simpa [uIcc_of_le hab] using hs
    exact (integral_volterraTriangleFun_inner hab hF hsI).symm
  rw [hL, hswap]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hvI : v ∈ Icc a b := by simpa [uIcc_of_le hab] using hv
  exact integral_volterraTriangleFun_outer hab hF hvI
/-- A continuous kernel times a continuous density is interval integrable. -/
private theorem intervalIntegrable_volterra_product {K : ℝ → ℝ → ℝ} {T t : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) t)) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => K t s * f s) volume 0 t := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.mul ?_ hf)
  refine hK.comp' (continuous_const.prodMk continuous_id).continuousOn fun s hs => ?_
  exact ⟨hs.1, hs.2, ht.2⟩
/-- Homogeneous continuous solutions of a Volterra equation vanish. -/
private theorem eqOn_volterra_homogeneous {K : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (0 : ℝ) T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, e t = ∫ s in (0 : ℝ)..t, K t s * e s) :
    EqOn e (fun _ => (0 : ℝ)) (Icc (0 : ℝ) T) := by
  obtain ⟨M, hM⟩ := (isCompact_volterraTriangle 0 T).exists_bound_of_continuousOn hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨le_rfl, le_rfl, hT⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  have hrec : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      ‖e t‖ ≤ B * (M * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hB t ht
    | succ n ih =>
      intro t ht
      have hint := intervalIntegrable_volterra_product hK
        (he.mono (Icc_subset_Icc le_rfl ht.2)) ht
      have hmaj : Continuous fun s =>
          B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
        continuous_const.mul (continuous_id.pow n)
      calc
        ‖e t‖ = ‖∫ s in (0 : ℝ)..t, K t s * e s‖ := by rw [heq t ht]
        _ ≤ ∫ s in (0 : ℝ)..t, ‖K t s * e s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
            intervalIntegral.integral_mono_on ht.1 hint.norm (hmaj.intervalIntegrable 0 t)
              fun s hs => by
                have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
                calc
                  ‖K t s * e s‖ = ‖K t s‖ * ‖e s‖ := norm_mul _ _
                  _ ≤ M * (B * (M * s) ^ n / (n.factorial : ℝ)) :=
                      mul_le_mul (hM (t, s) ⟨hs.1, hs.2, ht.2⟩) (ih s hsT) (norm_nonneg _) hM0
                  _ = B * M ^ (n + 1) / (n.factorial : ℝ) * s ^ n :=
                      volterra_homogeneous_integrand M B s n
        _ = B * (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero n), sub_zero, mul_div_factorial_succ, mul_assoc,
              ← mul_pow]
  intro t ht
  have hzero := (summable_mul_pow_div_factorial B (M * t)).tendsto_atTop_zero
  have hle : ‖e t‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hzero fun n => hrec n t ht
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
/-- The variation-of-constants integral depends continuously on the upper limit. -/
private theorem continuousOn_volterra_variation {T : ℝ} (hT : 0 ≤ T) {R : ℝ → ℝ → ℝ}
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, R t s * g s) (Icc (0 : ℝ) T) := by
  let tclamp : ℝ → ℝ := fun t => max 0 (min T t)
  let uclamp : ℝ → ℝ := fun u => max 0 (min 1 u)
  have htC : Continuous tclamp := continuous_const.max (continuous_const.min continuous_id)
  have huC : Continuous uclamp := continuous_const.max (continuous_const.min continuous_id)
  let f : ℝ → ℝ → ℝ := fun t u =>
    R (tclamp t) (tclamp t * uclamp u) * g (tclamp t * uclamp u)
  have hmap : Continuous fun q : ℝ × ℝ => (tclamp q.1, tclamp q.1 * uclamp q.2) :=
    (htC.comp continuous_fst).prodMk
      ((htC.comp continuous_fst).mul (huC.comp continuous_snd))
  have hclamp (q : ℝ × ℝ) : 0 ≤ tclamp q.1 ∧ tclamp q.1 ≤ T ∧ 0 ≤ uclamp q.2 ∧ uclamp q.2 ≤ 1 :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  have hmem : ∀ q : ℝ × ℝ,
      (tclamp q.1, tclamp q.1 * uclamp q.2) ∈ volterraTriangle 0 T := by
    intro q
    obtain ⟨ht0, htT, hu0, hu1⟩ := hclamp q
    exact ⟨mul_nonneg ht0 hu0, mul_le_of_le_one_right ht0 hu1, htT⟩
  have hgmem : ∀ q : ℝ × ℝ, tclamp q.1 * uclamp q.2 ∈ Icc (0 : ℝ) T := by
    intro q
    obtain ⟨ht0, htT, hu0, hu1⟩ := hclamp q
    exact ⟨mul_nonneg ht0 hu0, le_trans (mul_le_of_le_one_right ht0 hu1) htT⟩
  have hf : Continuous (Function.uncurry f) := by
    have hRc : Continuous fun q : ℝ × ℝ =>
        R (tclamp q.1) (tclamp q.1 * uclamp q.2) :=
      hR.comp_continuous hmap hmem
    have hgc : Continuous fun q : ℝ × ℝ => g (tclamp q.1 * uclamp q.2) :=
      hg.comp_continuous ((htC.comp continuous_fst).mul (huC.comp continuous_snd)) hgmem
    exact (hRc.mul hgc).congr fun _ => rfl
  have hint : Continuous fun t => tclamp t * ∫ u in (0 : ℝ)..1, f t u :=
    htC.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hf 0 1)
  refine ContinuousOn.congr (hint.continuousOn.mono (subset_univ _)) fun t ht => ?_
  have htc : tclamp t = t := by
    unfold tclamp
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hsub : t * ∫ u in (0 : ℝ)..1, R t (t * u) * g (t * u) =
      ∫ s in (0 : ℝ)..t, R t s * g s := by
    simpa [sub_zero, add_zero] using
      intervalIntegral_segment (fun s => R t s * g s) 0 t
  have hint_eq : ∫ u in (0 : ℝ)..1, f t u =
      ∫ u in (0 : ℝ)..1, R t (t * u) * g (t * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hu
    have huc : uclamp u = u := by
      unfold uclamp
      rw [min_eq_right huI.2, max_eq_right huI.1]
    simp [f, htc, huc]
  rw [htc, hint_eq]
  exact hsub.symm
/-- The resolvent variation solves the inhomogeneous Volterra equation. -/
private theorem volterra_variation_solves {K R : ℝ → ℝ → ℝ} {T : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T))
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T))
    (hReq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
      R t s = K t s + ∫ v in s..t, K t v * R v s)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    g t + ∫ s in (0 : ℝ)..t, R t s * g s =
      g t + ∫ s in (0 : ℝ)..t, K t s * (g s + ∫ u in (0 : ℝ)..s, R s u * g u) := by
  set inner := fun s => ∫ u in (0 : ℝ)..s, R s u * g u
  have hRg := intervalIntegrable_volterra_product hR
    (hg.mono (Icc_subset_Icc le_rfl ht.2)) ht
  have hKg := intervalIntegrable_volterra_product hK
    (hg.mono (Icc_subset_Icc le_rfl ht.2)) ht
  have hpoint : EqOn (fun s => (∫ v in s..t, K t v * R v s) * g s)
      (fun s => R t s * g s - K t s * g s) (Icc (0 : ℝ) t) := by
    intro s hs
    dsimp
    have hsub : ∫ v in s..t, K t v * R v s = R t s - K t s := by
      rw [hReq t ht s hs]
      exact (add_sub_cancel_left (K t s) _).symm
    rw [hsub, sub_mul]
  have hsplit : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
      (∫ s in (0 : ℝ)..t, R t s * g s) - (∫ s in (0 : ℝ)..t, K t s * g s) := by
    rw [← intervalIntegral.integral_sub hRg hKg]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]
    exact hpoint
  have hF : ContinuousOn (Function.uncurry fun v s => K t v * R v s * g s)
      (volterraTriangle 0 t) := by
    have hKc : ContinuousOn (fun p : ℝ × ℝ => K t p.1) (volterraTriangle 0 t) :=
      hK.comp' (continuous_const.prodMk continuous_fst).continuousOn fun p hp =>
        ⟨le_trans hp.1 hp.2.1, hp.2.2, ht.2⟩
    have hRc : ContinuousOn (Function.uncurry R) (volterraTriangle 0 t) :=
      hR.mono (volterraTriangle_mono ht.2)
    have hgc : ContinuousOn (fun p : ℝ × ℝ => g p.2) (volterraTriangle 0 t) :=
      hg.comp' continuous_snd.continuousOn fun p hp =>
        ⟨hp.1, hp.2.1.trans (hp.2.2.trans ht.2)⟩
    exact ((hKc.mul hRc).mul hgc).congr fun _ _ => rfl
  have hdouble : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
      ∫ v in (0 : ℝ)..t, K t v * inner v := by
    have hswap := intervalIntegral_volterra_swap ht.1 hF
    have hL : ∫ s in (0 : ℝ)..t, (∫ v in s..t, K t v * R v s) * g s =
        ∫ s in (0 : ℝ)..t, ∫ v in s..t, K t v * R v s * g s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← intervalIntegral.integral_mul_const]
    have hRgt : ∫ v in (0 : ℝ)..t, ∫ s in (0 : ℝ)..v, K t v * R v s * g s =
        ∫ v in (0 : ℝ)..t, K t v * inner v := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [intervalIntegral.integral_congr fun s _ => mul_assoc (K t v) (R v s) (g s),
        intervalIntegral.integral_const_mul]
    rw [hL, hswap, hRgt]
  have hRg_eq : ∫ s in (0 : ℝ)..t, R t s * g s =
      (∫ s in (0 : ℝ)..t, K t s * g s) + (∫ v in (0 : ℝ)..t, K t v * inner v) := by
    rw [hdouble] at hsplit
    have h := sub_eq_iff_eq_add.mp hsplit.symm
    rw [add_comm] at h
    exact h
  have hinner : ContinuousOn inner (Icc (0 : ℝ) t) :=
    continuousOn_volterra_variation ht.1 (hR.mono (volterraTriangle_mono ht.2))
      (hg.mono (Icc_subset_Icc le_rfl ht.2))
  have hKin := intervalIntegrable_volterra_product hK hinner ht
  calc
    g t + ∫ s in (0 : ℝ)..t, R t s * g s
        = g t + ((∫ s in (0 : ℝ)..t, K t s * g s) +
            (∫ v in (0 : ℝ)..t, K t v * inner v)) := by
          rw [hRg_eq]
    _ = g t + ∫ s in (0 : ℝ)..t, (K t s * g s + K t s * inner s) := by
          rw [← intervalIntegral.integral_add hKg hKin]
    _ = g t + ∫ s in (0 : ℝ)..t, K t s * (g s + inner s) := by
          refine congrArg (g t + ·) (intervalIntegral.integral_congr fun s _ => ?_)
          exact (mul_add (K t s) (g s) (inner s)).symm
/-- Two continuous solutions of the same Volterra equation agree. -/
private theorem eqOn_volterra_secondKind {K : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle 0 T)) {g y u : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (0 : ℝ) T))
    (hyq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s)
    (hu : ContinuousOn u (Icc (0 : ℝ) T))
    (huq : ∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, K t s * u s) :
    EqOn u y (Icc (0 : ℝ) T) := by
  set e := fun t => u t - y t
  have he : ContinuousOn e (Icc (0 : ℝ) T) := hu.sub hy
  have heq : ∀ t ∈ Icc (0 : ℝ) T, e t = ∫ s in (0 : ℝ)..t, K t s * e s := by
    intro t ht
    have hKu := intervalIntegrable_volterra_product hK
      (hu.mono (Icc_subset_Icc le_rfl ht.2)) ht
    have hKy := intervalIntegrable_volterra_product hK
      (hy.mono (Icc_subset_Icc le_rfl ht.2)) ht
    dsimp [e]
    rw [huq t ht, hyq t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hKu hKy]
    refine intervalIntegral.integral_congr fun _ _ => (mul_sub _ _ _).symm
  have h0 := eqOn_volterra_homogeneous hT hK he heq
  intro t ht
  exact eq_of_sub_eq_zero (h0 ht)
end Volterra

/-- **Gap 21.9.** Continuous Volterra kernels have resolvents and give unique
continuous second-kind solutions on the time interval. -/
theorem exists_volterra_resolvent (K : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn (Function.uncurry K) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}) :
    ∃ R : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry R) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
        R t s = K t s + ∫ v in s..t, K t v * R v s) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
        let y := fun t ↦ g t + ∫ s in (0 : ℝ)..t, R t s * g s
        ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) ∧
        ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) →
          (∀ t ∈ Icc (0 : ℝ) T, u t = g t + ∫ s in (0 : ℝ)..t, K t s * u s) →
          EqOn u y (Icc 0 T) := by
  obtain ⟨M, hM0, hM⟩ := exists_volterraKernelExtend_bound hT hK
  set H := volterraKernelExtend 0 T K
  have hH : Continuous (Function.uncurry H) := continuous_uncurry_volterraKernelExtend hT hK
  set R := volterraResolvent H
  have hR : ContinuousOn (Function.uncurry R) (volterraTriangle 0 T) :=
    continuousOn_uncurry_volterraResolvent hH hM hM0
  have hReq : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) t,
      R t s = K t s + ∫ v in s..t, K t v * R v s :=
    fun t ht s hs => volterraResolvent_on_triangle hT hK hM0 hM ht hs
  refine ⟨R, hR, hReq, fun g hg => ?_⟩
  have hy : ContinuousOn (fun t => g t + ∫ s in (0 : ℝ)..t, R t s * g s) (Icc 0 T) :=
    hg.add (continuousOn_volterra_variation hT hR hg)
  have hyq : ∀ t ∈ Icc (0 : ℝ) T,
      g t + ∫ s in (0 : ℝ)..t, R t s * g s =
        g t + ∫ s in (0 : ℝ)..t, K t s * (g s + ∫ u in (0 : ℝ)..s, R s u * g u) :=
    fun t ht => volterra_variation_solves hK hR hReq hg ht
  exact ⟨hy, hyq, fun u hu huq => eqOn_volterra_secondKind hT hK hy hyq hu huq⟩

/-- The piecewise polynomial Volterra collocation equations. Earlier cells enter
as full integrals. At a collocation node the current polynomial enters on its
partial cell, so the equations also cover endpoint collocation. -/
def IsVolterraCollocation {n m : ℕ} (t : Fin (n + 1) → ℝ) (c : Fin m → ℝ)
    (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (p : Fin n → ℝ[X]) : Prop :=
  (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin n) (j : Fin m),
    let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
    (p i).eval τ = g τ + (∑ k ∈ Finset.univ.filter (· < i),
      ∫ s in t k.castSucc..t k.succ, K τ s * (p k).eval s) +
      ∫ s in t i.castSucc..τ, K τ s * (p i).eval s

/-- The defining equations of `NASC.IsVolterraCollocation`. -/
theorem isVolterraCollocation_iff {n m : ℕ} {t : Fin (n + 1) → ℝ} {c : Fin m → ℝ}
    {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {p : Fin n → ℝ[X]} :
    IsVolterraCollocation t c K g p ↔ (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin n) (j : Fin m),
      let τ := t i.castSucc + c j * (t i.succ - t i.castSucc)
      (p i).eval τ = g τ + (∑ k ∈ Finset.univ.filter (· < i),
        ∫ s in t k.castSucc..t k.succ, K τ s * (p k).eval s) +
        ∫ s in t i.castSucc..τ, K τ s * (p i).eval s :=
  Iff.rfl

/-- **Gap 21.10.** Smooth Volterra collocation on sufficiently fine meshes
has a uniform error of order the number of collocation nodes. -/
theorem exists_volterraCollocation_error_le {m : ℕ} (hm : 0 < m) {T : ℝ} (hT : 0 < T)
    (c : Fin m → ℝ) (hc : StrictMono c) (hc' : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (K : ℝ → ℝ → ℝ) (g y : ℝ → ℝ)
    (hK : ContDiff ℝ m (Function.uncurry K)) (hg : ContDiff ℝ m g)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
      StrictMono t → t 0 = 0 → t (Fin.last n) = T →
      ∀ h > (0 : ℝ), h < δ → (∀ i : Fin n, t i.succ - t i.castSucc ≤ h) →
      ∃! p : Fin n → ℝ[X], IsVolterraCollocation t c K g p ∧
        ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ), |y s - (p i).eval s| ≤ C * h ^ m := by
  sorry

/-- **Gap 21.11.** The graded collocation mesh resolves the initial singularity
of the Volterra equation, with order capped by the degree of collocation. -/
theorem exists_graded_volterraCollocation_error_le {m : ℕ} (hm : 0 < m) {T α r : ℝ}
    (hT : 0 < T) (hα : α ∈ Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (c : Fin m → ℝ) (hc : StrictMono c) (hc' : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (K : ℝ → ℝ → ℝ) (g y : ℝ → ℝ)
    (hK : ContDiff ℝ m (Function.uncurry K)) (hg : ContDiff ℝ m g)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * K t s * y s) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ < n →
      let t := fun j : Fin (n + 1) ↦ T * ((j.val : ℝ) / n) ^ r
      let W := fun t s ↦ (t - s) ^ (-α) * K t s
      ∃ p : Fin n → ℝ[X], IsVolterraCollocation t c W g p ∧
        ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          |y s - (p i).eval s| ≤ C * (T / n) ^ min (m : ℝ) (r * (1 - α)) := by
  sorry

end NASC

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NASC.Support.Analysis

/-!
# Bisection and secant iteration

Bisection constructs nested intervals around a root, with a midpoint error estimate.
The secant iteration uses the mean-value theorem and two applications of Mathlib's Rolle
theorem, through the iterated-derivative zero estimate in `NASC.Support.Analysis`.

## Main results

* `NASC.exists_bisection_root`: nested bisection intervals and the midpoint error.
* `NASC.secant_error_le_rpow`: the golden-ratio order of the secant method.
-/

public section

noncomputable section

namespace NASC

open Filter Set Polynomial
open scoped Topology

/-- One bisection step, selecting the half whose left endpoint still has negative value. -/
def bisect (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if f m < 0 then (m, ab.2) else (ab.1, m)

/-- The defining formula for one bisection step. -/
theorem bisect_def (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisect f ab = if f ((ab.1 + ab.2) / 2) < 0 then ((ab.1 + ab.2) / 2, ab.2)
      else (ab.1, (ab.1 + ab.2) / 2) := by
  unfold bisect
  rfl

/-- One bisection step keeps the sign conditions, halves the width and nests the interval. -/
theorem bisect_spec {f : ℝ → ℝ} {ab : ℝ × ℝ} (h : ab.1 ≤ ab.2) (h₁ : f ab.1 < 0)
    (h₂ : 0 ≤ f ab.2) :
    (bisect f ab).1 ≤ (bisect f ab).2 ∧ f (bisect f ab).1 < 0 ∧ 0 ≤ f (bisect f ab).2 ∧
      (bisect f ab).2 - (bisect f ab).1 = (ab.2 - ab.1) / 2 ∧
      Icc (bisect f ab).1 (bisect f ab).2 ⊆ Icc ab.1 ab.2 := by
  rw [bisect_def]
  split
  · exact ⟨by linarith only [h], ‹_›, h₂, by ring, Icc_subset_Icc_left (by linarith only [h])⟩
  · exact ⟨by linarith only [h], h₁, le_of_not_gt ‹_›, by ring,
      Icc_subset_Icc_right (by linarith only [h])⟩

/-- The bisection iterates keep the sign conditions and have geometric width. -/
theorem bisect_iterate_spec {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 ≤ f b)
    (k : ℕ) :
    ((bisect f)^[k] (a, b)).1 ≤ ((bisect f)^[k] (a, b)).2 ∧ f ((bisect f)^[k] (a, b)).1 < 0 ∧
      0 ≤ f ((bisect f)^[k] (a, b)).2 ∧
      ((bisect f)^[k] (a, b)).2 - ((bisect f)^[k] (a, b)).1 = (b - a) / 2 ^ k := by
  induction k with
  | zero => exact ⟨hab, ha, hb, by norm_num⟩
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨g₁, g₂, g₃, g₄, -⟩ := bisect_spec h₁ h₂ h₃
    rw [Function.iterate_succ_apply']
    exact ⟨g₁, g₂, g₃, by rw [g₄, h₄, pow_succ, div_div]⟩

/-- **Gap 8.3.** Nested bisection intervals contain a common root, with exact geometric
width and midpoint error. -/
theorem exists_bisection_root {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ z ∈ Icc a b, f z = 0 ∧ ∀ k : ℕ,
      let ab := (bisect f)^[k] (a, b)
      z ∈ Icc ab.1 ab.2 ∧ f ab.1 < 0 ∧ 0 ≤ f ab.2 ∧
        ab.2 - ab.1 = (b - a) / 2 ^ k ∧ |(ab.1 + ab.2) / 2 - z| ≤ (b - a) / 2 ^ (k + 1) := by
  let p := fun k : ℕ ↦ (bisect f)^[k] (a, b)
  let J := fun k ↦ Icc (p k).1 (p k).2
  have hs := bisect_iterate_spec hab ha hb.le
  have hJ (k : ℕ) : J (k + 1) ⊆ J k := by
    dsimp only [J, p]
    rw [Function.iterate_succ_apply']
    exact (bisect_spec (hs k).1 (hs k).2.1 (hs k).2.2.1).2.2.2.2
  have habJ (k : ℕ) : J k ⊆ Icc a b := antitone_nat_of_succ_le hJ (Nat.zero_le k)
  let R := fun k ↦ J k ∩ f ⁻¹' {0}
  have hclosed (k : ℕ) : IsClosed (R k) :=
    (hf.mono (habJ k)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne (k : ℕ) : (R k).Nonempty := by
    obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc (hs k).1 (hf.mono (habJ k))
      (mem_Icc.mpr ⟨(hs k).2.1.le, (hs k).2.2.1⟩ : (0 : ℝ) ∈ Icc (f (p k).1) (f (p k).2))
    exact ⟨z, hz, hzero⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed R
    (fun k ↦ inter_subset_inter_left _ (hJ k)) hne
    (isCompact_Icc.of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  have hzR := mem_iInter.mp hz
  refine ⟨z, (hzR 0).1, (hzR 0).2, fun k ↦ ?_⟩
  refine ⟨(hzR k).1, (hs k).2.1, (hs k).2.2.1, (hs k).2.2.2, ?_⟩
  have hbounds : (p k).1 ≤ z ∧ z ≤ (p k).2 := (hzR k).1
  rw [pow_succ, ← div_div, ← (hs k).2.2.2]
  exact abs_le.mpr ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩

/-- One secant step, holding the current point fixed after an exact zero. -/
def secantStep (f : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, if f x.2 = 0 then x.2 else x.2 - f x.2 * (x.2 - x.1) / (f x.2 - f x.1))

/-- The defining formula for one secant step. -/
theorem secantStep_def (f : ℝ → ℝ) (x : ℝ × ℝ) :
    secantStep f x =
      (x.2, if f x.2 = 0 then x.2 else x.2 - f x.2 * (x.2 - x.1) / (f x.2 - f x.1)) := by
  unfold secantStep
  rfl

/-- Formation of the secant correction leaves a quadratic interpolation error. -/
theorem exists_iteratedDeriv_eq_secantRemainder {f : ℝ → ℝ} {l r a b z : ℝ}
    (h : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 f x)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hz : z ∈ Icc l r)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    ∃ t ∈ Icc l r, f z - (f b + (f b - f a) / (b - a) * (z - b)) =
      iteratedDeriv 2 f t / 2 * ((z - a) * (z - b)) := by
  let m := (f b - f a) / (b - a)
  let c := (f z - (f b + m * (z - b))) / ((z - a) * (z - b))
  let P : ℝ[X] := C (f b) + C m * (X - C b) + C c * ((X - C a) * (X - C b))
  let g (x : ℝ) := f x - P.eval x
  have hg (x : ℝ) (hx : x ∈ Icc l r) : ContDiffAt ℝ 2 g x :=
    (h x hx).sub (contDiff_polynomial_eval 2 P).contDiffAt
  have hca : (z - a) * (z - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr haz.symm) (sub_ne_zero.mpr hbz.symm)
  have hm : m * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  have fz : f z - (f b + m * (z - b)) = c * ((z - a) * (z - b)) :=
    (div_mul_cancel₀ _ hca).symm
  have ga : g a = 0 := by
    simp only [g, P, eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self,
      zero_mul, mul_zero, add_zero]
    linarith only [hm]
  have gb : g b = 0 := by simp [g, P]
  have gz : g z = 0 := by
    simp only [g, P, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    linarith only [fz]
  have hcard : ({a, b, z} : Finset ℝ).card = 3 := by
    classical
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hab, haz, hbz]
  let S : Finset ℝ := {a, b, z}
  let x := S.orderEmbOfFin hcard
  have hroot (t : ℝ) (ht : t ∈ S) : t ∈ Icc l r ∧ g t = 0 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨ha, ga⟩
    · exact ⟨hb, gb⟩
    · exact ⟨hz, gz⟩
  have hx (i : Fin 3) := hroot (x i) (S.orderEmbOfFin_mem hcard i)
  obtain ⟨t, ht, ht'⟩ := exists_iteratedDeriv_eq_zero_of_strictMono_of_contDiffAt g hg
    x x.strictMono (fun i ↦ (hx i).1) (fun i ↦ (hx i).2)
  have hP₂ : iteratedDeriv 2 (fun x ↦ P.eval x) t = 2 * c := by
    rw [iteratedDeriv_polynomial_eval]
    simp [P, Function.iterate_succ_apply, derivative_mul]
    ring
  have heq : iteratedDeriv 2 f t = 2 * c := by
    have hg₂ := iteratedDeriv_fun_sub (h t ht) (contDiff_polynomial_eval 2 P).contDiffAt
    rw [hg₂, hP₂, sub_eq_zero] at ht'
    exact ht'
  refine ⟨t, ht, ?_⟩
  rw [heq]
  calc
    f z - (f b + m * (z - b)) = c * ((z - a) * (z - b)) := fz
    _ = _ := by ring

/-- A secant step from distinct points near a zero has the bilinear error bound. -/
theorem abs_secantCorrection_sub_le {f : ℝ → ℝ} {l r z a b M : ℝ}
    (h : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 f x) (hz : f z = 0)
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hzI : z ∈ Icc l r)
    (hab : a ≠ b) (hneq : ∀ x ∈ Icc l r, deriv f x ≠ 0)
    (hbound : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, |iteratedDeriv 2 f s / (2 * deriv f t)| ≤ M) :
    f a ≠ f b ∧
    |b - f b * (b - a) / (f b - f a) - z| ≤ M * |a - z| * |b - z| := by
  obtain ⟨t, ht, hte⟩ := exists_deriv_eq_secantSlope
    (fun x hx ↦ (h x hx).differentiableAt (by norm_num)) ha hb hab
  have hm : (f b - f a) / (b - a) ≠ 0 := hte ▸ hneq t ht
  have hfne : f a ≠ f b := fun hf ↦ hm (by rw [hf, sub_self, zero_div])
  have hd : f b - f a ≠ 0 := sub_ne_zero.mpr hfne.symm
  refine ⟨hfne, ?_⟩
  by_cases hza : z = a
  · subst a
    rw [hz, sub_zero, mul_div_cancel_left₀ _ (by simpa only [hz, sub_zero] using hd : f b ≠ 0)]
    simp
  by_cases hzb : z = b
  · subst b
    simp [hz]
  obtain ⟨u, hu, he⟩ := exists_iteratedDeriv_eq_secantRemainder h ha hb hzI hab
    ((Ne.symm hza) : a ≠ z) ((Ne.symm hzb) : b ≠ z)
  rw [hz, ← hte] at he
  have hform : b - f b * (b - a) / (f b - f a) - z =
      (iteratedDeriv 2 f u / (2 * deriv f t)) * ((z - a) * (z - b)) := by
    have htd : (deriv f t) * (b - a) = f b - f a :=
      (eq_div_iff (sub_ne_zero.mpr hab.symm)).mp hte
    have hfb : f b * (b - a) / (f b - f a) = f b / deriv f t := by
      rw [← htd]
      field_simp [hneq t ht, sub_ne_zero.mpr hab.symm]
    rw [hfb]
    calc
      _ = (deriv f t * (b - z) - f b) / deriv f t := by field_simp [hneq t ht]; ring
      _ = _ := by
        rw [show deriv f t * (b - z) - f b =
          iteratedDeriv 2 f u / 2 * ((z - a) * (z - b)) by linarith only [he]]
        ring
  rw [hform, abs_mul, abs_mul, abs_sub_comm z a, abs_sub_comm z b, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound u hu t ht) (by positivity)

/-- Secant iteration preserves a closed error interval and its bilinear error estimate. -/
theorem secantStep_stays_and_abs_error_le {f : ℝ → ℝ} {z r M : ℝ}
    (hf : ∀ x ∈ Icc (z - r) (z + r), ContDiffAt ℝ 2 f x) (hz : f z = 0) (hr : 0 ≤ r)
    (hsmall : r * M < 1) (hM : 0 ≤ M)
    (hne : ∀ x ∈ Icc (z - r) (z + r), deriv f x ≠ 0)
    (hbound : ∀ s ∈ Icc (z - r) (z + r), ∀ t ∈ Icc (z - r) (z + r),
      |iteratedDeriv 2 f s / (2 * deriv f t)| ≤ M) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc (z - r) (z + r) ∧ p.2 ∈ Icc (z - r) (z + r) ∧ (p.1 ≠ p.2 ∨ p.2 = z)) :
    let q := secantStep f p
    (q.1 ∈ Icc (z - r) (z + r) ∧ q.2 ∈ Icc (z - r) (z + r) ∧ (q.1 ≠ q.2 ∨ q.2 = z)) ∧
      |q.2 - z| ≤ M * |p.1 - z| * |p.2 - z| := by
  have hzI : z ∈ Icc (z - r) (z + r) := ⟨by linarith only [hr], by linarith only [hr]⟩
  have hroot : f p.2 = 0 → p.2 = z := by
    intro hzero
    by_contra hne'
    exact (abs_secantCorrection_sub_le hf hz hp.2.1 hzI hzI hne' hne hbound).1
      (hzero.trans hz.symm)
  by_cases hfz : f p.2 = 0
  · simpa only [secantStep_def, hroot hfz, hz, ite_true, sub_self, abs_zero, mul_zero,
      le_refl, or_true, and_true] using (⟨hzI, hzI⟩ :
        z ∈ Icc (z - r) (z + r) ∧ z ∈ Icc (z - r) (z + r))
  have h12 : p.1 ≠ p.2 := hp.2.2.resolve_right (fun he ↦ hfz (he ▸ hz))
  obtain ⟨hfne, he⟩ := abs_secantCorrection_sub_le hf hz hp.1 hp.2.1 hzI h12 hne hbound
  let x := p.2 - f p.2 * (p.2 - p.1) / (f p.2 - f p.1)
  have habs {y : ℝ} (hy : y ∈ Icc (z - r) (z + r)) : |y - z| ≤ r :=
    abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hxr : |x - z| ≤ r := calc
    _ ≤ M * |p.1 - z| * |p.2 - z| := he
    _ ≤ (r * M) * |p.2 - z| := by
      rw [mul_comm r M]
      gcongr
      exact habs hp.1
    _ ≤ 1 * |p.2 - z| := mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)
    _ ≤ r := by rw [one_mul]; exact habs hp.2.1
  have hx : x ∈ Icc (z - r) (z + r) := by
    obtain ⟨hl, hu⟩ := abs_le.mp hxr
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hpx : p.2 ≠ x := by
    have hcorr := div_ne_zero (mul_ne_zero hfz (sub_ne_zero.mpr h12.symm))
      (sub_ne_zero.mpr hfne.symm)
    intro hp'
    apply hcorr
    dsimp only [x] at hp'
    linarith only [hp']
  simpa only [secantStep_def, ite_eq_right hfz] using
    (⟨⟨hp.2.1, hx, Or.inl hpx⟩, he⟩ :
      (p.2 ∈ Icc (z - r) (z + r) ∧ x ∈ Icc (z - r) (z + r) ∧ (p.2 ≠ x ∨ x = z)) ∧
        |x - z| ≤ M * |p.1 - z| * |p.2 - z|)

/-- The golden ratio turns a bilinear two-step recurrence into a power bound. -/
theorem le_rpow_pow_goldenRatio_of_mul_rec {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hrec : ∀ k, u (k + 2) ≤ u k * u (k + 1)) :
    let p := (1 + Real.sqrt 5) / 2
    let E := max (u 0) ((u 1) ^ (1 / p))
    ∀ k : ℕ, u k ≤ E ^ (p ^ k) := by
  intro p E
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₂ : p ^ 2 = p + 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by positivity)
    dsimp [p]
    nlinarith only [hs]
  have hE : 0 ≤ E := (hu 0).trans (le_max_left _ _)
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero, Real.rpow_one]
    exact le_max_left _ _
  | one =>
    rw [pow_one]
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hu 1) (1 / p)) (le_max_right (u 0) _) hp.le
    have hdiv : 1 / p * p = 1 := div_mul_cancel₀ _ hp.ne'
    rw [← Real.rpow_mul (hu 1), hdiv, Real.rpow_one] at hr
    exact hr
  | more k h₀ h₁ =>
    calc
      u (k + 2) ≤ u k * u (k + 1) := hrec k
      _ ≤ E ^ (p ^ k) * E ^ (p ^ (k + 1)) :=
        mul_le_mul h₀ h₁ (hu (k + 1)) (Real.rpow_nonneg hE _)
      _ ≤ E ^ (p ^ k + p ^ (k + 1)) := Real.le_rpow_add hE _ _
      _ = E ^ (p ^ (k + 2)) := by
        rw [pow_add p k 2, hp₂, mul_add, mul_one, pow_succ p k, add_comm]

/-- **Gap 8.4.** A nonvanishing derivative and the local curvature bound imply the
golden-ratio error estimate for the secant iteration. The constant `M` is nonnegative by
`hbound` at `s = t = a`. -/
theorem secant_error_le_rpow {f : ℝ → ℝ} {z a b r M : ℝ}
    (hf : ∀ x ∈ Icc (z - r) (z + r), ContDiffAt ℝ 2 f x) (hz : f z = 0)
    (ha : a ∈ Icc (z - r) (z + r)) (hb : b ∈ Icc (z - r) (z + r)) (hab : a ≠ b)
    (hsmall : r * M < 1)
    (hne : ∀ x ∈ Icc (z - r) (z + r), deriv f x ≠ 0)
    (hbound : ∀ s ∈ Icc (z - r) (z + r), ∀ t ∈ Icc (z - r) (z + r),
      |iteratedDeriv 2 f s / (2 * deriv f t)| ≤ M) :
    let p := (1 + Real.sqrt 5) / 2
    let E := max (M * |a - z|) ((M * |b - z|) ^ (1 / p))
    let x := fun k ↦ ((secantStep f)^[k] (a, b)).1
    (∀ k : ℕ, x k ∈ Icc (z - r) (z + r) ∧ M * |x k - z| ≤ E ^ (p ^ k)) ∧
      Tendsto x atTop (nhds z) := by
  intro p T x
  have hr : 0 ≤ r := by linarith only [ha.1, ha.2]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound a ha a ha)
  let P := fun k : ℕ ↦ (secantStep f)^[k] (a, b)
  have hstep (k : ℕ) : P (k + 1) = secantStep f (P k) := Function.iterate_succ_apply' _ _ _
  have hx (k : ℕ) : x (k + 1) = (P k).2 := by
    exact congrArg Prod.fst (hstep k)
  have hstate (k : ℕ) : (P k).1 ∈ Icc (z - r) (z + r) ∧ (P k).2 ∈ Icc (z - r) (z + r) ∧
      ((P k).1 ≠ (P k).2 ∨ (P k).2 = z) := by
    induction k with
    | zero => exact ⟨ha, hb, Or.inl hab⟩
    | succ k ih => rw [hstep]; exact (secantStep_stays_and_abs_error_le hf hz hr hsmall hM
        hne hbound ih).1
  have hrec (k : ℕ) : |x (k + 2) - z| ≤ M * |x k - z| * |x (k + 1) - z| := by
    rw [hx (k + 1), hx k, hstep]
    exact (secantStep_stays_and_abs_error_le hf hz hr hsmall hM hne hbound (hstate k)).2
  have hgold := le_rpow_pow_goldenRatio_of_mul_rec (u := fun k ↦ M * |x k - z|)
    (fun _ ↦ by positivity) (fun k ↦ by
      exact (mul_le_mul_of_nonneg_left (hrec k) hM).trans_eq (by ring))
  refine ⟨fun k ↦ ⟨(hstate k).1, hgold k⟩, ?_⟩
  apply tendsto_of_abs_sub_succ_le (q := r * M) (mul_nonneg hr hM) hsmall
  intro n
  have ha' : |x n - z| ≤ r := abs_le.mpr
    ⟨by linarith only [(hstate n).1.1], by linarith only [(hstate n).1.2]⟩
  refine (hrec n).trans ?_
  rw [mul_comm r M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' hM) (abs_nonneg _)

end NASC

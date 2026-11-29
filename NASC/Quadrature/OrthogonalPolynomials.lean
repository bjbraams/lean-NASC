module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import NASC.Support.LinearAlgebra

import Mathlib.Algebra.Polynomial.Sequence
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Orthogonal polynomials and Gaussian quadrature

Moment orthogonality, Jacobi matrices, and the spectral construction of Gauss rules.
The interlacing proof uses TauCeti's Cauchy interlacing for principal submatrices and Mathlib's
characteristic roots of Hermitian matrices. The quadrature proof uses Mathlib's
degree-truncated polynomial sequence span, polynomial division, and Lagrange basis.

## Main definitions

* `NASC.HasInfiniteMomentSupport`: finite polynomial moments and infinite measure support.
* `NASC.polynomialMomentPair`: the integral of the product of two polynomials.
* `NASC.IsMonicOrthogonalSeq`: monic orthogonal polynomials of successive degrees.
* `NASC.jacobiMatrix`: symmetric tridiagonal matrix of a monic three-term recurrence.
* `NASC.IsGaussRule`: distinct nodes and exactness through degree `2 * n - 1`.

## Main results

* `NASC.existsUnique_monicOrthogonal`, `NASC.exists_monicOrthogonal_threeTerm`,
  `NASC.exists_measure_monicOrthogonal_of_threeTerm` (Favard).
* `NASC.exists_monicOrthogonal_interlacing_roots`, `NASC.monicOrthogonal_roots_mem_Ioo`.
* `NASC.charpoly_jacobiMatrix_eq`.
* `NASC.IsGaussRule.eq_nodal`, `NASC.IsGaussRule.weight_eq_integral_basis_sq`,
  `NASC.IsGaussRule.roots_and_weights`.
* `NASC.isGaussRule_of_jacobiDiagonalization` (Golub–Welsch).
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix

/-- A moment measure has all polynomial moments and has no finite set of full measure. -/
def HasInfiniteMomentSupport (μ : Measure ℝ) : Prop :=
  (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
    ∀ s : Finset ℝ, ¬(∀ᵐ x ∂μ, x ∈ s)

/-- The defining property of `HasInfiniteMomentSupport`. -/
theorem hasInfiniteMomentSupport_iff (μ : Measure ℝ) :
    HasInfiniteMomentSupport μ ↔
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧ ∀ s : Finset ℝ, ¬(∀ᵐ x ∂μ, x ∈ s) :=
  Iff.rfl

/-- A moment measure integrates every real polynomial. -/
theorem HasInfiniteMomentSupport.integrable_eval {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p : ℝ[X]) :
    Integrable (fun x ↦ p.eval x) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      exact (hp.add hq).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, eval_add])
  | monomial n c => simpa only [eval_monomial] using (hμ.1 n).const_mul c

/-- The real bilinear pairing of two polynomials under a moment measure. -/
def polynomialMomentPair (μ : Measure ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ x, p.eval x * q.eval x ∂μ

/-- The polynomial moment pairing is the integral of the product. -/
theorem polynomialMomentPair_def (μ : Measure ℝ) (p q : ℝ[X]) :
    polynomialMomentPair μ p q = ∫ x, p.eval x * q.eval x ∂μ := by
  rfl

/-- Products of two polynomial evaluations are integrable under a moment measure. -/
theorem HasInfiniteMomentSupport.integrable_eval_mul {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p q : ℝ[X]) :
    Integrable (fun x ↦ p.eval x * q.eval x) μ := by
  simpa only [eval_mul] using hμ.integrable_eval (p * q)

/-- The polynomial moment pairing is symmetric. -/
theorem polynomialMomentPair_comm (μ : Measure ℝ) (p q : ℝ[X]) :
    polynomialMomentPair μ p q = polynomialMomentPair μ q p := by
  simp only [polynomialMomentPair_def, mul_comm (p.eval _) (q.eval _)]

/-- The moment pairing respects subtraction in its first argument. -/
theorem HasInfiniteMomentSupport.polynomialMomentPair_sub_left {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p q r : ℝ[X]) :
    polynomialMomentPair μ (p - q) r =
      polynomialMomentPair μ p r - polynomialMomentPair μ q r := by
  simp only [polynomialMomentPair_def, eval_sub, sub_mul]
  exact integral_sub (hμ.integrable_eval_mul p r) (hμ.integrable_eval_mul q r)

/-- Multiplication by a constant scales the moment pairing. -/
theorem polynomialMomentPair_C_mul_left (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    polynomialMomentPair μ (C c * p) q = c * polynomialMomentPair μ p q := by
  simp only [polynomialMomentPair_def, eval_mul, eval_C, mul_assoc, integral_const_mul]

/-- The square of a nonzero polynomial has positive integral under a moment
measure with no finite set of full measure. -/
theorem HasInfiniteMomentSupport.polynomialMomentPair_self_pos {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < polynomialMomentPair μ p p := by
  classical
  rw [polynomialMomentPair_def]
  have hnonneg : 0 ≤ fun x ↦ p.eval x * p.eval x := fun x ↦ mul_self_nonneg _
  have hint := hμ.integrable_eval_mul p p
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp
    (le_antisymm h (integral_nonneg hnonneg))
  apply hμ.2 p.roots.toFinset
  filter_upwards [hz] with x hx
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact mul_self_eq_zero.mp hx

/-- Monic polynomials of successive degrees orthogonal for the given moment measure. -/
def IsMonicOrthogonalSeq (μ : Measure ℝ) (p : ℕ → ℝ[X]) : Prop :=
  (∀ n, (p n).Monic ∧ (p n).natDegree = n) ∧
    ∀ i j, i ≠ j → polynomialMomentPair μ (p i) (p j) = 0

/-- The defining property of `IsMonicOrthogonalSeq`. -/
theorem isMonicOrthogonalSeq_iff (μ : Measure ℝ) (p : ℕ → ℝ[X]) :
    IsMonicOrthogonalSeq μ p ↔ (∀ n, (p n).Monic ∧ (p n).natDegree = n) ∧
      ∀ i j, i ≠ j → polynomialMomentPair μ (p i) (p j) = 0 :=
  Iff.rfl

/-- A monic sequence spanning all lower degrees tests orthogonality against
any polynomial of degree strictly below the cutoff. -/
theorem polynomialMomentPair_eq_zero_of_degree_lt {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {n : ℕ} (p : ℕ → ℝ[X]) (u q : ℝ[X])
    (hp : ∀ i < n, (p i).Monic ∧ (p i).natDegree = i)
    (horth : ∀ i < n, polynomialMomentPair μ (p i) u = 0) (hq : q.degree < n) :
    polynomialMomentPair μ q u = 0 := by
  induction n generalizing q with
  | zero =>
      have hzero : q = 0 :=
        degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp (by exact_mod_cast hq))
      simp only [hzero, polynomialMomentPair_def, eval_zero, zero_mul, integral_zero]
  | succ n ih =>
      let r := q - C (q.coeff n) * p n
      have hpn := hp n (Nat.lt_succ_self n)
      have hpnC : (p n).coeff n = 1 :=
        (congrArg (p n).coeff hpn.2.symm).trans hpn.1.coeff_natDegree
      have hr : r.degree < n := (degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ by
        rcases hk.eq_or_lt with rfl | hk
        · simp only [r, coeff_sub, coeff_C_mul, hpnC, mul_one, sub_self]
        · dsimp only [r]
          rw [coeff_sub, coeff_C_mul,
            (degree_lt_iff_coeff_zero _ _).mp hq k (by omega),
            coeff_eq_zero_of_natDegree_lt (hpn.2.trans_lt hk), mul_zero, sub_zero]
      have hzero := ih r (fun i hi ↦ hp i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ horth i (Nat.lt_succ_of_lt hi)) hr
      simpa only [r, hμ.polynomialMomentPair_sub_left, polynomialMomentPair_C_mul_left,
        horth n (Nat.lt_succ_self n), mul_zero, sub_zero] using hzero

/-- Monicity and orthogonality against all lower degrees determine a polynomial
uniquely. -/
theorem eq_of_monic_polynomialMomentPair_eq_zero {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {n : ℕ} {p q : ℝ[X]}
    (hp : p.Monic) (hq : q.Monic) (hpD : p.natDegree = n) (hqD : q.natDegree = n)
    (hpO : ∀ r : ℝ[X], r.degree < n → polynomialMomentPair μ r p = 0)
    (hqO : ∀ r : ℝ[X], r.degree < n → polynomialMomentPair μ r q = 0) : p = q := by
  have hpd : p.degree = n := by rwa [degree_eq_natDegree hp.ne_zero, Nat.cast_inj]
  have hqd : q.degree = n := by rwa [degree_eq_natDegree hq.ne_zero, Nat.cast_inj]
  have hr : (p - q).degree < n := hpd ▸
    degree_sub_lt_left (hpd.trans hqd.symm) hp.ne_zero (hp.trans hq.symm)
  have hzero : polynomialMomentPair μ (p - q) (p - q) = 0 := by
    rw [hμ.polynomialMomentPair_sub_left,
      polynomialMomentPair_comm μ p (p - q), polynomialMomentPair_comm μ q (p - q),
      hpO _ hr, hqO _ hr, sub_self]
  by_contra h
  exact (hμ.polynomialMomentPair_self_pos (sub_ne_zero.mpr h)).ne' hzero

/-- A finite sum of polynomial evaluations can be integrated term by term in the
moment pairing. -/
theorem HasInfiniteMomentSupport.polynomialMomentPair_sum_left {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (q : ℝ[X]) :
    polynomialMomentPair μ (∑ i ∈ s, p i) q =
      ∑ i ∈ s, polynomialMomentPair μ (p i) q := by
  simp only [polynomialMomentPair_def, eval_finsetSum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ ↦ hμ.integrable_eval_mul (p i) q

/-- Subtracting the projection onto lower degrees from a monomial gives a monic
polynomial orthogonal to all lower degrees. -/
private theorem exists_monic_polynomialMomentPair_eq_zero {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = n ∧
      ∀ q : ℝ[X], q.degree < n → polynomialMomentPair μ q p = 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let p (i : ℕ) : ℝ[X] := if h : i < n then (ih i h).choose else 0
    have hp (i : ℕ) (hi : i < n) :
        (p i).Monic ∧ (p i).natDegree = i ∧
          ∀ q : ℝ[X], q.degree < i → polynomialMomentPair μ q (p i) = 0 := by
      simpa only [p, dite_eq_left hi] using (ih i hi).choose_spec
    have hd (i : ℕ) (hi : i < n) : (p i).degree = i := by
      rw [degree_eq_natDegree (hp i hi).1.ne_zero, (hp i hi).2.1]
    have horth (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
        polynomialMomentPair μ (p i) (p j) = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hp j hj).2.2 _ (by simpa only [hd i hi, Nat.cast_lt] using h)
      · rw [polynomialMomentPair_comm]
        exact (hp i hi).2.2 _ (by simpa only [hd j hj, Nat.cast_lt] using h)
    let c (i : ℕ) := polynomialMomentPair μ (X ^ n) (p i) / polynomialMomentPair μ (p i) (p i)
    let P := ∑ i ∈ Finset.range n, C (c i) * p i
    have hP : P.degree < n := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i hi ↦ ?_)
      have hi' := Finset.mem_range.mp hi
      calc
        (C (c i) * p i).degree ≤ 0 + (i : WithBot ℕ) :=
          degree_mul_le_of_le degree_C_le (hd i hi').le
        _ < n := by simpa only [zero_add, Nat.cast_lt] using hi'
    let Q := X ^ n - P
    have hQ : Q.Monic := monic_X_pow_sub hP
    have hQD : Q.natDegree = n :=
      natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt
        ((degree_X_pow (R := ℝ) n).symm ▸ hP)).trans (degree_X_pow (R := ℝ) n))
    use Q
    refine ⟨hQ, hQD, ?_⟩
    intro q hq
    refine polynomialMomentPair_eq_zero_of_degree_lt hμ p Q q
      (fun i hi ↦ ⟨(hp i hi).1, (hp i hi).2.1⟩) ?_ hq
    intro i hi
    rw [polynomialMomentPair_comm, hμ.polynomialMomentPair_sub_left,
      hμ.polynomialMomentPair_sum_left, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [polynomialMomentPair_C_mul_left, sub_eq_zero]
      exact (div_mul_cancel₀ _ (hμ.polynomialMomentPair_self_pos (hp i hi).1.ne_zero).ne').symm
    · intro j hj hji
      rw [polynomialMomentPair_C_mul_left, horth j i (Finset.mem_range.mp hj) hi hji, mul_zero]

/-- **Gap 12.1.** The sequence of monic orthogonal polynomials exists and is unique. -/
theorem existsUnique_monicOrthogonal (μ : Measure ℝ) (hμ : HasInfiniteMomentSupport μ) :
    ∃! p : ℕ → ℝ[X], IsMonicOrthogonalSeq μ p := by
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice (exists_monic_polynomialMomentPair_eq_zero hμ)
  have hseq : IsMonicOrthogonalSeq μ p := by
    refine ⟨fun n ↦ ⟨(hp n).1, (hp n).2.1⟩, fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · apply (hp j).2.2
      rwa [degree_eq_natDegree (hp i).1.ne_zero, (hp i).2.1, Nat.cast_lt]
    · rw [polynomialMomentPair_comm]
      apply (hp i).2.2
      rwa [degree_eq_natDegree (hp j).1.ne_zero, (hp j).2.1, Nat.cast_lt]
  refine ⟨p, hseq, fun q hq ↦ funext fun n ↦ ?_⟩
  exact eq_of_monic_polynomialMomentPair_eq_zero hμ (hq.1 n).1 (hp n).1 (hq.1 n).2
    (hp n).2.1 (fun r hr ↦ polynomialMomentPair_eq_zero_of_degree_lt hμ q (q n) r
      (fun i _ ↦ hq.1 i) (fun i hi ↦ hq.2 i n hi.ne) hr) (hp n).2.2

/-- The moment pairing is additive in its first argument. -/
theorem HasInfiniteMomentSupport.polynomialMomentPair_add_left {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p q r : ℝ[X]) :
    polynomialMomentPair μ (p + q) r =
      polynomialMomentPair μ p r + polynomialMomentPair μ q r := by
  simp only [polynomialMomentPair_def, eval_add, add_mul]
  exact integral_add (hμ.integrable_eval_mul p r) (hμ.integrable_eval_mul q r)

/-- Multiplication by the real coordinate is symmetric for the moment pairing. -/
theorem polynomialMomentPair_X_mul_left (μ : Measure ℝ) (p q : ℝ[X]) :
    polynomialMomentPair μ (X * p) q = polynomialMomentPair μ p (X * q) := by
  simp only [polynomialMomentPair_def, eval_mul, eval_X, mul_assoc, mul_left_comm]

/-- The degree of an element of a monic sequence is its index, also in the
extended degree that distinguishes a zero polynomial. -/
theorem IsMonicOrthogonalSeq.degree_eq {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsMonicOrthogonalSeq μ p) (n : ℕ) : (p n).degree = n := by
  rw [degree_eq_natDegree (hp.1 n).1.ne_zero, (hp.1 n).2]

/-- Every member of a monic orthogonal sequence is orthogonal to all lower-degree polynomials. -/
theorem IsMonicOrthogonalSeq.polynomialMomentPair_eq_zero {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {p : ℕ → ℝ[X]} (hp : IsMonicOrthogonalSeq μ p)
    {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) : polynomialMomentPair μ q (p n) = 0 :=
  polynomialMomentPair_eq_zero_of_degree_lt hμ p (p n) q (fun i _ ↦ hp.1 i)
    (fun i hi ↦ hp.2 i n hi.ne) hq

/-- Multiplying a member of a monic sequence by the coordinate raises the degree by one. -/
private theorem degree_X_mul_monicOrthogonal {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsMonicOrthogonalSeq μ p) (n : ℕ) : (X * p n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_mul, degree_X, hp.degree_eq]
  norm_cast
  omega

/-- The coefficient of the preceding polynomial in the coordinate multiplication
identity is given by the ratio of consecutive squared norms. -/
private theorem polynomialMomentPair_X_mul_next {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {p : ℕ → ℝ[X]} (hp : IsMonicOrthogonalSeq μ p)
    (n : ℕ) :
    polynomialMomentPair μ (X * p (n + 1)) (p n) =
      polynomialMomentPair μ (p (n + 1)) (p (n + 1)) := by
  have hm : (X * p n).Monic := monic_X.mul (hp.1 n).1
  have hd : (X * p n).degree = (p (n + 1)).degree :=
    (degree_X_mul_monicOrthogonal hp n).trans (hp.degree_eq (n + 1)).symm
  have hlt : (X * p n - p (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [← hp.degree_eq (n + 1), ← hd]
    exact degree_sub_lt_left hd hm.ne_zero (hm.trans (hp.1 (n + 1)).1.symm)
  have hz := hp.polynomialMomentPair_eq_zero hμ hlt
  rw [hμ.polynomialMomentPair_sub_left, sub_eq_zero] at hz
  rw [polynomialMomentPair_X_mul_left, polynomialMomentPair_comm μ (p (n + 1)) (X * p n)]
  exact hz

/-- The first member of a monic orthogonal sequence is one, and subtracting the
mean of the coordinate gives the linear member. -/
private theorem monicOrthogonal_zero_one {μ : Measure ℝ} (hμ : HasInfiniteMomentSupport μ)
    {p : ℕ → ℝ[X]} (hp : IsMonicOrthogonalSeq μ p) :
    p 0 = 1 ∧ p 1 = X - C (polynomialMomentPair μ (X * p 0) (p 0) /
      polynomialMomentPair μ (p 0) (p 0)) := by
  have h₀ : p 0 = 1 := eq_one_of_monic_natDegree_zero (hp.1 0).1 (hp.1 0).2
  let c := polynomialMomentPair μ (X * p 0) (p 0) / polynomialMomentPair μ (p 0) (p 0)
  refine ⟨h₀, eq_of_monic_polynomialMomentPair_eq_zero hμ (hp.1 1).1 (monic_X_sub_C c)
    (hp.1 1).2 (natDegree_X_sub_C c)
    (fun q hq ↦ hp.polynomialMomentPair_eq_zero hμ hq) ?_⟩
  intro q hq
  apply polynomialMomentPair_eq_zero_of_degree_lt hμ p (X - C c) q (fun i _ ↦ hp.1 i) ?_ hq
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rw [polynomialMomentPair_comm, hμ.polynomialMomentPair_sub_left]
  have hC : C c = C c * p 0 := by simp only [h₀, mul_one]
  have hX : X = X * p 0 := by simp only [h₀, mul_one]
  rw [hC, hX, polynomialMomentPair_C_mul_left, sub_eq_zero]
  exact (div_mul_cancel₀ _ (hμ.polynomialMomentPair_self_pos (hp.1 0).1.ne_zero).ne').symm

/-- A constant multiple of a monic polynomial of lower degree stays below the
degree cutoff, including when the multiple vanishes. -/
private theorem degree_C_mul_monicOrthogonal_lt {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsMonicOrthogonalSeq μ p) {i n : ℕ} (h : i < n) (c : ℝ) :
    (C c * p i).degree < n := by
  calc
    _ ≤ 0 + (i : WithBot ℕ) := degree_mul_le_of_le degree_C_le (hp.degree_eq i).le
    _ < n := by simpa only [zero_add, Nat.cast_lt] using h

/-- **Gap 12.2.** Multiplication by the coordinate yields the monic three-term
recurrence with strictly positive lower recurrence coefficients. -/
theorem exists_monicOrthogonal_threeTerm (μ : Measure ℝ) (hμ : HasInfiniteMomentSupport μ)
    (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < b (n + 1)) ∧ p 0 = 1 ∧
      p 1 = X - C (a 0) ∧
      ∀ n, p (n + 2) = (X - C (a (n + 1))) * p (n + 1) - C (b (n + 1)) * p n := by
  let d (j : ℕ) := polynomialMomentPair μ (p j) (p j)
  let a (j : ℕ) := polynomialMomentPair μ (X * p j) (p j) / d j
  let b (j : ℕ) := d j / d (j - 1)
  have hd (j : ℕ) : 0 < d j := hμ.polynomialMomentPair_self_pos (hp.1 j).1.ne_zero
  have h₀₁ := monicOrthogonal_zero_one hμ hp
  refine ⟨a, b, fun n ↦ div_pos (hd _) (hd _), h₀₁.1, h₀₁.2, fun n ↦ ?_⟩
  let L := C (a (n + 1)) * p (n + 1) + C (b (n + 1)) * p n
  let Q := X * p (n + 1) - L
  have hL : L.degree < (X * p (n + 1)).degree := by
    rw [degree_X_mul_monicOrthogonal hp]
    exact (degree_add_le _ _).trans_lt (max_lt
      (degree_C_mul_monicOrthogonal_lt hp (by omega) _)
      (degree_C_mul_monicOrthogonal_lt hp (by omega) _))
  have hQ : Q.Monic := (monic_X.mul (hp.1 (n + 1)).1).sub_of_left hL
  have hQD : Q.natDegree = n + 2 := natDegree_eq_of_degree_eq_some
    ((degree_sub_eq_left_of_degree_lt hL).trans (degree_X_mul_monicOrthogonal hp (n + 1)))
  have hO (j : ℕ) (hj : j < n + 2) : polynomialMomentPair μ (p j) Q = 0 := by
    rw [polynomialMomentPair_comm, hμ.polynomialMomentPair_sub_left,
      hμ.polynomialMomentPair_add_left, polynomialMomentPair_C_mul_left,
      polynomialMomentPair_C_mul_left]
    by_cases h₁ : j = n + 1
    · subst j
      rw [hp.2 n (n + 1) (by omega), mul_zero, add_zero, sub_eq_zero]
      exact (div_mul_cancel₀ _ (hd _).ne').symm
    by_cases h₂ : j = n
    · subst j
      rw [hp.2 (n + 1) n (by omega), mul_zero, zero_add, sub_eq_zero,
        polynomialMomentPair_X_mul_next hμ hp]
      have hb : b (n + 1) = d (n + 1) / d n := by simp only [b, Nat.add_sub_cancel]
      rw [hb, div_mul_cancel₀ _ (hd n).ne']
    have hj' : j < n := by omega
    have hX : polynomialMomentPair μ (X * p (n + 1)) (p j) = 0 := by
      rw [polynomialMomentPair_X_mul_left, polynomialMomentPair_comm]
      apply hp.polynomialMomentPair_eq_zero hμ
      rw [degree_X_mul_monicOrthogonal hp, Nat.cast_lt]
      omega
    rw [hX, hp.2 (n + 1) j (by omega), hp.2 n j (by omega), mul_zero, mul_zero, add_zero, sub_zero]
  have he : p (n + 2) = Q :=
    eq_of_monic_polynomialMomentPair_eq_zero hμ (hp.1 (n + 2)).1 hQ (hp.1 (n + 2)).2 hQD
      (fun q hq ↦ hp.polynomialMomentPair_eq_zero hμ hq)
      (fun q hq ↦ polynomialMomentPair_eq_zero_of_degree_lt hμ p Q q (fun j _ ↦ hp.1 j) hO hq)
  rw [he]
  simp only [Q, L, sub_mul, sub_sub]

/-- **Gap 12.2.** Favard's theorem realizes positive recurrence coefficients
by orthogonality for a probability measure with infinite moment support. -/
theorem exists_measure_monicOrthogonal_of_threeTerm (a b : ℕ → ℝ) (p : ℕ → ℝ[X])
    (hb : ∀ n, 0 < b (n + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ n, p (n + 2) = (X - C (a (n + 1))) * p (n + 1) - C (b (n + 1)) * p n) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasInfiniteMomentSupport μ ∧
      IsMonicOrthogonalSeq μ p := by
  sorry

/-- **Gap 12.3.** If `μ` is carried by `[a, b]`, every root of a monic orthogonal polynomial
lies in the open interval `(a, b)`. -/
theorem monicOrthogonal_roots_mem_Ioo (μ : Measure ℝ)
    (hμ : HasInfiniteMomentSupport μ) (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p)
    {a b : ℝ} (hI : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) :
    ∀ x ∈ (p n).roots, x ∈ Ioo a b := by
  classical
  intro r hr
  have hpne := (hp.1 n).1.ne_zero
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hr)
  have hqne : q ≠ 0 := by
    intro h
    exact hpne (by simp only [hq, h, mul_zero])
  have hdegree : n = 1 + q.natDegree := by
    rw [← (hp.1 n).2, hq, natDegree_mul (X_sub_C_ne_zero r) hqne, natDegree_X_sub_C]
  have hqd : q.degree < n := by
    rw [degree_eq_natDegree hqne, Nat.cast_lt]
    omega
  have horth := polynomialMomentPair_eq_zero_of_degree_lt hμ p (p n) q
    (fun j _ ↦ hp.1 j) (fun j hj ↦ hp.2 j n hj.ne) hqd
  let g (t : ℝ) := (t - r) * (q.eval t) ^ 2
  have hg (t : ℝ) : q.eval t * (p n).eval t = g t := by
    simp only [hq, eval_mul, eval_sub, eval_X, eval_C, pow_two, g]
    ac_rfl
  have hgi : Integrable g μ := (hμ.integrable_eval_mul q (p n)).congr (.of_forall hg)
  have hgz : (∫ t, g t ∂μ) = 0 := by simpa only [polynomialMomentPair_def, hg] using horth
  by_contra hR
  have hg_ae : g =ᵐ[μ] 0 := by
    simp only [mem_Ioo, not_and_or, not_lt] at hR
    rcases hR with h | h
    · have hpos : 0 ≤ᵐ[μ] g := hI.mono fun t ht ↦
        mul_nonneg (sub_nonneg.mpr (h.trans ht.1)) (sq_nonneg _)
      exact (integral_eq_zero_iff_of_nonneg_ae hpos hgi).mp hgz
    · have hpos : 0 ≤ᵐ[μ] fun t ↦ -g t := hI.mono fun t ht ↦ by
        dsimp only [Pi.zero_apply, g]
        rw [← neg_mul, neg_sub]
        exact mul_nonneg (sub_nonneg.mpr (ht.2.trans h)) (sq_nonneg _)
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hpos hgi.neg).mp
        (by rw [integral_neg, hgz, neg_zero])
      exact h0.mono fun t ht ↦ neg_eq_zero.mp ht
  apply hμ.2 (insert r q.roots.toFinset)
  filter_upwards [hg_ae] with t ht
  rcases mul_eq_zero.mp ht with hh | hh
  · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hh))
  · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
      (mem_roots hqne |>.mpr (sq_eq_zero_iff.mp hh)))

/-- The symmetric Jacobi matrix associated with the monic three-term recurrence. -/
def jacobiMatrix (a b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  symmTridiagonal a (fun k ↦ Real.sqrt (b k)) n

/-- The Jacobi matrix is the symmetric tridiagonal matrix with diagonal `a` and off-diagonal
`√b`. -/
theorem jacobiMatrix_eq_symmTridiagonal (a b : ℕ → ℝ) (n : ℕ) :
    jacobiMatrix a b n = symmTridiagonal a (fun k ↦ Real.sqrt (b k)) n := by
  unfold jacobiMatrix
  rfl

/-- The entries of the Jacobi matrix: `a i` on the diagonal and `√(b (i + 1))` on the two
neighbouring diagonals in row/column `i + 1`. -/
theorem jacobiMatrix_apply (a b : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    jacobiMatrix a b n i j =
      if i = j then a i.val else if i.val + 1 = j.val then Real.sqrt (b j.val)
        else if j.val + 1 = i.val then Real.sqrt (b i.val) else 0 := by
  rw [jacobiMatrix_eq_symmTridiagonal, symmTridiagonal_apply]

/-- The Jacobi characteristic matrix is tridiagonal over the polynomial ring. -/
theorem jacobiMatrix_charmatrix_eq (a b : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix a b n).charmatrix =
      symmTridiagonal (fun k ↦ X - C (a k)) (fun k ↦ -C (Real.sqrt (b k))) n := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.charmatrix_apply_eq, jacobiMatrix_apply, symmTridiagonal_apply, ite_true]
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij]
    simp only [jacobiMatrix_apply, symmTridiagonal_apply, ite_eq_right hij]
    split_ifs <;> simp only [map_zero, neg_zero]

/-- **Gap 12.4.** Determinants of successive Jacobi sections satisfy the given
three-term recurrence. -/
theorem charpoly_jacobiMatrix_eq (a b : ℕ → ℝ) (p : ℕ → ℝ[X])
    (hb : ∀ i, 0 ≤ b (i + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hp : ∀ n, p (n + 2) = (X - C (a (n + 1))) * p (n + 1) - C (b (n + 1)) * p n)
    (n : ℕ) : (jacobiMatrix a b n).charpoly = p n := by
  simp only [Matrix.charpoly, jacobiMatrix_charmatrix_eq]
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Matrix.det_fin_zero] using h₀.symm
  | one =>
    simpa only [Matrix.det_fin_one, symmTridiagonal_apply, ite_true, Fin.val_zero] using h₁.symm
  | more n hi hj =>
    rw [det_symmTridiagonal_succ_succ, hp, hi, hj, neg_sq, ← map_pow, Real.sq_sqrt (hb n)]

/-- Positivity of the lower recurrence coefficients excludes a common root
of successive monic polynomials. -/
private theorem not_common_root_of_threeTerm (a b : ℕ → ℝ) (p : ℕ → ℝ[X])
    (hb : ∀ n, 0 < b (n + 1)) (h₀ : p 0 = 1)
    (hrec : ∀ n, p (n + 2) = (X - C (a (n + 1))) * p (n + 1) - C (b (n + 1)) * p n)
    (x : ℝ) (n : ℕ) : ¬ ((p n).IsRoot x ∧ (p (n + 1)).IsRoot x) := by
  induction n with
  | zero => simp [h₀, Polynomial.IsRoot]
  | succ n ih =>
    rintro ⟨hx₁, hx₂⟩
    simp only [Polynomial.IsRoot] at hx₁ hx₂
    rw [hrec n, eval_sub, eval_mul, eval_mul, eval_C, hx₁, mul_zero, zero_sub,
      neg_eq_zero, mul_eq_zero] at hx₂
    exact ih ⟨hx₂.resolve_left (hb n).ne', hx₁⟩

/-- The roots of the characteristic polynomial of a real Hermitian matrix can be
enumerated by its increasing list of eigenvalues. -/
private theorem roots_charpoly_eq_ofFn_rev_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A.charpoly.roots =
      Multiset.ofList (List.ofFn fun i : Fin n ↦ hA.eigenvalues₀
        (i.rev.cast (Fintype.card_fin n).symm)) := by
  classical
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  have he := congrArg Finset.val (Finset.map_univ_equiv e)
  rw [Finset.map_val] at he
  -- Mathlib gives the decreasing Hermitian enumeration with multiplicity.
  rw [hA.roots_charpoly_eq_eigenvalues₀, ← he, Multiset.map_map, Fin.univ_val_map]
  rfl

/-- The finite Jacobi sections are real Hermitian. -/
private theorem jacobiMatrix_isHermitian_local (a b : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix a b n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (symmTridiagonal_isSymm _ _ _)

/-- The increasing roots of two successive Jacobi characteristic polynomials interlace. -/
private theorem jacobi_roots_interlace {a b : ℕ → ℝ} {p : ℕ → ℝ[X]}
    (hb : ∀ i, 0 < b (i + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (n : ℕ) :
    ∃ (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ),
      (p n).roots = Multiset.ofList (List.ofFn x) ∧
      (p (n + 1)).roots = Multiset.ofList (List.ofFn y) ∧
      (∀ i, y i.castSucc < x i ∧ x i < y i.succ) := by
  let hA (d : ℕ) := jacobiMatrix_isHermitian_local a b d
  let r (d : ℕ) (i : Fin d) := (hA d).eigenvalues₀ (i.rev.cast (Fintype.card_fin d).symm)
  have hroot (d : ℕ) : (p d).roots = Multiset.ofList (List.ofFn (r d)) := by
    rw [← charpoly_jacobiMatrix_eq a b p (fun j ↦ (hb j).le) h₀ h₁ hrec d]
    exact roots_charpoly_eq_ofFn_rev_eigenvalues _ (hA d)
  refine ⟨r n, r (n + 1), hroot n, hroot (n + 1), fun i ↦ ?_⟩
  have hsub : (jacobiMatrix a b (n + 1)).submatrix Fin.castSuccEmb Fin.castSuccEmb =
      jacobiMatrix a b n := by
    simp only [jacobiMatrix_eq_symmTridiagonal]
    exact symmTridiagonal_submatrix_castSucc _ _ _
  let j := i.rev.cast (Fintype.card_fin n).symm
  have he (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
      (hB_eq : B = jacobiMatrix a b n) : hB.eigenvalues₀ j = r n i := by
    subst B
    rfl
  have hsmall := he _ ((hA (n + 1)).submatrix Fin.castSuccEmb) hsub
  -- Cauchy interlacing for the leading section, in the reverse of TauCeti's decreasing order.
  have hl := (hA (n + 1)).eigenvalues₀_le_eigenvalues₀_submatrix Fin.castSuccEmb j
  have hu := (hA (n + 1)).eigenvalues₀_submatrix_le Fin.castSuccEmb j
  have hle₁ : r (n + 1) i.castSucc ≤ r n i := by
    convert hl using 1
    · apply congrArg (hA (n + 1)).eigenvalues₀
      apply Fin.ext
      simp [j, Fin.rev_castSucc, Fintype.card_fin]
    · exact hsmall.symm
  have hle₂ : r n i ≤ r (n + 1) i.succ := by
    convert hu using 1
    · exact hsmall.symm
    · apply congrArg (hA (n + 1)).eigenvalues₀
      apply Fin.ext
      simp [j, Fin.rev_succ]
  have hm (d : ℕ) (i : Fin d) : (p d).IsRoot (r d i) :=
    Polynomial.isRoot_of_mem_roots (by rw [hroot]; exact List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hne (j : Fin (n + 1)) : r n i ≠ r (n + 1) j := by
    intro he
    exact not_common_root_of_threeTerm a b p hb h₀ hrec (r n i) n
      ⟨hm n i, he ▸ hm (n + 1) j⟩
  exact ⟨hle₁.lt_of_ne (hne i.castSucc).symm, hle₂.lt_of_ne (hne i.succ)⟩

/-- **Gap 12.3.** The roots of successive monic orthogonal polynomials are real and
simple and strictly interlace (the listed roots are then strictly increasing). -/
theorem exists_monicOrthogonal_interlacing_roots (μ : Measure ℝ)
    (hμ : HasInfiniteMomentSupport μ) (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) (n : ℕ) :
    ∃ (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ),
      (p n).roots = Multiset.ofList (List.ofFn x) ∧
      (p (n + 1)).roots = Multiset.ofList (List.ofFn y) ∧
      (∀ i, y i.castSucc < x i ∧ x i < y i.succ) := by
  obtain ⟨a, b, hb, h₀, h₁, hrec⟩ := exists_monicOrthogonal_threeTerm μ hμ p hp
  exact jacobi_roots_interlace hb h₀ h₁ hrec n

/-- An $n$-node formula with distinct nodes that is exact through degree $2n-1$. -/
def IsGaussRule {n : ℕ} (μ : Measure ℝ) (x w : Fin n → ℝ) : Prop :=
  Function.Injective x ∧
    ∀ p : ℝ[X], p.natDegree < 2 * n → (∫ y, p.eval y ∂μ) = ∑ i, w i * p.eval (x i)

/-- The defining property of `IsGaussRule`. -/
theorem isGaussRule_iff {n : ℕ} (μ : Measure ℝ) (x w : Fin n → ℝ) :
    IsGaussRule μ x w ↔ Function.Injective x ∧
      ∀ p : ℝ[X], p.natDegree < 2 * n → (∫ y, p.eval y ∂μ) = ∑ i, w i * p.eval (x i) :=
  Iff.rfl

/-- **Gap 12.6.** The monic orthogonal polynomial of degree `n` is the nodal polynomial of
the nodes of an `n`-node Gauss rule. -/
theorem IsGaussRule.eq_nodal {n : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {x w : Fin n → ℝ} (h : IsGaussRule μ x w)
    (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) :
    p n = Lagrange.nodal Finset.univ x := by
  classical
  let q := Lagrange.nodal Finset.univ x
  have hqD : q.natDegree = n := by rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  have hq0 (i : Fin n) : q.eval (x i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hqO (j : ℕ) (hj : j < n) : polynomialMomentPair μ (p j) q = 0 := by
    have hdeg : (p j * q).natDegree < 2 * n := natDegree_mul_le.trans_lt (by
      rw [(hp.1 j).2, hqD]
      omega)
    have he := h.2 (p j * q) hdeg
    simpa only [polynomialMomentPair_def, eval_mul, hq0, mul_zero, Finset.sum_const_zero] using he
  exact eq_of_monic_polynomialMomentPair_eq_zero hμ (hp.1 n).1 Lagrange.nodal_monic (hp.1 n).2 hqD
    (fun r hr ↦ polynomialMomentPair_eq_zero_of_degree_lt hμ p (p n) r
      (fun j _ ↦ hp.1 j) (fun j hj ↦ hp.2 j n hj.ne) hr)
    (fun r hr ↦ polynomialMomentPair_eq_zero_of_degree_lt hμ p q r
      (fun j _ ↦ hp.1 j) hqO hr)

/-- **Gap 12.6.** The weights of a Gauss rule are the positive Christoffel numbers
`∫ ℓᵢ² dμ`, where `ℓᵢ` is the Lagrange basis polynomial of the `i`-th node. -/
theorem IsGaussRule.weight_eq_integral_basis_sq {n : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {x w : Fin n → ℝ} (h : IsGaussRule μ x w) (i : Fin n) :
    0 < w i ∧ w i = ∫ z, (Lagrange.basis Finset.univ x i).eval z ^ 2 ∂μ := by
  classical
  let B := Lagrange.basis Finset.univ x i
  have hBi : B.eval (x i) = 1 := Lagrange.eval_basis_self h.1.injOn (Finset.mem_univ i)
  have hBne : B ≠ 0 := Lagrange.basis_ne_zero h.1.injOn (Finset.mem_univ i)
  have hBD : B.natDegree = n - 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.natDegree_basis (s := Finset.univ) h.1.injOn (Finset.mem_univ i)
  have hBdeg : (B ^ 2).natDegree < 2 * n := natDegree_pow_le.trans_lt (by
    rw [hBD]
    have hi := i.isLt
    omega)
  have hW : (∫ z, B.eval z ^ 2 ∂μ) = w i := by
    simp only [← eval_pow]
    rw [h.2 _ hBdeg, Finset.sum_eq_single i]
    · rw [eval_pow, hBi, one_pow, mul_one]
    · intro j _ hj
      have hzero : B.eval (x j) = 0 := Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j)
      rw [eval_pow, hzero, zero_pow (by decide), mul_zero]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  exact ⟨hW ▸ (by simpa only [polynomialMomentPair_def, pow_two] using
    hμ.polynomialMomentPair_self_pos hBne), hW.symm⟩

/-- **Gap 12.6.** An exact Gauss rule has positive Christoffel weights and its
nodes are precisely the roots of the monic orthogonal polynomial. -/
theorem IsGaussRule.roots_and_weights {n : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {x w : Fin n → ℝ} (h : IsGaussRule μ x w)
    (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) :
    (p n).roots = Multiset.ofList (List.ofFn x) ∧ ∀ i,
      0 < w i ∧ w i = ∫ z, (Lagrange.basis Finset.univ x i).eval z ^ 2 ∂μ := by
  classical
  refine ⟨?_, h.weight_eq_integral_basis_sq hμ⟩
  rw [h.eq_nodal hμ p hp, Lagrange.nodal_eq, roots_prod _ _ Lagrange.nodal_monic.ne_zero]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Finset.val_univ_fin, List.ofFn_eq_map,
    Multiset.map_coe]

/-- The first row of a Jacobi section acts by the two available coefficients. -/
private theorem jacobiMatrix_mulVec_mk_zero {d : ℕ} (hd : 1 < d) (a b : ℕ → ℝ)
    (v : Fin d → ℝ) :
    (jacobiMatrix a b d *ᵥ v) ⟨0, by omega⟩ =
      a 0 * v ⟨0, by omega⟩ + Real.sqrt (b 1) * v ⟨1, hd⟩ := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have he (k : Fin d) : jacobiMatrix a b d i k =
      (if k = i then a 0 else 0) + (if k = j then Real.sqrt (b 1) else 0) := by
    rw [jacobiMatrix_apply]
    by_cases hki : k = i
    · subst k
      have hij : i ≠ j := by intro h; cases Nat.zero_ne_one (congrArg Fin.val h)
      simp only [ite_true, ite_eq_right hij, add_zero, i]
    · by_cases hkj : k = j
      · subst k
        simp [i, j]
      · have hk₁ : 1 ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
        have hk₂ : k.val + 1 ≠ 0 := by omega
        simp only [ite_eq_right hki, ite_eq_right (Ne.symm hki), ite_eq_right hkj]
        simp only [i, zero_add, ite_eq_right hk₁, ite_eq_right hk₂]
  -- Fold the first-row index to apply its entry expansion.
  change (jacobiMatrix a b d *ᵥ v) i = _
  simp only [Matrix.mulVec_apply_eq_sum, he, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, i, j]

/-- An interior row of a Jacobi section acts by its three coefficients. -/
private theorem jacobiMatrix_mulVec_mk_succ {d : ℕ} {r : ℕ} (hd : r + 2 < d)
    (a b : ℕ → ℝ) (v : Fin d → ℝ) :
    (jacobiMatrix a b d *ᵥ v) ⟨r + 1, by omega⟩ =
      a (r + 1) * v ⟨r + 1, by omega⟩ +
        Real.sqrt (b (r + 2)) * v ⟨r + 2, hd⟩ + Real.sqrt (b (r + 1)) * v ⟨r, by omega⟩ := by
  let i : Fin d := ⟨r + 1, by omega⟩
  let j : Fin d := ⟨r + 2, hd⟩
  let l : Fin d := ⟨r, by omega⟩
  have he (k : Fin d) : jacobiMatrix a b d i k =
      (if k = i then a (r + 1) else 0) +
        (if k = j then Real.sqrt (b (r + 2)) else 0) +
          (if k = l then Real.sqrt (b (r + 1)) else 0) := by
    rw [jacobiMatrix_apply]
    by_cases hki : k = i
    · subst k
      simp [i, j, l]
    · by_cases hkj : k = j
      · subst k
        simp [i, j, l]
      · by_cases hkl : k = l
        · subst k
          have hlt : r + 1 + 1 ≠ r := by omega
          simp [i, j, l, hlt]
        · have hk₁ : i.val + 1 ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
          have hk₂ : k.val + 1 ≠ i.val := fun h ↦ hkl (Fin.ext (by dsimp only [i, l] at h ⊢; omega))
          simp only [ite_eq_right hki, ite_eq_right (Ne.symm hki), ite_eq_right hkj,
          ite_eq_right hkl, ite_eq_right hk₁,
            ite_eq_right hk₂, zero_add]
  -- Fold the interior-row index to apply its entry expansion.
  change (jacobiMatrix a b d *ᵥ v) i = _
  simp only [Matrix.mulVec_apply_eq_sum, he, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, i, j, l]

/-- Scaling successive Jacobi eigenvector coordinates by the positive recurrence
products identifies them with the evaluations of the monic polynomials. -/
private theorem jacobi_eigenvector_mul_prod_eq_eval {n : ℕ} (a b : ℕ → ℝ) (p : ℕ → ℝ[X])
    (hb : ∀ j, 0 < b (j + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (v : Fin (n + 1) → ℝ) (x : ℝ) (hv : jacobiMatrix a b (n + 1) *ᵥ v = x • v)
    (r : ℕ) (hr : r < n + 1) :
    (∏ j ∈ Finset.range r, Real.sqrt (b (j + 1))) * v ⟨r, hr⟩ = v 0 * (p r).eval x := by
  let g (r : ℕ) := ∏ j ∈ Finset.range r, Real.sqrt (b (j + 1))
  have hg (r : ℕ) : g (r + 1) = g r * Real.sqrt (b (r + 1)) := Finset.prod_range_succ _ _
  have hvg (r : ℕ) (hr : r < n + 1) :
      (jacobiMatrix a b (n + 1) *ᵥ v) ⟨r, hr⟩ = x * v ⟨r, hr⟩ :=
    congrFun hv ⟨r, hr⟩
  induction r using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one =>
    have hh := hvg 0 (Nat.zero_lt_succ n)
    have hzero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [jacobiMatrix_mulVec_mk_zero hr, hzero] at hh
    simpa only [Finset.prod_range_one, h₁, eval_sub, eval_X, eval_C] using
      (show Real.sqrt (b 1) * v ⟨1, hr⟩ = v 0 * (x - a 0) by linear_combination hh)
  | more r ih₀ ih₁ =>
    have hh := hvg (r + 1) (by omega)
    rw [jacobiMatrix_mulVec_mk_succ hr] at hh
    have hsq : (Real.sqrt (b (r + 1))) ^ 2 = b (r + 1) := Real.sq_sqrt (hb r).le
    -- Multiply the row equation by the product for its own coordinate.
    calc
      g (r + 2) * v ⟨r + 2, hr⟩ =
          (x - a (r + 1)) * (g (r + 1) * v ⟨r + 1, by omega⟩) -
            b (r + 1) * (g r * v ⟨r, by omega⟩) := by
        rw [hg (r + 1)]
        have hmul := congrArg (g (r + 1) * ·) hh
        linear_combination hmul - Real.sqrt (b (r + 1)) *
          v ⟨r, by omega⟩ * hg r - (g r * v ⟨r, by omega⟩) * hsq
      _ = _ := by
        rw [ih₀ (by omega), ih₁ (by omega), hrec, eval_sub, eval_mul, eval_sub,
          eval_X, eval_C, eval_mul, eval_C]
        ring

/-- The characteristic roots of any positive Jacobi recurrence are simple. -/
private theorem roots_nodup_of_threeTerm {a b : ℕ → ℝ} {p : ℕ → ℝ[X]}
    (hb : ∀ i, 0 < b (i + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (n : ℕ) : (p (n + 1)).roots.Nodup := by
  obtain ⟨x, y, _, hy, hxy⟩ := jacobi_roots_interlace hb h₀ h₁ hrec n
  rw [hy]
  exact List.nodup_ofFn.mpr
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hxy i).1.trans (hxy i).2).injective

/-- A rule on the roots of a monic orthogonal polynomial that integrates all lower
degrees also integrates every polynomial of degree strictly below twice its degree. -/
private theorem isGaussRule_of_exact_degree_lt {d : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {p : ℕ → ℝ[X]} (hp : IsMonicOrthogonalSeq μ p)
    {x w : Fin d → ℝ} (hinj : Function.Injective x) (hroot : ∀ i, (p d).eval (x i) = 0)
    (hexact : ∀ q : ℝ[X], q.degree < d →
      (∫ y, q.eval y ∂μ) = ∑ i, w i * q.eval (x i)) :
    IsGaussRule μ x w := by
  refine ⟨hinj, fun q hq ↦ ?_⟩
  let r := q %ₘ p d
  let u := q /ₘ p d
  have hm := (hp.1 d).1
  have hr : r.degree < d := by rw [← hp.degree_eq d]; exact degree_modByMonic_lt _ hm
  have hqdeg : q.degree < (2 * d : ℕ) :=
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hq)
  have hu : u.degree < d := by
    by_cases h : q.degree < (p d).degree
    · simp [u, (divByMonic_eq_zero_iff hm).2 h]
    · have he := degree_add_divByMonic hm (le_of_not_gt h)
      refine lt_of_not_ge fun hh ↦ ?_
      have hl := add_le_add_right hh (p d).degree
      rw [← hp.degree_eq d, he] at hl
      apply hqdeg.not_ge
      simpa only [hp.degree_eq, two_mul, Nat.cast_add] using hl
  have he : r + p d * u = q := modByMonic_add_div _ _
  have hint : (∫ y, (p d * u).eval y ∂μ) = 0 := by
    rw [show (∫ y, (p d * u).eval y ∂μ) = polynomialMomentPair μ u (p d) by
      simp only [polynomialMomentPair_def, eval_mul, mul_comm (u.eval _)],
      hp.polynomialMomentPair_eq_zero hμ hu]
  calc
    (∫ y, q.eval y ∂μ) = (∫ y, r.eval y ∂μ) + ∫ y, (p d * u).eval y ∂μ := by
      rw [← integral_add (hμ.integrable_eval _) (hμ.integrable_eval _)]
      simp only [← eval_add, he]
    _ = ∑ i, w i * q.eval (x i) := by
      rw [hint, add_zero, hexact r hr]
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (Polynomial.eval (x i)) he
      simp only [eval_add, eval_mul, hroot, zero_mul, add_zero] at h
      rw [h]

/-- The characteristic roots of a diagonalized real Jacobi section are precisely
its diagonal entries, with multiplicity. -/
private theorem roots_eq_of_jacobiDiagonalization {n : ℕ} {a b : ℕ → ℝ} {p : ℕ → ℝ[X]}
    (hb : ∀ j, 0 < b (j + 1)) (h₀ : p 0 = 1) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (hQ : Qᵀ * Q = 1) (hx : jacobiMatrix a b (n + 1) * Q = Q * Matrix.diagonal x) :
    (p (n + 1)).roots = Multiset.ofList (List.ofFn x) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hconj : jacobiMatrix a b (n + 1) = Q * Matrix.diagonal x * Qᵀ := by
    rw [← hx, Matrix.mul_assoc, hQ', Matrix.mul_one]
  have hchar : (jacobiMatrix a b (n + 1)).charpoly = (Matrix.diagonal x).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm (Q * Matrix.diagonal x), ← Matrix.mul_assoc, hQ,
      Matrix.one_mul]
  rw [← charpoly_jacobiMatrix_eq a b p (fun j ↦ (hb j).le) h₀ h₁ hrec (n + 1),
    hchar, Matrix.charpoly_diagonal]
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (x i))]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map]
/-- Orthogonality of the Jacobi eigenvector rows gives the exact quadrature
moments for the monic orthogonal sequence up to the last row. -/
private theorem jacobiDiagonalization_exact_on_monicOrthogonal {n : ℕ} {μ : Measure ℝ}
    {a b : ℕ → ℝ} {p : ℕ → ℝ[X]} (hb : ∀ j, 0 < b (j + 1)) (h₀ : p 0 = 1)
    (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (hQ : Qᵀ * Q = 1) (hx : jacobiMatrix a b (n + 1) * Q = Q * Matrix.diagonal x)
    (hp : IsMonicOrthogonalSeq μ p) (r : Fin (n + 1)) :
    (∫ y, (p r).eval y ∂μ) = ∑ i, ((μ Set.univ).toReal * Q 0 i ^ 2) * (p r).eval (x i) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hrow : (∑ i, Q 0 i * Q r i) = if (0 : Fin (n + 1)) = r then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun A : Matrix _ _ ℝ ↦ A 0 r) hQ'
  let B := ∏ j ∈ Finset.range r.val, Real.sqrt (b (j + 1))
  have hvec (i : Fin (n + 1)) : B * Q r i = Q 0 i * (p r).eval (x i) := by
    have hv : jacobiMatrix a b (n + 1) *ᵥ (fun j ↦ Q j i) = x i • (fun j ↦ Q j i) := by
      ext j
      have he := congrArg (fun A : Matrix _ _ ℝ ↦ A j i) hx
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at he
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, mul_comm (x i)]
        using he
    exact jacobi_eigenvector_mul_prod_eq_eval a b p hb h₀ h₁ hrec _ _ hv r.val r.isLt
  calc
    _ = (μ Set.univ).toReal * B * (if (0 : Fin (n + 1)) = r then 1 else 0) := by
      by_cases hr : (0 : Fin (n + 1)) = r
      · subst r
        simp only [Fin.val_zero, h₀, eval_one, integral_const, smul_eq_mul, mul_one,
          B, Finset.prod_range_zero, ite_true, measureReal_def]
      · have hne : r.val ≠ 0 := fun h ↦ hr (Fin.ext h.symm)
        have hzero := hp.2 r.val 0 hne
        simp only [polynomialMomentPair_def, h₀, eval_one, mul_one] at hzero
        simp only [hzero, ite_eq_right hr, mul_zero]
    _ = _ := by
      rw [← hrow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        (μ Set.univ).toReal * B * (Q 0 i * Q r i) =
            (μ Set.univ).toReal * Q 0 i * (B * Q r i) := by ring
        _ = _ := by rw [hvec]; ring

/-- **Gap 12.7.** Golub--Welsch constructs an exact Gauss rule using the first
row of an orthogonal diagonalization of the Jacobi matrix. -/
theorem isGaussRule_of_jacobiDiagonalization {n : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p)
    (a b : ℕ → ℝ) (hb : ∀ j, 0 < b (j + 1)) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (hQ : Qᵀ * Q = 1) (hx : jacobiMatrix a b (n + 1) * Q = Q * Matrix.diagonal x) :
    IsGaussRule μ x (fun i ↦ (μ Set.univ).toReal * Q 0 i ^ 2) := by
  classical
  have h₀ := eq_one_of_monic_natDegree_zero (hp.1 0).1 (hp.1 0).2
  have hroots := roots_eq_of_jacobiDiagonalization hb h₀ h₁ hrec Q x hQ hx
  have hinj : Function.Injective x := by
    apply List.nodup_ofFn.mp
    simpa only [hroots, Multiset.coe_nodup] using roots_nodup_of_threeTerm hb h₀ h₁ hrec n
  have hroot (i : Fin (n + 1)) : (p (n + 1)).eval (x i) = 0 := by
    apply Polynomial.isRoot_of_mem_roots
    rw [hroots]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  apply isGaussRule_of_exact_degree_lt hμ hp hinj hroot
  let I : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ y, q.eval y ∂μ
      map_add' := fun q r ↦ by
        simpa only [eval_add] using integral_add (hμ.integrable_eval q) (hμ.integrable_eval r)
      map_smul' := fun m q ↦ by simp only [eval_smul, smul_eq_mul, RingHom.id_apply,
        integral_const_mul] }
  let D : ℝ[X] →ₗ[ℝ] ℝ :=
    ∑ i, ((μ Set.univ).toReal * Q 0 i ^ 2) • leval (x i)
  let S : Polynomial.Sequence ℝ := ⟨p, hp.degree_eq⟩
  have hEq : EqOn I D (S '' Iio (n + 1)) := by
    rintro _ ⟨r, hr, rfl⟩
    simpa only [I, D, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, leval_apply] using
      jacobiDiagonalization_exact_on_monicOrthogonal hb h₀ h₁ hrec Q x hQ hx hp ⟨r, hr⟩
  intro q hq
  -- Mathlib's polynomial sequence spans the degree-truncated submodule.
  have hspan : q ∈ Submodule.span ℝ (S '' Iio (n + 1)) := by
    rw [S.span_degreeLT (fun i _ ↦ (hp.1 i).1 ▸ isUnit_one), Polynomial.mem_degreeLT]
    exact hq
  simpa only [I, D, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, leval_apply] using LinearMap.eqOn_span hEq hspan

end NASC

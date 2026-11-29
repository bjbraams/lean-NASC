module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import NASC.Support.LinearAlgebra

/-!
# Orthogonal polynomials and quadrature

Moment orthogonality, Gaussian quadrature and its spectral construction, derivative error
formulas, and the analytic trapezoidal rule. See section 12 of the gap catalogue.
The Gauss-rule proof uses Mathlib's nodal polynomial, Lagrange basis, and integral positivity.

## Main definitions

* `NASC.HasInfiniteMomentSupport`: all polynomial moments exist and no finite set carries `μ`.
* `NASC.polynomialMomentPair`: the pairing `⟨p, q⟩ = ∫ p q dμ`.
* `NASC.IsMonicOrthogonalSeq`: a sequence of monic orthogonal polynomials of degrees `0, 1, …`.
* `NASC.jacobiMatrix`: the symmetric Jacobi matrix of a three-term recurrence.
* `NASC.IsGaussRule`: an `n`-node rule with distinct nodes, exact through degree `2n - 1`.

## Main results

* `NASC.existsUnique_monicOrthogonal`, `NASC.exists_monicOrthogonal_threeTerm`,
  `NASC.exists_measure_monicOrthogonal_of_threeTerm` (Favard).
* `NASC.exists_monicOrthogonal_interlacing_roots`, `NASC.monicOrthogonal_roots_mem_Ioo`.
* `NASC.charpoly_jacobiMatrix_eq`.
* `NASC.IsGaussRule.eq_nodal`, `NASC.IsGaussRule.weight_eq_integral_basis_sq`,
  `NASC.IsGaussRule.roots_and_weights`: Gauss nodes and Christoffel weights.
* `NASC.isGaussRule_of_jacobiDiagonalization` (Golub–Welsch).
* `NASC.exists_gauss_remainder`, `NASC.quadrature_error_eq_peanoKernel`,
  `NASC.exists_compositeTrapezoid_eulerMaclaurin`,
  `NASC.norm_trapezoid_sub_integral_le_of_analyticOnStrip`.
-/

public section

noncomputable section

namespace NASC

open Set MeasureTheory Polynomial
open scoped Matrix Interval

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

/-- **Gap 12.3.** The roots of successive monic orthogonal polynomials are real and
simple and strictly interlace (the listed roots are then strictly increasing). -/
theorem exists_monicOrthogonal_interlacing_roots (μ : Measure ℝ)
    (hμ : HasInfiniteMomentSupport μ) (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) (n : ℕ) :
    ∃ (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ),
      (p n).roots = Multiset.ofList (List.ofFn x) ∧
      (p (n + 1)).roots = Multiset.ofList (List.ofFn y) ∧
      (∀ i, y i.castSucc < x i ∧ x i < y i.succ) := by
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

/-- **Gap 12.7.** Golub--Welsch constructs an exact Gauss rule using the first
row of an orthogonal diagonalization of the Jacobi matrix. -/
theorem isGaussRule_of_jacobiDiagonalization {n : ℕ} {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p)
    (a b : ℕ → ℝ) (hb : ∀ j, 0 < b (j + 1)) (h₁ : p 1 = X - C (a 0))
    (hrec : ∀ j, p (j + 2) = (X - C (a (j + 1))) * p (j + 1) - C (b (j + 1)) * p j)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (hQ : Qᵀ * Q = 1) (hx : jacobiMatrix a b (n + 1) * Q = Q * Matrix.diagonal x) :
    IsGaussRule μ x (fun i ↦ (μ Set.univ).toReal * Q 0 i ^ 2) := by
  sorry

/-- **Gap 12.8.** The Gaussian quadrature error is a derivative at an interior point
times the squared norm of the monic orthogonal polynomial. The interval `[a, b]` carrying `μ`
is nondegenerate because `μ` has infinite support. -/
theorem exists_gauss_remainder {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    (hμ : HasInfiniteMomentSupport μ) {a b : ℝ}
    (hs : ∀ᵐ t ∂μ, t ∈ Icc a b) {x w : Fin n → ℝ} (hG : IsGaussRule μ x w)
    (p : ℕ → ℝ[X]) (hp : IsMonicOrthogonalSeq μ p) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ z ∈ Ioo a b, (∫ t, f t ∂μ) - (∑ i, w i * f (x i)) =
      (iteratedDeriv (2 * n) f z / (2 * n).factorial) * ∫ t, (p n).eval t ^ 2 ∂μ := by
  sorry

/-- **Gap 12.10.** Peano's integral error representation for a point-value quadrature
formula that is exact through degree $n$. Only `C^{n+1}` regularity on `[a, b]` is used; the
derivative in the integrand is evaluated at interior points, which carry the integral. -/
theorem quadrature_error_eq_peanoKernel {k n : ℕ} {a b : ℝ} (hab : a < b)
    (x w : Fin k → ℝ) (hx : ∀ i, x i ∈ Icc a b)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ n →
      (∑ i, w i * p.eval (x i)) = ∫ y in a..b, p.eval y)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b)) :
    let R := fun g : ℝ → ℝ ↦ (∑ i, w i * g (x i)) - ∫ y in a..b, g y
    R f = ∫ t in a..b, (R (fun y ↦ if t ≤ y then (y - t) ^ n else 0) / n.factorial) *
      iteratedDeriv (n + 1) f t := by
  sorry

/-- **Gap 12.12.** Composite Euler--Maclaurin on a uniform mesh with the
pointwise derivative remainder, for `f` of class `C^{2m+2}` on `[a, b]`; the endpoint
derivatives are one-sided (derivatives within `[a, b]`). -/
theorem exists_compositeTrapezoid_eulerMaclaurin {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (m N : ℕ) (hN : 0 < N) (hf : ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc a b)) :
    let h := (b - a) / N
    let T := h * (f a / 2 + (∑ i ∈ Finset.Ico 1 N, f (a + i * h)) + f b / 2)
    ∃ z ∈ Ioo a b, T = (∫ x in a..b, f x) +
      (∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℝ) / (2 * j).factorial * h ^ (2 * j) *
        (iteratedDerivWithin (2 * j - 1) f (Icc a b) b -
          iteratedDerivWithin (2 * j - 1) f (Icc a b) a)) +
      (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial * h ^ (2 * m + 2) *
        (b - a) * iteratedDeriv (2 * m + 2) f z := by
  sorry

/-- **Gap 12.14.** Bounded holomorphy on a strip gives the analytic periodic
trapezoidal error bound. -/
theorem norm_trapezoid_sub_integral_le_of_analyticOnStrip
    (f : ℂ → ℂ) {a M : ℝ} (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < a}) (hM : ∀ z, |z.im| < a → ‖f z‖ ≤ M)
    (hper : Function.Periodic (fun x : ℝ ↦ f x) (2 * Real.pi))
    (N : ℕ) (hN : 0 < N) :
    let h := 2 * Real.pi / N
    ‖h • (∑ j : Fin N, f ((j.val : ℝ) * h)) -
      ∫ x in (0 : ℝ)..(2 * Real.pi), f (x : ℂ)‖ ≤ 4 * Real.pi * M / (Real.exp (a * N) - 1) := by
  sorry

end NASC

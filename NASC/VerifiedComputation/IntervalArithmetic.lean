module

public import NASC.FloatingPoint.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Interval arithmetic

Exact endpoint arithmetic, the inclusion theorem for expression trees, and outward rounding.
The interval width estimate uses Mathlib's Lipschitz bound on compact convex sets.

## Main definitions

* `NASC.intervalCorners op X Y`: the four endpoint values of a binary operation.
* `NASC.intervalBox X`, `NASC.intervalMatrix J`: boxes of vectors and matrices.
* `NASC.IntervalExpr`: interval expression trees, with an evaluation, enclosure, admissibility
  predicate, and variable occurrences.

## Main results

* `NASC.image2_eq_Icc_intervalCorners`: exact ranges from the corner values.
* `NASC.IntervalExpr.range_subset_enclosure`: the fundamental theorem of interval arithmetic.
* `NASC.IntervalExpr.exists_enclosure_width_le`: linear width of the natural extension.
* `NASC.FloatingPointFormat.exists_least_outwardInterval`: outward rounding.
-/

public section

noncomputable section

namespace NASC

open Set
open scoped Matrix Interval NNReal

/-- The four possible evaluations of a binary operation on endpoint pairs. -/
def intervalCorners (op : ℝ → ℝ → ℝ) (X Y : NonemptyInterval ℝ) : Finset ℝ :=
  {op X.fst Y.fst, op X.fst Y.snd, op X.snd Y.fst, op X.snd Y.snd}

/-- The defining formula for the corner values. -/
theorem intervalCorners_def (op : ℝ → ℝ → ℝ) (X Y : NonemptyInterval ℝ) :
    intervalCorners op X Y = {op X.fst Y.fst, op X.fst Y.snd, op X.snd Y.fst, op X.snd Y.snd} := by
  unfold intervalCorners
  rfl

/-- For a continuous binary operation on a rectangle, the corner values determine the
range if each coordinate section takes values between its two endpoint evaluations. -/
theorem image2_eq_Icc_intervalCorners_of_mem_uIcc (op : ℝ → ℝ → ℝ) (X Y : NonemptyInterval ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ ↦ op p.1 p.2) ((X : Set ℝ) ×ˢ (Y : Set ℝ)))
    (hleft : ∀ x ∈ X, ∀ y ∈ Y, op x y ∈ [[op X.fst y, op X.snd y]])
    (hright : ∀ x ∈ X, ∀ y ∈ Y, op x y ∈ [[op x Y.fst, op x Y.snd]]) :
    Set.image2 op (X : Set ℝ) (Y : Set ℝ) =
      Icc (sInf (↑(intervalCorners op X Y) : Set ℝ))
        (sSup (↑(intervalCorners op X Y) : Set ℝ)) := by
  classical
  let C := intervalCorners op X Y
  let R := Set.image2 op (X : Set ℝ) (Y : Set ℝ)
  have hx₁ : X.fst ∈ X := ⟨le_rfl, X.fst_le_snd⟩
  have hx₂ : X.snd ∈ X := ⟨X.fst_le_snd, le_rfl⟩
  have hy₁ : Y.fst ∈ Y := ⟨le_rfl, Y.fst_le_snd⟩
  have hy₂ : Y.snd ∈ Y := ⟨Y.fst_le_snd, le_rfl⟩
  have hmem (z : ℝ) : z ∈ C ↔ z = op X.fst Y.fst ∨ z = op X.fst Y.snd ∨
      z = op X.snd Y.fst ∨ z = op X.snd Y.snd := by
    simp only [C, intervalCorners, Finset.mem_insert, Finset.mem_singleton]
  have hC : C.Nonempty := ⟨_, (hmem _).mpr (Or.inl rfl)⟩
  have hCR : (C : Set ℝ) ⊆ R := by
    intro z hz
    rcases (hmem z).mp (Finset.mem_coe.mp hz) with rfl | rfl | rfl | rfl
    · exact ⟨_, hx₁, _, hy₁, rfl⟩
    · exact ⟨_, hx₁, _, hy₂, rfl⟩
    · exact ⟨_, hx₂, _, hy₁, rfl⟩
    · exact ⟨_, hx₂, _, hy₂, rfl⟩
  have hpre : IsPreconnected R := by
    dsimp only [R]
    rw [← Set.image_prod]
    exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ hc
  have hlo := C.isLeast_min' hC
  have hhi := C.isGreatest_max' hC
  rw [hlo.csInf_eq, hhi.csSup_eq]
  refine Subset.antisymm ?_ (hpre.ordConnected.out (hCR hlo.1) (hCR hhi.1))
  rintro z ⟨x, hx, y, hy, rfl⟩
  have hcorner {z : ℝ} (hz : z ∈ C) : z ∈ Icc (C.min' hC) (C.max' hC) :=
    ⟨hlo.2 (Finset.mem_coe.mpr hz), hhi.2 (Finset.mem_coe.mpr hz)⟩
  refine uIcc_subset_Icc ?_ ?_ (hleft x hx y hy)
  · apply uIcc_subset_Icc _ _ (hright _ hx₁ _ hy)
    · exact hcorner ((hmem _).mpr (Or.inl rfl))
    · exact hcorner ((hmem _).mpr (Or.inr (Or.inl rfl)))
  · apply uIcc_subset_Icc _ _ (hright _ hx₂ _ hy)
    · exact hcorner ((hmem _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    · exact hcorner ((hmem _).mpr (Or.inr (Or.inr (Or.inr rfl))))

/-- **Gap 7.1.** Addition, subtraction, multiplication and admissible division have
exact ranges given by the smallest and largest corner values. -/
theorem image2_eq_Icc_intervalCorners (op : ℝ → ℝ → ℝ) (X Y : NonemptyInterval ℝ)
    (hop : op = (· + ·) ∨ op = (· - ·) ∨ op = (· * ·) ∨ op = (· / ·) ∧ 0 ∉ Y) :
    Set.image2 op (X : Set ℝ) (Y : Set ℝ) =
      Icc (sInf (↑(intervalCorners op X Y) : Set ℝ))
        (sSup (↑(intervalCorners op X Y) : Set ℝ)) := by
  have hmul {a b t c : ℝ} (ht : t ∈ Icc a b) : t * c ∈ [[a * c, b * c]] := by
    rcases le_total 0 c with hc | hc
    · exact Icc_subset_uIcc ⟨mul_le_mul_of_nonneg_right ht.1 hc,
        mul_le_mul_of_nonneg_right ht.2 hc⟩
    · exact Icc_subset_uIcc' ⟨mul_le_mul_of_nonpos_right ht.2 hc,
        mul_le_mul_of_nonpos_right ht.1 hc⟩
  rcases hop with rfl | rfl | rfl | ⟨rfl, hY⟩
  · refine image2_eq_Icc_intervalCorners_of_mem_uIcc _ X Y
      (continuous_fst.add continuous_snd).continuousOn ?_ ?_
    · exact fun _ hx y _ ↦ Icc_subset_uIcc ⟨add_le_add_left hx.1 y, add_le_add_left hx.2 y⟩
    · exact fun x _ _ hy ↦ Icc_subset_uIcc ⟨add_le_add_right hy.1 x, add_le_add_right hy.2 x⟩
  · refine image2_eq_Icc_intervalCorners_of_mem_uIcc _ X Y
      (continuous_fst.sub continuous_snd).continuousOn ?_ ?_
    · exact fun _ hx y _ ↦ Icc_subset_uIcc ⟨sub_le_sub_right hx.1 y, sub_le_sub_right hx.2 y⟩
    · exact fun x _ _ hy ↦ Icc_subset_uIcc' ⟨sub_le_sub_left hy.2 x, sub_le_sub_left hy.1 x⟩
  · refine image2_eq_Icc_intervalCorners_of_mem_uIcc _ X Y
      (continuous_fst.mul continuous_snd).continuousOn ?_ ?_
    · exact fun _ hx _ _ ↦ hmul hx
    · exact fun x _ y hy ↦ by simpa only [mul_comm x] using hmul (t := y) (c := x) hy
  · have hnonzero {y : ℝ} (hy : y ∈ Y) : y ≠ 0 := fun h ↦ hY (h ▸ hy)
    refine image2_eq_Icc_intervalCorners_of_mem_uIcc _ X Y
      (continuous_fst.continuousOn.div continuous_snd.continuousOn
        (fun _ hp ↦ hnonzero hp.2)) ?_ ?_
    · exact fun _ hx _ _ ↦ by simpa only [div_eq_mul_inv] using hmul hx
    · intro x _ y hy
      have hInv : y⁻¹ ∈ Icc Y.snd⁻¹ Y.fst⁻¹ := by
        rcases lt_or_ge Y.snd 0 with hn | hn
        · have hy₀ := hy.2.trans_lt hn
          exact ⟨(inv_le_inv_of_neg hn hy₀).mpr hy.2,
            (inv_le_inv_of_neg hy₀ (Y.fst_le_snd.trans_lt hn)).mpr hy.1⟩
        · have hl : 0 < Y.fst := lt_of_not_ge fun h ↦ hY ⟨h, hn⟩
          have hy₀ := hl.trans_le hy.1
          exact ⟨(inv_le_inv₀ (hy₀.trans_le hy.2) hy₀).mpr hy.2,
            (inv_le_inv₀ hy₀ hl).mpr hy.1⟩
      simpa only [div_eq_mul_inv, mul_comm x, uIcc_comm] using hmul (c := x) hInv

/-- The product box of a family of real intervals. -/
def intervalBox {ι : Type*} (X : ι → NonemptyInterval ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ (X i : Set ℝ)

/-- An interval box is the Cartesian product of its coordinate intervals. -/
theorem intervalBox_def {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    intervalBox X = Set.univ.pi fun i ↦ (X i : Set ℝ) := by
  unfold intervalBox
  rfl

/-- Membership in a product box is coordinatewise membership. -/
@[simp] theorem mem_intervalBox {ι : Type*} {X : ι → NonemptyInterval ℝ} {x : ι → ℝ} :
    x ∈ intervalBox X ↔ ∀ i, x i ∈ X i := by
  simp only [intervalBox, Set.mem_univ_pi, SetLike.mem_coe]

/-- The lower corner of a box lies in the box. -/
theorem fst_mem_intervalBox {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ (X i).fst) ∈ intervalBox X :=
  mem_intervalBox.mpr fun i ↦ ⟨le_rfl, (X i).fst_le_snd⟩

/-- A matrix box, expressing independent entrywise interval bounds. -/
def intervalMatrix {m n : Type*} (J : m → n → NonemptyInterval ℝ) : Set (Matrix m n ℝ) :=
  {A | ∀ i j, A i j ∈ J i j}

/-- Membership in a matrix box is entrywise membership. -/
@[simp] theorem mem_intervalMatrix {m n : Type*} {J : m → n → NonemptyInterval ℝ}
    {A : Matrix m n ℝ} : A ∈ intervalMatrix J ↔ ∀ i j, A i j ∈ J i j := by
  unfold intervalMatrix
  exact Iff.rfl

/-- The four binary operations of interval expressions. -/
inductive IntervalExpr.BinOp
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division; its divisor enclosure must avoid zero. -/
  | div

/-- The real operation denoted by a binary operation symbol. -/
def IntervalExpr.BinOp.eval : IntervalExpr.BinOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

/-- The operation `add` is addition. -/
@[simp] theorem IntervalExpr.BinOp.eval_add (a b : ℝ) : BinOp.add.eval a b = a + b := by
  unfold IntervalExpr.BinOp.eval
  rfl

/-- The operation `sub` is subtraction. -/
@[simp] theorem IntervalExpr.BinOp.eval_sub (a b : ℝ) : BinOp.sub.eval a b = a - b := by
  unfold IntervalExpr.BinOp.eval
  rfl

/-- The operation `mul` is multiplication. -/
@[simp] theorem IntervalExpr.BinOp.eval_mul (a b : ℝ) : BinOp.mul.eval a b = a * b := by
  unfold IntervalExpr.BinOp.eval
  rfl

/-- The operation `div` is division. -/
@[simp] theorem IntervalExpr.BinOp.eval_div (a b : ℝ) : BinOp.div.eval a b = a / b := by
  unfold IntervalExpr.BinOp.eval
  rfl

/-- An interval expression records the operation graph and the domain of each division
and unary primitive. -/
inductive IntervalExpr (ι : Type*)
  /-- The variable with index `i`. -/
  | var (i : ι)
  /-- A real constant. -/
  | const (x : ℝ)
  /-- A binary operation applied to two subexpressions. -/
  | bin (op : IntervalExpr.BinOp) (a b : IntervalExpr ι)
  /-- A unary primitive `f`, with its domain, applied to a subexpression. -/
  | unary (f : ℝ → ℝ) (domain : Set ℝ) (a : IntervalExpr ι)

namespace IntervalExpr

variable {ι : Type*}

/-- Scalar evaluation. The admissibility predicate supplies the required domain
checks when this total Lean function is used. -/
def eval (x : ι → ℝ) : IntervalExpr ι → ℝ
  | .var i => x i
  | .const z => z
  | .bin op a b => op.eval (a.eval x) (b.eval x)
  | .unary f _ a => f (a.eval x)

/-- A variable evaluates to its coordinate. -/
@[simp] theorem eval_var (x : ι → ℝ) (i : ι) : (var i).eval x = x i := by
  rw [eval]

/-- A constant evaluates to itself. -/
@[simp] theorem eval_const (x : ι → ℝ) (z : ℝ) : (const z : IntervalExpr ι).eval x = z := by
  rw [eval]

/-- A binary operation evaluates its operands. -/
@[simp] theorem eval_bin (x : ι → ℝ) (op : BinOp) (a b : IntervalExpr ι) :
    (bin op a b).eval x = op.eval (a.eval x) (b.eval x) := by
  rw [eval]

/-- A unary primitive is applied to the value of its operand. -/
@[simp] theorem eval_unary (x : ι → ℝ) (f : ℝ → ℝ) (domain : Set ℝ) (a : IntervalExpr ι) :
    (unary f domain a).eval x = f (a.eval x) := by
  rw [eval]

/-- Natural range extension. Each occurrence of a variable ranges independently.
Admissibility ensures the exact intermediate sets are compact intervals. -/
def enclosure (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Set ℝ
  | .var i => X i
  | .const z => {z}
  | .bin op a b => image2 op.eval (a.enclosure X) (b.enclosure X)
  | .unary f _ a => f '' a.enclosure X

/-- The enclosure of a variable is its interval. -/
@[simp] theorem enclosure_var (X : ι → NonemptyInterval ℝ) (i : ι) :
    (var i).enclosure X = X i := by
  rw [enclosure]

/-- The enclosure of a constant is a singleton. -/
@[simp] theorem enclosure_const (X : ι → NonemptyInterval ℝ) (z : ℝ) :
    (const z : IntervalExpr ι).enclosure X = {z} := by
  rw [enclosure]

/-- The enclosure of a binary operation is the image of the operand enclosures. -/
@[simp] theorem enclosure_bin (X : ι → NonemptyInterval ℝ) (op : BinOp) (a b : IntervalExpr ι) :
    (bin op a b).enclosure X = image2 op.eval (a.enclosure X) (b.enclosure X) := by
  rw [enclosure]

/-- The enclosure of a unary primitive is the image of the operand enclosure. -/
@[simp] theorem enclosure_unary (X : ι → NonemptyInterval ℝ) (f : ℝ → ℝ) (domain : Set ℝ)
    (a : IntervalExpr ι) : (unary f domain a).enclosure X = f '' a.enclosure X := by
  rw [enclosure]

/-- Every division avoids zero and unary primitives are continuous on the enclosing domain. -/
def Admissible (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Prop
  | .var _ | .const _ => True
  | .bin op a b => a.Admissible X ∧ b.Admissible X ∧ (op = .div → 0 ∉ b.enclosure X)
  | .unary f domain a =>
    a.Admissible X ∧ a.enclosure X ⊆ domain ∧ ContinuousOn f domain

/-- Variables are admissible. -/
@[simp] theorem admissible_var (X : ι → NonemptyInterval ℝ) (i : ι) : (var i).Admissible X :=
  trivial

/-- Constants are admissible. -/
@[simp] theorem admissible_const (X : ι → NonemptyInterval ℝ) (z : ℝ) :
    (const z : IntervalExpr ι).Admissible X :=
  trivial

/-- A binary operation is admissible when its operands are and a divisor avoids zero. -/
@[simp] theorem admissible_bin (X : ι → NonemptyInterval ℝ) (op : BinOp) (a b : IntervalExpr ι) :
    (bin op a b).Admissible X ↔
      a.Admissible X ∧ b.Admissible X ∧ (op = .div → 0 ∉ b.enclosure X) := by
  rw [Admissible]

/-- A unary primitive is admissible when its operand is, the operand enclosure lies in the
domain, and the primitive is continuous on the domain. -/
@[simp] theorem admissible_unary (X : ι → NonemptyInterval ℝ) (f : ℝ → ℝ) (domain : Set ℝ)
    (a : IntervalExpr ι) :
    (unary f domain a).Admissible X ↔
      a.Admissible X ∧ a.enclosure X ⊆ domain ∧ ContinuousOn f domain := by
  rw [Admissible]

/-- Occurrences of variables, with multiplicity. -/
def variableOccurrences : IntervalExpr ι → List ι
  | .var i => [i]
  | .const _ => []
  | .bin _ a b => a.variableOccurrences ++ b.variableOccurrences
  | .unary _ _ a => a.variableOccurrences

/-- A variable occurs once. -/
@[simp] theorem variableOccurrences_var (i : ι) : (var i).variableOccurrences = [i] := by
  rw [variableOccurrences]

/-- A constant has no variable occurrences. -/
@[simp] theorem variableOccurrences_const (z : ℝ) :
    (const z : IntervalExpr ι).variableOccurrences = [] := by
  rw [variableOccurrences]

/-- The occurrences of a binary operation are those of its operands. -/
@[simp] theorem variableOccurrences_bin (op : BinOp) (a b : IntervalExpr ι) :
    (bin op a b).variableOccurrences = a.variableOccurrences ++ b.variableOccurrences := by
  rw [variableOccurrences]

/-- The occurrences of a unary primitive are those of its operand. -/
@[simp] theorem variableOccurrences_unary (f : ℝ → ℝ) (domain : Set ℝ) (a : IntervalExpr ι) :
    (unary f domain a).variableOccurrences = a.variableOccurrences := by
  rw [variableOccurrences]

/-- Evaluation of a point in the box belongs to the natural enclosure. -/
theorem eval_mem_enclosure (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ} {x : ι → ℝ}
    (hx : x ∈ intervalBox X) : e.eval x ∈ e.enclosure X := by
  induction e with
  | var i => exact mem_intervalBox.mp hx i
  | const t => exact Set.mem_singleton t
  | bin op a b ha hb => exact ⟨a.eval x, ha, b.eval x, hb, rfl⟩
  | unary f domain a ha => exact ⟨a.eval x, ha, rfl⟩

/-- A smaller box preserves admissibility and shrinks the associated enclosure. -/
theorem admissible_enclosure_mono (e : IntervalExpr ι) {X Y : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) (hYX : ∀ i, Y i ≤ X i) :
    e.Admissible Y ∧ e.enclosure Y ⊆ e.enclosure X := by
  induction e with
  | var i => exact ⟨trivial, NonemptyInterval.coe_subset_coe.mpr (hYX i)⟩
  | const t => exact ⟨trivial, Subset.rfl⟩
  | bin op a b ha hb =>
    have ha' := ha h.1
    have hb' := hb h.2.1
    exact ⟨⟨ha'.1, hb'.1, fun hop hy ↦ h.2.2 hop (hb'.2 hy)⟩, image2_subset ha'.2 hb'.2⟩
  | unary f domain a ha =>
    have ha' := ha h.1
    exact ⟨⟨ha'.1, ha'.2.trans h.2.1, h.2.2⟩, image_mono ha'.2⟩

/-- Evaluation depends only on the entries of the variables occurring in the expression. -/
theorem eval_eq_of_eqOn_occurrences (e : IntervalExpr ι) {x y : ι → ℝ}
    (h : ∀ i ∈ e.variableOccurrences, x i = y i) : e.eval x = e.eval y := by
  induction e with
  | var i => exact h i List.mem_cons_self
  | const t => rfl
  | bin op a b ha hb =>
    exact congrArg₂ op.eval
      (ha fun i hi ↦ h i (List.mem_append_left _ hi))
      (hb fun i hi ↦ h i (List.mem_append_right _ hi))
  | unary f domain a ha => exact congrArg f (ha h)

/-- Independent subexpressions can realize any pair from their respective enclosures together. -/
theorem image2_enclosure_subset_range {a b : IntervalExpr ι} {X : ι → NonemptyInterval ℝ}
    (op : ℝ → ℝ → ℝ) (hd : a.variableOccurrences.Disjoint b.variableOccurrences)
    (ha : a.enclosure X ⊆ a.eval '' intervalBox X)
    (hb : b.enclosure X ⊆ b.eval '' intervalBox X) :
    image2 op (a.enclosure X) (b.enclosure X) ⊆
      (fun x ↦ op (a.eval x) (b.eval x)) '' intervalBox X := by
  classical
  rintro t ⟨r, hr, s, hs, rfl⟩
  obtain ⟨x, hx, rfl⟩ := ha hr
  obtain ⟨y, hy, rfl⟩ := hb hs
  let z := fun i ↦ if i ∈ a.variableOccurrences then x i else y i
  have hz : z ∈ intervalBox X := by
    refine mem_intervalBox.mpr fun i ↦ ?_
    by_cases hi : i ∈ a.variableOccurrences
    · simpa only [z, ite_eq_left hi] using mem_intervalBox.mp hx i
    · simpa only [z, ite_eq_right hi] using mem_intervalBox.mp hy i
  have haz : a.eval z = a.eval x :=
    a.eval_eq_of_eqOn_occurrences fun i hi ↦ ite_eq_left hi
  have hbz : b.eval z = b.eval y :=
    b.eval_eq_of_eqOn_occurrences fun i hi ↦ ite_eq_right fun ha' ↦ List.disjoint_left.mp hd ha' hi
  exact ⟨z, hz, congrArg₂ op haz hbz⟩

/-- An enclosure of an expression is attained on the box when each variable occurs at most once. -/
theorem enclosure_subset_range_of_nodup (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ}
    (h : e.variableOccurrences.Nodup) :
    e.enclosure X ⊆ e.eval '' intervalBox X := by
  classical
  induction e with
  | var i =>
    intro t ht
    refine ⟨Function.update (fun j ↦ (X j).fst) i t, mem_intervalBox.mpr fun j ↦ ?_,
      Function.update_self ..⟩
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, ← SetLike.mem_coe]
      simpa only [enclosure] using ht
    · rw [Function.update_of_ne hj]
      exact ⟨le_rfl, (X j).fst_le_snd⟩
  | const t =>
    rintro s (rfl : s = t)
    exact ⟨fun i ↦ (X i).fst, fst_mem_intervalBox X, rfl⟩
  | bin op a b ha hb =>
    have hs := List.nodup_append'.mp h
    exact image2_enclosure_subset_range op.eval hs.2.2 (ha hs.1) (hb hs.2.1)
  | unary f domain a ha =>
    rintro s ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ha h ht
    exact ⟨x, hx, rfl⟩

/-- The natural interval extension encloses the range of an expression on the box. -/
theorem image_eval_subset_enclosure (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ) :
    e.eval '' intervalBox X ⊆ e.enclosure X := by
  rintro y ⟨x, hx, rfl⟩
  exact e.eval_mem_enclosure hx

/-- The natural interval extension is exact for an expression with no repeated variable. -/
theorem enclosure_eq_image_eval_of_nodup (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.variableOccurrences.Nodup) : e.enclosure X = e.eval '' intervalBox X :=
  (e.enclosure_subset_range_of_nodup h).antisymm (e.image_eval_subset_enclosure X)

/-- **Gap 7.3.** The natural interval extension encloses the range, is inclusion isotone,
and is exact for expressions with no repeated variable. -/
theorem range_subset_enclosure (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) :
    e.eval '' intervalBox X ⊆ e.enclosure X ∧
      (∀ Y : ι → NonemptyInterval ℝ, (∀ i, Y i ≤ X i) →
        e.Admissible Y ∧ e.enclosure Y ⊆ e.enclosure X) ∧
      (e.variableOccurrences.Nodup → e.enclosure X = e.eval '' intervalBox X) :=
  ⟨e.image_eval_subset_enclosure X, fun _ hYX ↦ e.admissible_enclosure_mono h hYX,
    e.enclosure_eq_image_eval_of_nodup X⟩

/-- Each unary primitive is Lipschitz on the enclosure of its argument. This predicate
contains no domain tests; those are supplied by `IntervalExpr.Admissible`. -/
def LipschitzOnEnclosures (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Prop
  | .var _ | .const _ => True
  | .bin _ a b => a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X
  | .unary f _ a =>
    a.LipschitzOnEnclosures X ∧ ∃ L, LipschitzOnWith L f (a.enclosure X)

/-- Variables satisfy the Lipschitz condition. -/
@[simp] theorem lipschitzOnEnclosures_var (X : ι → NonemptyInterval ℝ) (i : ι) :
    (var i).LipschitzOnEnclosures X :=
  trivial

/-- Constants satisfy the Lipschitz condition. -/
@[simp] theorem lipschitzOnEnclosures_const (X : ι → NonemptyInterval ℝ) (z : ℝ) :
    (const z : IntervalExpr ι).LipschitzOnEnclosures X :=
  trivial

/-- A binary operation satisfies the Lipschitz condition when its operands do. -/
@[simp] theorem lipschitzOnEnclosures_bin (X : ι → NonemptyInterval ℝ) (op : BinOp)
    (a b : IntervalExpr ι) :
    (bin op a b).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ b.LipschitzOnEnclosures X := by
  rw [LipschitzOnEnclosures]

/-- A unary primitive satisfies the Lipschitz condition when its operand does and the
primitive is Lipschitz on the operand enclosure. -/
@[simp] theorem lipschitzOnEnclosures_unary (X : ι → NonemptyInterval ℝ) (f : ℝ → ℝ)
    (domain : Set ℝ) (a : IntervalExpr ι) :
    (unary f domain a).LipschitzOnEnclosures X ↔
      a.LipschitzOnEnclosures X ∧ ∃ L, LipschitzOnWith L f (a.enclosure X) := by
  rw [LipschitzOnEnclosures]

/-- An interval operation is smooth on a product on which any divisor avoids zero. -/
theorem BinOp.contDiffOn_eval_prod (op : BinOp) (s t : Set ℝ)
    (h : op = .div → 0 ∉ t) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ op.eval p.1 p.2) (s ×ˢ t) := by
  cases op with
  | add => simpa only [BinOp.eval_add] using
      (contDiff_fst.add contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2)).contDiffOn
  | sub => simpa only [BinOp.eval_sub] using
      (contDiff_fst.sub contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2)).contDiffOn
  | mul => simpa only [BinOp.eval_mul] using
      (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2)).contDiffOn
  | div =>
    simp only [BinOp.eval_div]
    have hfst : ContDiffOn ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) (s ×ˢ t) := contDiff_fst.contDiffOn
    have hsnd : ContDiffOn ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) (s ×ˢ t) := contDiff_snd.contDiffOn
    exact hfst.div hsnd (fun p hp hzero ↦ h rfl (hzero ▸ hp.2))

/-- On an admissible box all intermediate enclosures are compact intervals. -/
theorem isCompact_isPreconnected_enclosure (e : IntervalExpr ι)
    {X : ι → NonemptyInterval ℝ} (h : e.Admissible X) :
    IsCompact (e.enclosure X) ∧ IsPreconnected (e.enclosure X) := by
  induction e with
  | var i =>
    rw [enclosure_var, NonemptyInterval.coe_def]
    exact ⟨isCompact_Icc, isPreconnected_Icc⟩
  | const z =>
    rw [enclosure_const]
    exact ⟨isCompact_singleton, isPreconnected_singleton⟩
  | bin op a b iha ihb =>
    obtain ⟨hca, hpa⟩ := iha h.1
    obtain ⟨hcb, hpb⟩ := ihb h.2.1
    have hc := (op.contDiffOn_eval_prod (a.enclosure X) (b.enclosure X) h.2.2).continuousOn
    rw [enclosure_bin, ← image_prod]
    exact ⟨(hca.prod hcb).image_of_continuousOn hc, (hpa.prod hpb).image _ hc⟩
  | unary f domain a ih =>
    obtain ⟨hc, hp⟩ := ih h.1
    rw [enclosure_unary]
    exact ⟨hc.image_of_continuousOn (h.2.2.mono h.2.1), hp.image _ (h.2.2.mono h.2.1)⟩

/-- The diameter of a two-argument image is bounded using a Lipschitz constant on the
product of the reference sets and the diameters of the smaller sets. -/
theorem diam_image2_le_of_lipschitzOnWith {K : ℝ≥0} {f : ℝ → ℝ → ℝ}
    {s t u v : Set ℝ} (hf : LipschitzOnWith K (fun p : ℝ × ℝ ↦ f p.1 p.2) (s ×ˢ t))
    (hu : u ⊆ s) (hv : v ⊆ t) (hbu : Bornology.IsBounded u) (hbv : Bornology.IsBounded v)
    {r : ℝ} (hr : 0 ≤ r) (hdu : Metric.diam u ≤ r) (hdv : Metric.diam v ≤ r) :
    Metric.diam (image2 f u v) ≤ K * r := by
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg K.coe_nonneg hr)
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
  have hdist : dist ((a, b) : ℝ × ℝ) (c, d) ≤ r := by
    exact max_le (Metric.dist_le_diam_of_mem hbu ha hc |>.trans hdu)
      (Metric.dist_le_diam_of_mem hbv hb hd |>.trans hdv)
  exact (hf.dist_le_mul (a, b) ⟨hu ha, hv hb⟩ (c, d) ⟨hu hc, hv hd⟩).trans
    (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

/-- The natural interval extension is Lipschitz in width on subboxes of an admissible box. -/
theorem exists_diam_enclosure_le [Fintype ι] (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.Admissible X) (hLip : e.LipschitzOnEnclosures X) :
    ∃ C ≥ (0 : ℝ), ∀ (Y : ι → NonemptyInterval ℝ), (∀ i, Y i ≤ X i) →
      Metric.diam (e.enclosure Y) ≤ C * ‖fun i ↦ (Y i).snd - (Y i).fst‖ := by
  induction e with
  | var i =>
    refine ⟨1, zero_le_one, fun Y _ ↦ ?_⟩
    rw [enclosure_var, NonemptyInterval.coe_def, Real.diam_Icc (Y i).fst_le_snd, one_mul]
    exact (le_abs_self _).trans (norm_le_pi_norm (fun j ↦ (Y j).snd - (Y j).fst) i)
  | const z =>
    refine ⟨0, le_rfl, fun Y _ ↦ ?_⟩
    simp only [enclosure_const, Metric.diam_singleton, zero_mul, le_rfl]
  | bin op a b iha ihb =>
    obtain ⟨C, hC, hCa⟩ := iha h.1 hLip.1
    obtain ⟨D, hD, hDb⟩ := ihb h.2.1 hLip.2
    obtain ⟨hca, hpa⟩ := a.isCompact_isPreconnected_enclosure h.1
    obtain ⟨hcb, hpb⟩ := b.isCompact_isPreconnected_enclosure h.2.1
    -- A smooth operation on the compact convex product has a uniform Lipschitz constant.
    have hc := op.contDiffOn_eval_prod (a.enclosure X) (b.enclosure X) h.2.2
    obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero
      (hpa.convex.prod hpb.convex) (hca.prod hcb)
    refine ⟨K * max C D, mul_nonneg K.coe_nonneg (hC.trans (le_max_left _ _)), fun Y hY ↦ ?_⟩
    obtain ⟨ha, hsa⟩ := a.admissible_enclosure_mono h.1 hY
    obtain ⟨hb, hsb⟩ := b.admissible_enclosure_mono h.2.1 hY
    rw [enclosure_bin, mul_assoc]
    exact diam_image2_le_of_lipschitzOnWith hK hsa hsb
      (a.isCompact_isPreconnected_enclosure ha).1.isBounded
      (b.isCompact_isPreconnected_enclosure hb).1.isBounded (by positivity)
      ((hCa Y hY).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((hDb Y hY).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  | unary f domain a ih =>
    obtain ⟨C, hC, hCa⟩ := ih h.1 hLip.1
    obtain ⟨K, hK⟩ := hLip.2
    refine ⟨K * C, mul_nonneg K.coe_nonneg hC, fun Y hY ↦ ?_⟩
    obtain ⟨ha, hs⟩ := a.admissible_enclosure_mono h.1 hY
    have hb := (a.isCompact_isPreconnected_enclosure ha).1.isBounded
    rw [enclosure_unary, mul_assoc]
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hK.dist_le_mul x (hs hx) y (hs hy)).trans <| mul_le_mul_of_nonneg_left
      ((Metric.dist_le_diam_of_mem hb hx hy).trans (hCa Y hY)) K.coe_nonneg

/-- **Gap 7.7.** The enclosure width is at most linear in the largest input width
inside an admissible reference box. -/
theorem exists_enclosure_width_le [Fintype ι]
    (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.Admissible X) (hLip : e.LipschitzOnEnclosures X) :
    ∃ C ≥ (0 : ℝ), ∀ (Y : ι → NonemptyInterval ℝ), (∀ i, Y i ≤ X i) →
      sSup (e.enclosure Y) - sInf (e.enclosure Y) ≤ C * ‖fun i ↦ (Y i).snd - (Y i).fst‖ := by
  obtain ⟨C, hC, hbound⟩ := e.exists_diam_enclosure_le X h hLip
  refine ⟨C, hC, fun Y hY ↦ ?_⟩
  have hcomp := (e.isCompact_isPreconnected_enclosure (e.admissible_enclosure_mono h hY).1).1
  rw [← Real.diam_eq hcomp.isBounded]
  exact hbound Y hY

end IntervalExpr

/-- **Gap 7.5.** Rounding the endpoints outwards gives the least containing interval
with representable endpoints. The input is within the finite representable range. -/
theorem FloatingPointFormat.exists_least_outwardInterval (F : FloatingPointFormat)
    (X : NonemptyInterval ℝ) (down up : ℝ → EReal)
    (hd : F.IsRounding .down down) (hu : F.IsRounding .up up)
    (hX : -F.maxFinite ≤ X.fst ∧ X.snd ≤ F.maxFinite) :
    ∃ Y : NonemptyInterval ℝ, (Y.fst : EReal) = down X.fst ∧ (Y.snd : EReal) = up X.snd ∧
      IsLeast {Z : NonemptyInterval ℝ | X ≤ Z ∧ Z.fst ∈ F.numbers ∧ Z.snd ∈ F.numbers} Y := by
  have hdown := (F.isRounding_down_iff.mp hd) X.fst
  have hup := (F.isRounding_up_iff.mp hu) X.snd
  have hmem {x : ℝ} (hx : x ∈ F.numbers) : (x : EReal) ∈ F.extendedNumbers :=
    F.mem_extendedNumbers_iff.mpr (Or.inl ⟨x, hx, rfl⟩)
  have hlo : ((-F.maxFinite : ℝ) : EReal) ≤ down X.fst :=
    hdown.2 ⟨hmem (F.neg_mem_numbers_iff.mpr F.isGreatest_maxFinite.1),
      EReal.coe_le_coe_iff.mpr hX.1⟩
  have hhi : up X.snd ≤ (F.maxFinite : EReal) :=
    hup.2 ⟨hmem F.isGreatest_maxFinite.1, EReal.coe_le_coe_iff.mpr hX.2⟩
  obtain ⟨l, hl, hld⟩ : ∃ l ∈ F.numbers, (l : EReal) = down X.fst := by
    rcases F.mem_extendedNumbers_iff.mp hdown.1.1 with h | h | h
    · exact h
    · exact ((EReal.bot_lt_coe _).not_ge (h ▸ hlo)).elim
    · exact ((EReal.coe_lt_top _).not_ge (h ▸ hdown.1.2)).elim
  obtain ⟨r, hr, hru⟩ : ∃ r ∈ F.numbers, (r : EReal) = up X.snd := by
    rcases F.mem_extendedNumbers_iff.mp hup.1.1 with h | h | h
    · exact h
    · exact ((EReal.bot_lt_coe _).not_ge (h ▸ hup.1.2)).elim
    · exact ((EReal.coe_lt_top _).not_ge (h ▸ hhi)).elim
  have hlX : l ≤ X.fst := EReal.coe_le_coe_iff.mp (hld ▸ hdown.1.2)
  have hXr : X.snd ≤ r := EReal.coe_le_coe_iff.mp (hru ▸ hup.1.2)
  let Y : NonemptyInterval ℝ := ⟨(l, r), hlX.trans (X.fst_le_snd.trans hXr)⟩
  refine ⟨Y, hld, hru, ⟨⟨⟨hlX, hXr⟩, hl, hr⟩, ?_⟩⟩
  rintro Z ⟨hXZ, hZl, hZr⟩
  constructor
  · rw [← EReal.coe_le_coe_iff, hld]
    exact hdown.2 ⟨hmem hZl, EReal.coe_le_coe_iff.mpr hXZ.1⟩
  · rw [← EReal.coe_le_coe_iff, hru]
    exact hup.2 ⟨hmem hZr, EReal.coe_le_coe_iff.mpr hXZ.2⟩

/-- An interval box is convex. -/
theorem convex_intervalBox {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    Convex ℝ (intervalBox X) :=
  convex_pi fun {_} _ ↦ convex_Icc _ _

/-- An interval box is compact in the product topology. -/
theorem isCompact_intervalBox {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    IsCompact (intervalBox X) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

end NASC

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NASC.NonlinearEquations.Scalar

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import NASC.Support.Analysis

/-!
# Automatic differentiation

Scalar programs, forward sensitivities and reverse propagation of derivatives.
-/

public section

noncomputable section

namespace NASC

open Filter Set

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

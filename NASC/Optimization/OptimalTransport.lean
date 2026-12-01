/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Finite optimal transport

Kantorovich duality and attainment of the primal and dual problems.
-/

public section

noncomputable section

namespace NASC

/-- Finite Kantorovich duality with primal and dual attainment for probability vectors.
Nonnegative marginals may have zero coordinates. This is the real-vector form of TauCeti's
`TauCeti.exists_cost_eq_finiteDualValue`. -/
theorem exists_optimal_transport_and_potentials_of_sum_eq_one {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ha₁ : ∑ i, a i = 1) (hb₁ : ∑ j, b j = 1) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      (∑ i, ∑ j, C i j * P i j) = (∑ i, f i * a i) + (∑ j, g j * b j) := by
  let μ : PMF (Fin m) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (a i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha i, ha₁, ENNReal.ofReal_one])
  let ν : PMF (Fin n) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (b j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hb j, hb₁, ENNReal.ofReal_one])
  have hμ (i : Fin m) : (μ i).toReal = a i := ENNReal.toReal_ofReal (ha i)
  have hν (j : Fin n) : (ν j).toReal = b j := ENNReal.toReal_ofReal (hb j)
  obtain ⟨A, φ, ψ, -, hfeas, hcost⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue (fun q ↦ C q.1 q.2) μ ν
  refine ⟨fun i j ↦ A.toRealFun (i, j), φ, ψ, fun i j ↦ A.toRealFun_nonneg _,
    fun i ↦ (A.sum_toRealFun_row i).trans (hμ i), fun j ↦ (A.sum_toRealFun_col j).trans (hν j),
    hfeas, ?_⟩
  rw [TauCeti.TransportMatrix.cost_def, TauCeti.finiteDualValue_def, Fintype.sum_prod_type]
    at hcost
  simpa only [hμ, hν, mul_comm (a _), mul_comm (b _)] using hcost

/-- Finite Kantorovich duality with primal and dual attainment (synopsis 9.16) for nonnegative
real marginals of equal total mass. Nonnegative marginals may have zero coordinates. For total
mass zero the plan is zero. -/
theorem exists_optimal_transport_and_potentials {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hab : ∑ i, a i = ∑ j, b j) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) ∧
      (∀ i j, f i + g j ≤ C i j) ∧
      (∑ i, ∑ j, C i j * P i j) = (∑ i, f i * a i) + (∑ j, g j * b j) := by
  set s := ∑ i, a i with hs
  rcases (Finset.sum_nonneg fun i _ ↦ ha i : 0 ≤ s).eq_or_lt with h0 | hpos
  · have ha0 (i : Fin m) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ha i).mp h0.symm i (Finset.mem_univ i)
    have hb0 (j : Fin n) : b j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hb j).mp (hab ▸ h0.symm) j (Finset.mem_univ j)
    refine ⟨0, fun i ↦ -∑ j, |C i j|, 0, fun _ _ ↦ le_rfl, fun i ↦ by simp [ha0],
      fun j ↦ by simp [hb0], fun i j ↦ ?_, by simp [ha0, hb0]⟩
    have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (C i j)) (Finset.mem_univ j)
    simp only [Pi.zero_apply, add_zero]
    linarith only [hle, neg_abs_le (C i j)]
  · have hs0 : s ≠ 0 := hpos.ne'
    obtain ⟨P, f, g, hP, hrow, hcol, hfg, hcost⟩ :=
      exists_optimal_transport_and_potentials_of_sum_eq_one (fun i ↦ a i / s) (fun j ↦ b j / s)
        C (fun i ↦ div_nonneg (ha i) hpos.le) (fun j ↦ div_nonneg (hb j) hpos.le)
        (by rw [← Finset.sum_div]; exact div_self hs0)
        (by rw [← Finset.sum_div, ← hab]; exact div_self hs0)
    refine ⟨s • P, f, g, fun i j ↦ mul_nonneg hpos.le (hP i j), fun i ↦ ?_, fun j ↦ ?_, hfg, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i]
      field_simp
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hcol j]
      field_simp
    · have he : (∑ i, ∑ j, C i j * (s • P) i j) = s * ∑ i, ∑ j, C i j * P i j := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [he, hcost, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by field_simp

end NASC

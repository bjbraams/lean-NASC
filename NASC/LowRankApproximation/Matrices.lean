/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import NASC.Support.GaussianMatrix

import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Low-rank and randomized matrix approximation

Best low-rank approximation, the range finder and Gaussian embeddings.
-/

public section

noncomputable section

namespace NASC

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

/-- Squared Frobenius energy computed from entries or from an orthonormal source basis. -/
private theorem sum_sq_norm_entries_eq_sum_sq_norm_apply {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {ι : Type*} [Fintype ι] (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ∑ j, ‖A.toEuclideanLin (b j)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  rw [← A.toEuclideanLin.sum_norm_apply_sq_eq_sum_norm_apply_sq e b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.toLpLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    EuclideanSpace.norm_sq_eq, Matrix.col_apply]

/-- Projecting the input onto the first right singular vectors realizes the squared Frobenius
tail. The projection has rank `min n k` when the matrix has `n` columns. -/
theorem exists_finrank_eq_sum_sq_norm_sub_projection_eq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)), Module.finrank 𝕜 V = min n k ∧
      let B := Matrix.toEuclideanLin.symm (A.toEuclideanLin.comp V.starProjection.toLinearMap)
      ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 =
        ∑ i ∈ Finset.Ico k (min m n), A.toEuclideanLin.singularValues i ^ 2 := by
  classical
  let T := A.toEuclideanLin
  let b := T.rightSingularBasis
  let V := b.spanIndices ↑({i | (i : ℕ) < k} : Finset (Fin (Module.finrank 𝕜
    (EuclideanSpace 𝕜 (Fin n)))))
  let P := V.starProjection.toLinearMap
  let B := Matrix.toEuclideanLin.symm (T.comp P)
  have hB : B.toEuclideanLin = T.comp P := Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨V, ?_, ?_⟩
  · dsimp only [V]
    rw [b.finrank_spanIndices, Fin.card_filter_val_lt, finrank_euclideanSpace, Fintype.card_fin]
  · have hvalue (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)))) :
        ‖(A - B).toEuclideanLin (b i)‖ ^ 2 =
          if k ≤ i.val then T.singularValues i ^ 2 else 0 := by
      have hAv : A.toEuclideanLin (b i) = T (b i) := rfl
      rw [map_sub, LinearMap.sub_apply, hB, LinearMap.comp_apply, hAv]
      by_cases hi : i.val < k
      · have hmem : b i ∈ V := b.mem_spanIndices_of_mem (by simp [hi])
        have hPi : P (b i) = b i := V.starProjection_eq_self_iff.mpr hmem
        simp only [hPi, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
          ite_eq_right (not_le.mpr hi)]
      · have hmem : b i ∈ Vᗮ := by
          dsimp only [V]
          rw [b.orthogonal_spanIndices]
          exact b.mem_spanIndices_of_mem (by simp [hi])
        have hPi : P (b i) = 0 := V.starProjection_apply_eq_zero_iff.mpr hmem
        simp only [hPi, map_zero, sub_zero, ite_eq_left (le_of_not_gt hi),
          b, T.norm_apply_rightSingularBasis]
    have henergy := sum_sq_norm_entries_eq_sum_sq_norm_apply (A - B) b
    simp only [Matrix.sub_apply] at henergy
    refine henergy.trans ?_
    simp only [hvalue]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if k ≤ i then T.singularValues i ^ 2 else 0),
      finrank_euclideanSpace, Fintype.card_fin, ← Finset.sum_filter]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hin ↦ ?_) |>.symm
    · rw [Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.2.trans_le (min_le_right _ _)), hi.1⟩
    · obtain ⟨hin', hki⟩ := Finset.mem_filter.mp hi
      have hm : m ≤ i := by
        have hn := Finset.mem_range.mp hin'
        simp only [Finset.mem_Ico, hki, true_and, lt_min_iff, hn, and_true, not_lt] at hin
        exact hin
      rw [T.singularValues_of_finrank_le_right (by simpa [finrank_euclideanSpace] using hm)]
      norm_num

/-- **Gap 6.8.** Truncated singular expansion attains the Frobenius optimum. The statement
uses squared Frobenius errors and zero-extended singular values. -/
theorem isLeast_rankApproximation_frobenius_sq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    IsLeast {t : ℝ | ∃ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ k ∧
      t = ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2}
      (∑ i ∈ Finset.Ico k (min m n), A.toEuclideanLin.singularValues i ^ 2) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hval⟩ := exists_finrank_eq_sum_sq_norm_sub_projection_eq A k
    let B := Matrix.toEuclideanLin.symm (A.toEuclideanLin.comp V.starProjection.toLinearMap)
    refine ⟨B, ?_, hval.symm⟩
    have hB : B.toEuclideanLin = A.toEuclideanLin.comp V.starProjection.toLinearMap :=
      Matrix.toEuclideanLin.apply_symm_apply _
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hB, LinearMap.range_comp,
      V.range_starProjection]
    exact (Submodule.finrank_map_le _ _).trans (hV.trans_le (min_le_right _ _))
  · rintro _ ⟨B, hB, rfl⟩
    let T := A.toEuclideanLin
    let S := B.toEuclideanLin
    let C := (A - B).toEuclideanLin
    let clm := LinearMap.toContinuousLinearMap (𝕜 := 𝕜)
      (E := EuclideanSpace 𝕜 (Fin n)) (F' := EuclideanSpace 𝕜 (Fin m))
    have hsum : clm C + clm S = clm T := by
      rw [← map_add]
      congr 1
      dsimp only [C, S, T]
      rw [← map_add, sub_add_cancel]
    have hv (i : ℕ) : T.singularValues (i + k) ≤ C.singularValues i := by
      -- The mixed-index inequality for TauCeti's approximation numbers drops the rank-k term.
      have hv := (clm C).singularValue_add_index_le (clm S) i k
      rw [hsum] at hv
      have hv' : T.singularValues (i + k) ≤ C.singularValues i + S.singularValues k := by
        simpa only [NNReal.coe_add, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
          clm, LinearMap.coe_toContinuousLinearMap] using NNReal.coe_le_coe.mpr hv
      have hRank : Module.finrank 𝕜 S.range = B.rank :=
        B.rank_eq_finrank_range_toEuclideanLin.symm
      rwa [S.singularValues_eq_zero_iff_le_finrank_range.mpr (hRank.trans_le hB), add_zero] at hv'
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm k]
    calc
      _ ≤ ∑ i ∈ Finset.range (min m n - k), C.singularValues i ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (T.singularValues_nonneg _) (hv i) _
      _ ≤ ∑ i ∈ Finset.range n, C.singularValues i ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ ↦ sq_nonneg _
        exact (Nat.sub_le _ _).trans (min_le_right _ _)
      _ = _ := by
        have h := sum_sq_norm_entries_eq_sum_sq_norm_apply (A - B) C.rightSingularBasis
        have hC : (A - B).toEuclideanLin = C := rfl
        simp only [Matrix.sub_apply, hC, LinearMap.norm_apply_rightSingularBasis] at h
        rw [h, Fin.sum_univ_eq_sum_range (fun i ↦ C.singularValues i ^ 2),
          finrank_euclideanSpace, Fintype.card_fin]

/-- Squared image norm of a real square matrix whose Gram matrix is diagonal. -/
private theorem norm_sq_toEuclideanLin_of_transpose_mul_eq_diagonal {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ)
    (hW : Wᵀ * W = Matrix.diagonal d) :
    ‖W.toEuclideanLin y‖ ^ 2 = ∑ i, d i * (y i) ^ 2 := open Matrix in by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp]
  have hdot : (W *ᵥ y.ofLp) ⬝ᵥ (W *ᵥ y.ofLp) = (y.ofLp ᵥ* (Wᵀ * W)) ⬝ᵥ y.ofLp := by
    rw [dotProduct_mulVec, vecMul_mulVec]
  simp_rw [sq]
  rw [← dotProduct, hdot, hW]
  simp only [dotProduct, vecMul_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Transposing a real unitary matrix preserves the Euclidean norm. -/
private theorem norm_toEuclideanLin_transpose_mem_unitary {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Vᵀ.toEuclideanLin x‖ = ‖x‖ := open Matrix in by
  have hVV : V * Vᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hV
  have hGram : Vᵀᵀ * Vᵀ = diagonal fun _ : Fin n ↦ (1 : ℝ) := by
    rw [transpose_transpose, hVV, ← diagonal_one]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  refine congrArg Real.sqrt ?_
  rw [norm_sq_toEuclideanLin_of_transpose_mul_eq_diagonal Vᵀ x _ hGram,
    EuclideanSpace.real_norm_sq_eq]
  simp

/-- The squared Euclidean norm is the sum of the squared head and tail blocks. -/
private theorem real_norm_sq_eq_castAdd_add_natAdd {k r : ℕ}
    (y : EuclideanSpace ℝ (Fin (k + r))) :
    ‖y‖ ^ 2 =
      ‖(WithLp.toLp 2 fun i : Fin k ↦ y (Fin.castAdd r i) : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
        ‖(WithLp.toLp 2 fun i : Fin r ↦ y (Fin.natAdd k i) :
          EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The operator norm of a real matrix bounds its Euclidean action. -/
private theorem norm_toEuclideanLin_le_l2_opNorm_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec A x

/-- Head and tail coordinates of a matrix-vector product are the corresponding row blocks. -/
private theorem mulVec_castAdd_eq_submatrix {k r l : ℕ}
    (G : Matrix (Fin (k + r)) (Fin l) ℝ) (v : Fin l → ℝ) (j : Fin k) :
    (G *ᵥ v) (Fin.castAdd r j) = (G.submatrix (Fin.castAdd r) id *ᵥ v) j := by
  have h := Matrix.submatrix_mulVec_equiv G v (Fin.castAdd r) (Equiv.refl (Fin l))
  simp only [Equiv.refl_symm] at h
  exact (congrFun h j).symm

/-- Tail coordinates of a matrix-vector product are the trailing row block. -/
private theorem mulVec_natAdd_eq_submatrix {k r l : ℕ}
    (G : Matrix (Fin (k + r)) (Fin l) ℝ) (v : Fin l → ℝ) (j : Fin r) :
    (G *ᵥ v) (Fin.natAdd k j) = (G.submatrix (Fin.natAdd k) id *ᵥ v) j := by
  have h := Matrix.submatrix_mulVec_equiv G v (Fin.natAdd k) (Equiv.refl (Fin l))
  simp only [Equiv.refl_symm] at h
  exact (congrFun h j).symm

/-- A vector supported on the singular tail is bounded by `σ_k` and the block `S * M`. -/
private theorem norm_singularTail_le {k r : ℕ}
    (B V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ) (M : Matrix (Fin r) (Fin k) ℝ)
    (hGram : (B * V)ᵀ * (B * V) =
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues i.val ^ 2)
    (y : EuclideanSpace ℝ (Fin (k + r))) (y1 : EuclideanSpace ℝ (Fin k))
    (y2 : EuclideanSpace ℝ (Fin r)) (hy1 : ‖y1‖ ≤ ‖y‖) (hy2 : ‖y2‖ ≤ ‖y‖) :
    ‖(B * V).toEuclideanLin (WithLp.toLp 2 fun i ↦
        Sum.elim (fun _ : Fin k ↦ (0 : ℝ)) (y2.ofLp - M *ᵥ y1.ofLp)
          (finSumFinEquiv.symm i))‖ ≤
      (B.toEuclideanLin.singularValues k +
        ‖(Matrix.diagonal fun i : Fin r ↦
          B.toEuclideanLin.singularValues (k + i.val)) * M‖) * ‖y‖ := open Matrix in by
  set σ := B.toEuclideanLin.singularValues
  set S : Matrix (Fin r) (Fin r) ℝ := diagonal fun i ↦ σ (k + i.val)
  set w : Fin r → ℝ := y2.ofLp - M *ᵥ y1.ofLp
  set yTail : EuclideanSpace ℝ (Fin (k + r)) :=
    WithLp.toLp 2 fun i ↦ Sum.elim (fun _ : Fin k ↦ (0 : ℝ)) w (finSumFinEquiv.symm i)
  have hWsq : ‖(B * V).toEuclideanLin yTail‖ ^ 2 =
      ∑ j : Fin r, σ (k + j.val) ^ 2 * (w j) ^ 2 := by
    rw [norm_sq_toEuclideanLin_of_transpose_mul_eq_diagonal (B * V) yTail _ hGram, Fin.sum_univ_add]
    simp [yTail, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Fin.val_natAdd, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hSsq : ‖S.toEuclideanLin (WithLp.toLp 2 w)‖ ^ 2 =
      ∑ j : Fin r, σ (k + j.val) ^ 2 * (w j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [S, toEuclideanLin, toLpLin_apply, mulVec_diagonal, mul_pow]
  have hTail : ‖(B * V).toEuclideanLin yTail‖ = ‖S.toEuclideanLin (WithLp.toLp 2 w)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hWsq, hSsq]
  have hw : WithLp.toLp 2 w = y2 - M.toEuclideanLin y1 := by
    ext i
    simp [w, toEuclideanLin, toLpLin_apply]
  have htri : ‖S.toEuclideanLin (WithLp.toLp 2 w)‖ ≤
      ‖S.toEuclideanLin y2‖ + ‖(S * M).toEuclideanLin y1‖ := by
    rw [hw, map_sub, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    exact norm_sub_le _ _
  have hSnorm : ‖S‖ ≤ σ k := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (B.toEuclideanLin.singularValues_nonneg k)).2 fun i ↦ ?_
    rw [Real.norm_of_nonneg (B.toEuclideanLin.singularValues_nonneg _)]
    exact B.toEuclideanLin.singularValues_antitone (Nat.le_add_right k i.val)
  calc
    _ = ‖S.toEuclideanLin (WithLp.toLp 2 w)‖ := hTail
    _ ≤ ‖S.toEuclideanLin y2‖ + ‖(S * M).toEuclideanLin y1‖ := htri
    _ ≤ ‖S‖ * ‖y2‖ + ‖S * M‖ * ‖y1‖ :=
      add_le_add (norm_toEuclideanLin_le_l2_opNorm_mul S y2)
        (norm_toEuclideanLin_le_l2_opNorm_mul (S * M) y1)
    _ ≤ ‖S‖ * ‖y‖ + ‖S * M‖ * ‖y‖ := by gcongr
    _ ≤ σ k * ‖y‖ + ‖S * M‖ * ‖y‖ := by gcongr
    _ = (σ k + ‖S * M‖) * ‖y‖ := by rw [← add_mul]

/-- Leading coordinates for the splitting `Fin (k + r) ≃ Fin k ⊕ Fin r`. -/
private def blockCastAdd {k r : ℕ} (y : EuclideanSpace ℝ (Fin (k + r))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ y (Fin.castAdd r i)

/-- Trailing coordinates for the splitting `Fin (k + r) ≃ Fin k ⊕ Fin r`. -/
private def blockNatAdd {k r : ℕ} (y : EuclideanSpace ℝ (Fin (k + r))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ y (Fin.natAdd k i)

/-- The leading coordinate block is at most as long as the whole vector. -/
private theorem norm_blockCastAdd_le {k r : ℕ} (y : EuclideanSpace ℝ (Fin (k + r))) :
    ‖blockCastAdd y‖ ≤ ‖y‖ := by
  unfold blockCastAdd
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [real_norm_sq_eq_castAdd_add_natAdd y]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The trailing coordinate block is at most as long as the whole vector. -/
private theorem norm_blockNatAdd_le {k r : ℕ} (y : EuclideanSpace ℝ (Fin (k + r))) :
    ‖blockNatAdd y‖ ≤ ‖y‖ := by
  unfold blockNatAdd
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [real_norm_sq_eq_castAdd_add_natAdd y]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The head block together with `M` times that block is the action of `G`. -/
private theorem headBlock_eq_toEuclideanLin {k r : ℕ}
    (G : Matrix (Fin (k + r)) (Fin k) ℝ) (M : Matrix (Fin r) (Fin k) ℝ)
    (y1 : EuclideanSpace ℝ (Fin k))
    (hGhead : G.submatrix (Fin.castAdd r) id = 1)
    (hGtail : G.submatrix (Fin.natAdd k) id = M) :
    (WithLp.toLp 2 fun i ↦
        Sum.elim y1.ofLp (M *ᵥ y1.ofLp) (finSumFinEquiv.symm i) :
      EuclideanSpace ℝ (Fin (k + r))) =
      G.toEuclideanLin y1 := open Matrix in by
  ext i
  rw [toEuclideanLin, toLpLin_apply]
  induction i using Fin.addCases with
  | left j => simp [mulVec_castAdd_eq_submatrix, hGhead, one_mulVec]
  | right j => simp [mulVec_natAdd_eq_submatrix, hGtail]

/-- A vector is its recovered head plus the residual singular tail. -/
private theorem euclidean_eq_head_add_singularTail {k r : ℕ}
    (M : Matrix (Fin r) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin (k + r))) :
    y =
      (WithLp.toLp 2 fun i ↦
          Sum.elim (blockCastAdd y).ofLp (M *ᵥ (blockCastAdd y).ofLp)
            (finSumFinEquiv.symm i)) +
        (WithLp.toLp 2 fun i ↦
          Sum.elim (fun _ : Fin k ↦ (0 : ℝ))
            ((blockNatAdd y).ofLp - M *ᵥ (blockCastAdd y).ofLp)
            (finSumFinEquiv.symm i)) := by
  let y1 := blockCastAdd y
  let y2 := blockNatAdd y
  let w : Fin r → ℝ := y2.ofLp - M *ᵥ y1.ofLp
  let yHead : EuclideanSpace ℝ (Fin (k + r)) :=
    WithLp.toLp 2 fun i ↦ Sum.elim y1.ofLp (M *ᵥ y1.ofLp) (finSumFinEquiv.symm i)
  let yTail : EuclideanSpace ℝ (Fin (k + r)) :=
    WithLp.toLp 2 fun i ↦ Sum.elim (fun _ : Fin k ↦ (0 : ℝ)) w (finSumFinEquiv.symm i)
  have hy : y = yHead + yTail := by
    ext i
    induction i using Fin.addCases with
    | left j => simp [yHead, yTail, y1, blockCastAdd]
    | right j => simp [yHead, yTail, y2, w, blockNatAdd]
  simpa [yHead, yTail, w, y1, y2] using hy

/-- Projecting off `range(BX)` leaves only the singular tail of the probed vector. -/
private theorem rangeFinder_norm_proj_le_tail {k r l : ℕ}
    (B V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ)
    (X : Matrix (Fin (k + r)) (Fin l) ℝ) (J : Matrix (Fin l) (Fin k) ℝ)
    (M : Matrix (Fin r) (Fin k) ℝ) (G : Matrix (Fin (k + r)) (Fin k) ℝ)
    (hVV : V * Vᵀ = 1) (hWG : (B * V) * G = (B * X) * J)
    (hGhead : G.submatrix (Fin.castAdd r) id = 1)
    (hGtail : G.submatrix (Fin.natAdd k) id = M)
    (x : EuclideanSpace ℝ (Fin (k + r))) :
    ‖((1 - (B * X).toEuclideanLin.range.starProjection) *
        Matrix.toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B) x‖ ≤
      ‖(B * V).toEuclideanLin (WithLp.toLp 2 fun i ↦
        Sum.elim (fun _ : Fin k ↦ (0 : ℝ))
          ((blockNatAdd (Vᵀ.toEuclideanLin x)).ofLp -
            M *ᵥ (blockCastAdd (Vᵀ.toEuclideanLin x)).ofLp)
          (finSumFinEquiv.symm i))‖ := open Matrix in by
  set Y := (B * X).toEuclideanLin.range
  let y := Vᵀ.toEuclideanLin x
  let y1 := blockCastAdd y
  let y2 := blockNatAdd y
  let w : Fin r → ℝ := y2.ofLp - M *ᵥ y1.ofLp
  let yHead : EuclideanSpace ℝ (Fin (k + r)) :=
    WithLp.toLp 2 fun i ↦ Sum.elim y1.ofLp (M *ᵥ y1.ofLp) (finSumFinEquiv.symm i)
  let yTail : EuclideanSpace ℝ (Fin (k + r)) :=
    WithLp.toLp 2 fun i ↦ Sum.elim (fun _ : Fin k ↦ (0 : ℝ)) w (finSumFinEquiv.symm i)
  have hyHead : yHead = G.toEuclideanLin y1 :=
    headBlock_eq_toEuclideanLin G M y1 hGhead hGtail
  have hmem : (B * V).toEuclideanLin yHead ∈ Y := by
    rw [hyHead, ← LinearMap.comp_apply, ← toLpLin_mul_same, hWG, toLpLin_mul_same,
      LinearMap.comp_apply]
    exact LinearMap.mem_range_self (B * X).toEuclideanLin (J.toEuclideanLin y1)
  have hkill : (1 - Y.starProjection) ((B * V).toEuclideanLin yHead) = 0 := by
    rw [sub_apply, one_apply_eq_self, Y.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hyAdd : y = yHead + yTail := by
    simpa [yHead, yTail, w, y1, y2] using euclidean_eq_head_add_singularTail M y
  have hBx : B.toEuclideanLin x = (B * V).toEuclideanLin y := by
    dsimp only [y]
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_assoc, hVV, mul_one]
  have happ :
      ((1 - Y.starProjection) * toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B) x =
        (1 - Y.starProjection) ((B * V).toEuclideanLin yTail) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hcoe : (toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B) x = B.toEuclideanLin x := by
      rw [← ContinuousLinearMap.coe_coe]
      exact congrFun (congrArg DFunLike.coe (coe_toEuclideanCLM_eq_toEuclideanLin B)) x
    rw [hcoe, hBx, hyAdd, map_add, map_add, hkill, zero_add]
  have hproj :
      ‖(1 - Y.starProjection) ((B * V).toEuclideanLin yTail)‖ ≤
        ‖(B * V).toEuclideanLin yTail‖ := by
    simpa [← Y.starProjection_orthogonal'] using Yᗮ.norm_starProjection_apply_le _
  calc
    _ = ‖(1 - Y.starProjection) ((B * V).toEuclideanLin yTail)‖ := by rw [happ]
    _ ≤ ‖(B * V).toEuclideanLin yTail‖ := hproj
    _ = _ := by simp [yTail, w, y, y1, y2, blockCastAdd, blockNatAdd]

/-- One vector of the deterministic range finder is controlled by the tail block `S * tail * J`. -/
private theorem rangeFinder_norm_apply_le {k r l : ℕ}
    (B V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ)
    (X : Matrix (Fin (k + r)) (Fin l) ℝ) (J : Matrix (Fin l) (Fin k) ℝ)
    (hV : V ∈ unitary (Matrix (Fin (k + r)) (Fin (k + r)) ℝ))
    (hdiag : Vᵀ * Bᵀ * B * V =
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues i.val ^ 2)
    (hJ : ((Vᵀ * X).submatrix (Fin.castAdd r) id) * J = 1)
    (x : EuclideanSpace ℝ (Fin (k + r))) :
    ‖((1 - (B * X).toEuclideanLin.range.starProjection) *
        Matrix.toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B) x‖ ≤
      (B.toEuclideanLin.singularValues k +
        ‖(Matrix.diagonal fun i : Fin r ↦ B.toEuclideanLin.singularValues (k + i.val)) *
          ((Vᵀ * X).submatrix (Fin.natAdd k) id) * J‖) * ‖x‖ := open Matrix in by
  set σ := B.toEuclideanLin.singularValues
  set S : Matrix (Fin r) (Fin r) ℝ := diagonal fun i ↦ σ (k + i.val)
  set tail := (Vᵀ * X).submatrix (Fin.natAdd k) id
  set M := tail * J
  set G := (Vᵀ * X) * J
  have hVV : V * Vᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hV
  have hGram : (B * V)ᵀ * (B * V) = diagonal fun i ↦ σ i.val ^ 2 := by
    rw [transpose_mul, ← mul_assoc]
    exact hdiag
  have hGhead : G.submatrix (Fin.castAdd r) id = 1 := by
    simpa [G, submatrix_id_id, hJ] using
      submatrix_mul (Vᵀ * X) J (Fin.castAdd r) id id Function.bijective_id
  have hGtail : G.submatrix (Fin.natAdd k) id = M := by
    simpa [G, M, tail, submatrix_id_id] using
      submatrix_mul (Vᵀ * X) J (Fin.natAdd k) id id Function.bijective_id
  have hWG : (B * V) * G = (B * X) * J := by
    dsimp only [G]
    calc
      (B * V) * ((Vᵀ * X) * J) = (B * V) * (Vᵀ * (X * J)) := by
        exact congrArg ((B * V) * ·) (Matrix.mul_assoc Vᵀ X J)
      _ = ((B * V) * Vᵀ) * (X * J) := by rw [← Matrix.mul_assoc]
      _ = (B * (V * Vᵀ)) * (X * J) := by rw [mul_assoc]
      _ = (B * 1) * (X * J) := by rw [hVV]
      _ = B * (X * J) := by rw [mul_one]
      _ = (B * X) * J := by rw [← Matrix.mul_assoc]
  let y := Vᵀ.toEuclideanLin x
  have hproj :=
    rangeFinder_norm_proj_le_tail B V X J M G hVV hWG hGhead hGtail x
  have hTail :=
    norm_singularTail_le B V M hGram y (blockCastAdd y) (blockNatAdd y)
      (norm_blockCastAdd_le y) (norm_blockNatAdd_le y)
  have hSM : S * tail * J = S * M := by
    dsimp only [M]
    rw [Matrix.mul_assoc]
  calc
    _ ≤ ‖(B * V).toEuclideanLin (WithLp.toLp 2 fun i ↦
        Sum.elim (fun _ : Fin k ↦ (0 : ℝ))
          ((blockNatAdd y).ofLp - M *ᵥ (blockCastAdd y).ofLp)
          (finSumFinEquiv.symm i))‖ := by simpa [y] using hproj
    _ ≤ (σ k + ‖S * M‖) * ‖y‖ := by simpa [σ, S] using hTail
    _ = (σ k + ‖S * tail * J‖) * ‖x‖ := by
      rw [← hSM, norm_toEuclideanLin_transpose_mem_unitary hV x]

/-- **Gap 6.9.** Deterministic range-finder error for a square input (zero-padded if needed).
The right inverse recovers the leading coordinates of the probe in the singular basis. -/
theorem rangeFinder_error_le {k r l : ℕ}
    (B V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ)
    (X : Matrix (Fin (k + r)) (Fin l) ℝ) (J : Matrix (Fin l) (Fin k) ℝ)
    (hV : V ∈ unitary (Matrix (Fin (k + r)) (Fin (k + r)) ℝ))
    (hdiag : Vᵀ * Bᵀ * B * V =
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues i.val ^ 2)
    (hJ : ((Vᵀ * X).submatrix (Fin.castAdd r) id) * J = 1) :
    let Y := (B * X).toEuclideanLin.range
    let tail := (Vᵀ * X).submatrix (Fin.natAdd k) id
    let S : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun i ↦ B.toEuclideanLin.singularValues (k + i.val)
    ‖(1 - Y.starProjection) * (Matrix.toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B)‖ ≤
      B.toEuclideanLin.singularValues k + ‖S * tail * J‖ := by
  suffices ‖(1 - (B * X).toEuclideanLin.range.starProjection) *
      Matrix.toEuclideanCLM (n := Fin (k + r)) (𝕜 := ℝ) B‖ ≤
      B.toEuclideanLin.singularValues k +
        ‖(Matrix.diagonal fun i : Fin r ↦
            B.toEuclideanLin.singularValues (k + i.val)) *
          (Vᵀ * X).submatrix (Fin.natAdd k) id * J‖ by
    simpa using this
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun x ↦
    rangeFinder_norm_apply_le B V X J hV hdiag hJ x
  exact add_nonneg (B.toEuclideanLin.singularValues_nonneg _) (norm_nonneg _)

/-- **Gap 6.10.** Gaussian Johnson--Lindenstrauss embedding for a finite Euclidean
configuration, with a dimension bound stated as two explicit tails. -/
theorem gaussianMatrixLaw_exists_distorted_pair_le {m n N : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin n))
    (hm : 0 < m) (hN : 2 ≤ N) (ha : Function.Injective a) {ε t : ℝ}
    (ht : 0 < t) (hε : ε < 1)
    (hsize : (1 + Real.sqrt (2 * Real.log ((N : ℝ) * (N - 1 : ℕ) / 2))) /
      Real.sqrt m + t ≤ ε) :
    gaussianMatrixLaw m n (1 / (m : ℝ≥0))
      {G | ∃ i j, i ≠ j ∧
        let v := Matrix.toEuclideanLin (m := Fin m) (n := Fin n) (𝕜 := ℝ) G (a i - a j)
        ‖v‖ < (1 - ε) * ‖a i - a j‖ ∨ (1 + ε) * ‖a i - a j‖ < ‖v‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * t ^ 2 / 2)) := by
  sorry

end NASC

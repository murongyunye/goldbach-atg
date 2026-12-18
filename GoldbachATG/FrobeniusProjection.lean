/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# FrobeniusProjection - Frobenius 行空间投影分解

本模块形式化 Feng《Arithmetic Tensor Geometry and the Cost of Sharing Information》
(arXiv:2612.21913) §4.3 step 3 的核心恒等式。设 `B` 是 r 阶实矩阵，`W` 是它的
行空间，P 是 W 上的正交投影矩阵。逐行在 EuclideanSpace 中做勾股分解：

  e_i - row_i = (e_i - proj e_i) + (proj e_i - row_i),

其中 `proj e_i - row_i ∈ W` 而 `e_i - proj e_i ∈ W⊥`。于是

  ‖e_i - row_i‖² = ‖e_i - proj e_i‖² + ‖proj e_i - row_i‖².

对 i 求和，并用标准正交基把第一项识别为 `finrank W⊥ = r - rank B`，
再用 Frobenius 平方和等于逐行范数平方和，得到主恒等式：

  ∑ i, ∑ j, (1 - B) i j ^ 2
    = (r - B.rank) + ∑ i, ∑ j, (P - B) i j ^ 2.
-/

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace GoldbachATG

noncomputable section

/-- EuclideanSpace 中向量的范数平方等于其坐标平方和。 -/
theorem euclidean_norm_sq_eq_sum_sq {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Real.norm_eq_abs, sq_abs]

/-- 把矩阵的第 i 行看成 EuclideanSpace 中的向量。 -/
def rowVec {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun j => B i j)

/-- 矩阵 B 的行空间，作为 EuclideanSpace 的子空间。 -/
def matrixRowSpace {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  (Submodule.span ℝ (Set.range B.row)).map
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap

/-- 行空间上的正交投影矩阵：第 i 行是第 i 个标准基向量的正交投影。 -/
def rowSpaceOrthogonalProjection {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => ((matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)) j

/-- 矩阵 B 的每一行都属于它的行空间。 -/
theorem rowVec_mem_matrixRowSpace {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    rowVec B i ∈ matrixRowSpace B := by
  classical
  rw [matrixRowSpace]
  simpa [rowVec] using
    (Submodule.mem_map_of_mem
      (f := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap)
      (Submodule.subset_span (show B i ∈ Set.range B.row from ⟨i, rfl⟩)))

/-- 行空间的维数等于矩阵 B 的秩。 -/
theorem finrank_matrixRowSpace {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    Module.finrank ℝ (matrixRowSpace B) = B.rank := by
  classical
  rw [matrixRowSpace, LinearEquiv.finrank_map_eq, Matrix.finrank_span_range_row]

/-- 行向量 rowVec B i 的范数平方等于 B 第 i 行各元素的平方和。 -/
theorem rowVec_norm_sq {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ‖rowVec B i‖ ^ 2 = ∑ j, (B i j) ^ 2 := by
  rw [euclidean_norm_sq_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro j hj
  simp [rowVec]

/-- 标准基向量减去第 i 行的范数平方，等于 1 - B 第 i 行的 Frobenius 平方和。 -/
theorem one_sub_rowVec_norm_sq {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ‖EuclideanSpace.basisFun (Fin r) ℝ i - rowVec B i‖ ^ 2 =
      ∑ j, ((1 - B) i j) ^ 2 := by
  rw [euclidean_norm_sq_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro j hj
  simp [rowVec, Matrix.one_apply, eq_comm]

/-- 正交投影行减去第 i 行的范数平方，等于 P - B 第 i 行的 Frobenius 平方和。 -/
theorem projection_sub_rowVec_norm_sq {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ‖(matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i) - rowVec B i‖ ^ 2 =
      ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2 := by
  rw [euclidean_norm_sq_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro j hj
  simp [rowSpaceOrthogonalProjection, rowVec]

/-- 逐行勾股恒等式：e_i - row_i 分解为 W⊥ 分量与 W 分量的和。 -/
theorem row_pythagorean_identity {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ‖EuclideanSpace.basisFun (Fin r) ℝ i - rowVec B i‖ ^ 2 =
      ‖EuclideanSpace.basisFun (Fin r) ℝ i -
          (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 +
        ‖(matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i) -
          rowVec B i‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.basisFun (Fin r) ℝ i
  let w : EuclideanSpace ℝ (Fin r) := (matrixRowSpace B).starProjection e
  let v : EuclideanSpace ℝ (Fin r) := rowVec B i
  have hw_mem : w ∈ matrixRowSpace B := by
    simp [w]
  have hv_mem : v ∈ matrixRowSpace B := by
    simpa [v] using rowVec_mem_matrixRowSpace B i
  have hdiff_mem : w - v ∈ matrixRowSpace B := (matrixRowSpace B).sub_mem hw_mem hv_mem
  have horth : e - w ∈ (matrixRowSpace B)ᗮ := by
    simp [w]
  have hinner : inner ℝ (e - w) (w - v) = 0 := by
    rw [real_inner_comm]
    exact ((matrixRowSpace B).mem_orthogonal (e - w)).1 horth (w - v) hdiff_mem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e - w) (w - v) hinner
  have hsum : e - v = (e - w) + (w - v) := by
    abel
  calc
    ‖EuclideanSpace.basisFun (Fin r) ℝ i - rowVec B i‖ ^ 2 = ‖e - v‖ ^ 2 := by simp [e, v]
    _ = ‖(e - w) + (w - v)‖ ^ 2 := by rw [hsum]
    _ = ‖e - w‖ ^ 2 + ‖w - v‖ ^ 2 := by simpa [sq] using hpyth
    _ = ‖EuclideanSpace.basisFun (Fin r) ℝ i -
          (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 +
        ‖(matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i) -
          rowVec B i‖ ^ 2 := by simp [e, v, w]

/-- 行空间正交补的能量恒等式：所有标准基向量在 W⊥ 上的投影范数平方和等于 r - rank B。 -/
theorem orthogonal_complement_energy {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i : Fin r,
      ‖EuclideanSpace.basisFun (Fin r) ℝ i -
          (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) =
      ((r - B.rank : ℕ) : ℝ) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := matrixRowSpace B
  let d : ℕ := Module.finrank ℝ Wᗮ
  let b : OrthonormalBasis (Fin d) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  have hdim_nat : B.rank + d = r := by
    have hdim := W.finrank_add_finrank_orthogonal
    have hW : Module.finrank ℝ W = B.rank := by
      simpa [W] using finrank_matrixRowSpace B
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp
    rw [hW, hE] at hdim
    exact hdim
  have hd_nat : d = r - B.rank := by omega
  have hsingle : ∀ i : Fin r,
      ‖EuclideanSpace.basisFun (Fin r) ℝ i -
          W.starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 =
        ∑ a : Fin d, (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)) i) ^ 2 := by
    intro i
    let e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.basisFun (Fin r) ℝ i
    let qK : Wᗮ := Wᗮ.orthogonalProjectionOnto e
    have hqK_apply : ((qK : Wᗮ) : EuclideanSpace ℝ (Fin r)) = e - W.starProjection e := by
      change (Wᗮ.starProjection e : EuclideanSpace ℝ (Fin r)) = e - W.starProjection e
      exact W.starProjection_orthogonal_val e
    have hqinner : ∀ a : Fin d,
        inner ℝ qK (b a) =
          inner ℝ e (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))) := by
      intro a
      calc
        inner ℝ qK (b a)
            = inner ℝ ((qK : Wᗮ) : EuclideanSpace ℝ (Fin r))
                (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))) := by
                  rw [Submodule.coe_inner]
        _ = inner ℝ (Wᗮ.starProjection e) (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))) := by
              rw [W.starProjection_orthogonal_val e, hqK_apply]
        _ = inner ℝ e (Wᗮ.starProjection (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)))) := by
              exact Submodule.inner_starProjection_left_eq_right (K := Wᗮ) e
                (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)))
        _ = inner ℝ e (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))) := by
              rw [Submodule.starProjection_mem_subspace_eq_self (b a)]
    calc
      ‖EuclideanSpace.basisFun (Fin r) ℝ i - W.starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2
          = ‖qK‖ ^ 2 := by
              rw [← hqK_apply]
              simp
      _ = ∑ a : Fin d, inner ℝ qK (b a) ^ 2 := by
            simpa using (b.sum_sq_inner_left qK).symm
      _ = ∑ a : Fin d, (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)) i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hqinner a]
            change (inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ i)
              (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))) ^ 2) =
              (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)) i) ^ 2
            rw [EuclideanSpace.basisFun_inner]
  calc
    (∑ i : Fin r,
      ‖EuclideanSpace.basisFun (Fin r) ℝ i -
          (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2)
        = ∑ i : Fin r, ∑ a : Fin d, (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)) i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            simpa [W] using hsingle i
    _ = ∑ a : Fin d, ∑ i : Fin r, (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)) i) ^ 2 := by
          rw [Finset.sum_comm]
    _ = ∑ a : Fin d, ‖((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (euclidean_norm_sq_eq_sum_sq (((b a : Wᗮ) : EuclideanSpace ℝ (Fin r)))).symm
    _ = ∑ _a : Fin d, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hnorm : ‖((b a : Wᗮ) : EuclideanSpace ℝ (Fin r))‖ = 1 := by
            rw [Submodule.norm_coe]
            exact b.orthonormal.norm_eq_one a
          rw [hnorm]
          norm_num
    _ = (d : ℝ) := by simp
    _ = ((r - B.rank : ℕ) : ℝ) := by rw [hd_nat]

/-- Frobenius 投影分解主定理：1 - B 的 Frobenius 平方和等于秩亏量加上 P - B 的 Frobenius 平方和。 -/
theorem frobenius_projection_decomposition {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i, ∑ j, ((1 - B) i j) ^ 2) =
      ((r - B.rank : ℕ) : ℝ) +
        ∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2 := by
  classical
  calc
    (∑ i, ∑ j, ((1 - B) i j) ^ 2)
        = ∑ i, ‖EuclideanSpace.basisFun (Fin r) ℝ i - rowVec B i‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (one_sub_rowVec_norm_sq B i).symm
    _ = ∑ i,
          (‖EuclideanSpace.basisFun (Fin r) ℝ i -
              (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 +
            ‖(matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i) -
              rowVec B i‖ ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact row_pythagorean_identity B i
    _ = (∑ i,
          ‖EuclideanSpace.basisFun (Fin r) ℝ i -
              (matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) +
        ∑ i,
          ‖(matrixRowSpace B).starProjection (EuclideanSpace.basisFun (Fin r) ℝ i) -
            rowVec B i‖ ^ 2 := by
            rw [Finset.sum_add_distrib]
    _ = ((r - B.rank : ℕ) : ℝ) +
        ∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2 := by
            rw [orthogonal_complement_energy B]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            exact projection_sub_rowVec_norm_sq B i

end

end GoldbachATG

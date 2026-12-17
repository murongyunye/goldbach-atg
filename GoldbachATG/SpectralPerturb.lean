/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# SpectralPerturb —— 结构化扰动的相似不变性

GridInstance.lean 的单点扰动 `singleEntry p (mirrorP n p)` 是「可逆扰动」的最小实例。
本模块把「扰动可逆 ⇔ 平移后每个特征非零」的判据推广到任意相似型结构化扰动
`U * (diagonal d + c • 1) * U⁻¹`，为相图总览（研究文档 §6.23）中
「可逆」列提供一般化机制。

设 `K` 是域，`m` 有限指标集，`c` 是基线平移，`d : m → K` 是谱幅度。

主要结果：

* `similarity_det_eq`：行列式的相似不变性 `det (U * M * U⁻¹) = det M`。
* `rank_similarity_eq`：秩的相似不变性 `rank (U * M * U⁻¹) = rank M`。
* `diagonal_add_const_det_ne_zero`：对角平移判据
  `det (diagonal d + c • 1) = ∏ i (d i + c) ≠ 0`。
* `similarity_mulVec_zero_iff`：核空间的相似不变性
  `M *ᵥ v = 0 ↔ (U * M * U⁻¹) *ᵥ (U *ᵥ v) = 0`。
* `similarity_kernel_zero`：核刚性主定理——结构化扰动核为零则向量为零；
  即每个谱平移 `d j + c ≠ 0` 时 `U * (diagonal d + c • 1) * U⁻¹` 恒可逆。
* `similarity_rank_card`：可逆性给出的满秩下界
  `rank (U * (diagonal d + c • 1) * U⁻¹) = card m`。

在格点相图中，`c` 对应基线置换块特征（如 permBlock 的镜置特征 `c₁`），
`d` 对应扰动谱幅度；判据说明只要扰动在每个镜置特征处的幅度避开 `−c`，
扰动后的格点子块仍非奇异，割秩下界链闭合。
-/

namespace GoldbachATG

open scoped Matrix

section Similarity

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Field K]

/-- 行列式的相似不变性。 -/
theorem similarity_det_eq (U M : Matrix m m K) (hU : IsUnit U.det) :
    (U * M * U⁻¹).det = M.det := by
  have hz : U.det ≠ 0 := isUnit_iff_ne_zero.mp hU
  have h1 : U.det * (U⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv U hU, Matrix.det_one]
  have h2 : (U⁻¹).det = (U.det)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left h1, inv_inv]
  rw [Matrix.det_mul, Matrix.det_mul, h2]
  field_simp

/-- 秩的相似不变性。 -/
theorem rank_similarity_eq (U M : Matrix m m K) (hU : IsUnit U.det) :
    (U * M * U⁻¹).rank = M.rank := by
  have hM : U⁻¹ * (U * M * U⁻¹) * U = M := by
    simp only [← mul_assoc, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
    rw [mul_assoc, Matrix.nonsing_inv_mul U hU, Matrix.mul_one]
  apply le_antisymm
  · calc (U * M * U⁻¹).rank = ((U * M) * U⁻¹).rank := rfl
      _ ≤ (U * M).rank := Matrix.rank_mul_le_left (U * M) U⁻¹
      _ ≤ M.rank := Matrix.rank_mul_le_right U M
  · calc M.rank = (U⁻¹ * (U * M * U⁻¹) * U).rank := by rw [hM]
      _ ≤ (U⁻¹ * (U * M * U⁻¹)).rank := Matrix.rank_mul_le_left _ U
      _ ≤ (U * M * U⁻¹).rank := Matrix.rank_mul_le_right U⁻¹ (U * M * U⁻¹)

/-- 核空间的相似不变性：核关系在相似变换下共轭转移。 -/
theorem similarity_mulVec_zero_iff (U M : Matrix m m K) (hU : IsUnit U.det) (v : m → K) :
    (M *ᵥ v = 0) ↔ ((U * M * U⁻¹) *ᵥ (U *ᵥ v) = 0) := by
  constructor
  · intro h
    rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul U hU,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul U hU,
      Matrix.mul_one] at h
    rw [← Matrix.mulVec_mulVec] at h
    have e : U⁻¹ *ᵥ (U *ᵥ (M *ᵥ v)) = M *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
    rw [← e, h, Matrix.mulVec_zero]

end Similarity

section Kernel

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Field K]

/-- 对角平移的行列式判据：基线平移 `c` 与谱幅度 `d` 的合成行列式非零。 -/
theorem diagonal_add_const_det_ne_zero (d : m → K) {c : K}
    (hd : ∀ j, d j + c ≠ 0) :
    (Matrix.diagonal d + c • (1 : Matrix m m K)).det ≠ 0 := by
  have hdiag : Matrix.diagonal d + c • (1 : Matrix m m K)
      = Matrix.diagonal (fun i => d i + c) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun a (_ : a ∈ Finset.univ) => hd a)

/-- **核刚性主定理**：结构化扰动的核平凡。
若每个谱平移 `d j + c ≠ 0`，则 `U * (diagonal d + c • 1) * U⁻¹` 的核为零，
即结构化扰动恒可逆。 -/
theorem similarity_kernel_zero (d : m → K) {c : K}
    (hd : ∀ j, d j + c ≠ 0) (U : Matrix m m K) (hU : IsUnit U.det) (v : m → K)
    (h : (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹) *ᵥ v = 0) :
    v = 0 := by
  set W : Matrix m m K := Matrix.diagonal d + c • (1 : Matrix m m K) with hW
  have hWd : W = Matrix.diagonal (fun i => d i + c) := by
    rw [hW]
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  -- 右乘还原：U 与 U⁻¹ 的 mulVec 相邻折叠
  have hvp : U *ᵥ (U⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
  -- 经核相似不变性把 h 转移为 W *ᵥ (U⁻¹ *ᵥ v) = 0
  have hw : W *ᵥ (U⁻¹ *ᵥ v) = 0 := by
    rw [similarity_mulVec_zero_iff U W hU, hvp, h]
  -- 对角逐点消去
  have hpow : ∀ i, (U⁻¹ *ᵥ v) i = 0 := by
    intro i
    have hi : (W *ᵥ (U⁻¹ *ᵥ v)) i = (0 : m → K) i := congrFun hw i
    rw [hWd, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact mul_eq_zero.mp hi |>.resolve_left (hd i)
  have hw0 : U⁻¹ *ᵥ v = 0 := funext hpow
  rw [← hvp, hw0, Matrix.mulVec_zero]

/-- 结构化扰动的满秩：判据成立时扰动矩阵满秩。 -/
theorem similarity_rank_card (d : m → K) {c : K}
    (hd : ∀ j, d j + c ≠ 0) (U : Matrix m m K) (hU : IsUnit U.det) :
    (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹).rank = Fintype.card m := by
  have hdet : (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹).det ≠ 0 := by
    rw [similarity_det_eq U _ hU]
    exact diagonal_add_const_det_ne_zero d hd
  exact Matrix.rank_of_det_ne_zero hdet

end Kernel

end GoldbachATG

/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 对角扰动实例机制（DiagPerturb）

`GridInstance` 证明了单点扰动不改变展平的秩。本模块把扰动推广到**对角
形式**：在镜像置换块上加任意对角矩阵 `permBlockR n R + Matrix.diagonal d`，
只要每个镜像对的乘积不等于 1（`d x * d (mirrorP x) ≠ 1`），核空间就为零。
这同时覆盖了任意多个扰动点（对角非零项的个数就是扰动点数），是单点
扰动机制的完整泛化。

证明机制：矩阵作用在 `x` 上给出 `v (mirrorP x) + d x * v x = 0`；在
`mirrorP x` 处再作用一次并代入，得 `(1 - d x * d (mirrorP x)) * v (mirrorP x) = 0`，
由乘积判据逼出 `v (mirrorP x) = 0`，再回代得 `v x = 0`。

主结果：
* `permBlockR_add_diag_mulVec_eq_zero`：核空间刚性——镜像对乘积判据下
  `permBlockR + diagonal d` 的核为零；
* `permBlockR_add_diag_det_ne_zero`：行列式非零推论；
* `rank_diagPerturb_eq`：**主定理**——素数行支撑的对角扰动不改变展平的
  秩：`rank (ℚ化 (flattenInt n + diagonal d)) = goldbachCount n`。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.GridInstance

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 核空间刚性：对角扰动版 -/

/-- **核空间刚性（对角扰动版）**：若每个镜像对的乘积不等于 1
（`d x * d (mirrorP x) ≠ 1`），则 `permBlockR n R + Matrix.diagonal d` 的核为零。
证明：`hv x` 给出 `v (mirrorP x) + d x * v x = 0`；在 `mirrorP x` 处的方程
代入后得 `(1 - d x * d (mirrorP x)) * v (mirrorP x) = 0`，由乘积判据
先得 `v (mirrorP x) = 0`，再回代得 `v x = 0`。 -/
theorem permBlockR_add_diag_mulVec_eq_zero (n : ℕ) {R : Type*} [Field R]
    (d : PIdx n → R) (hprod : ∀ x : PIdx n, d x * d (mirrorP n x) ≠ 1)
    (v : PIdx n → R)
    (hv : (permBlockR n R + Matrix.diagonal d) *ᵥ v = 0) : v = 0 := by
  have hsplit : ∀ y : PIdx n, v (mirrorP n y) + d y * v y = 0 := by
    intro y
    have h2 := hv
    rw [Matrix.add_mulVec] at h2
    simpa only [Pi.add_apply, Pi.zero_apply, permBlockR_mulVec, Matrix.mulVec_diagonal]
      using congrFun h2 y
  funext x
  have hB := hsplit x
  have hA0 := hsplit (mirrorP n x)
  rw [mirrorP_involutive n x] at hA0
  have hvx : v x = -(d (mirrorP n x) * v (mirrorP n x)) := by
    linear_combination hA0
  rw [hvx, mul_neg, ← mul_assoc] at hB
  have key : (1 - d x * d (mirrorP n x)) * v (mirrorP n x) = 0 := by
    linear_combination hB
  rcases mul_eq_zero.mp key with h | h
  · exact absurd (sub_eq_zero.mp h).symm (hprod x)
  · rw [h, mul_zero, add_zero] at hA0
    exact hA0

/-- 行列式版本：对角扰动的核空间刚性 ⇒ 行列式非零。 -/
theorem permBlockR_add_diag_det_ne_zero (n : ℕ) {R : Type*} [Field R]
    (d : PIdx n → R) (hprod : ∀ x : PIdx n, d x * d (mirrorP n x) ≠ 1) :
    (permBlockR n R + Matrix.diagonal d).det ≠ 0 := by
  intro h0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨v, hv0, hv⟩ := h0
  exact hv0 (permBlockR_add_diag_mulVec_eq_zero n d hprod v hv)

/-! ## 2. 主定理：对角扰动不改变展平的秩 -/

/-- **主定理**：在精确展平的整数矩阵上加一个**素数行支撑的对角扰动**
`flattenInt n + Matrix.diagonal d`（`d` 的非零项只落在素数行集合上，
且每个镜像对的 ℚ 化乘积不等于 1），其 ℚ 化秩仍恰为 `goldbachCount n`。
上界走素数行支撑，下界走子块行列式（§1 核空间刚性）。
注意：`d ≡ 0` 时本定理退化为已知的 `rank_flattenInt_eq`，判据自动满足。 -/
theorem rank_diagPerturb_eq (n : ℕ) (d : Fin (n + 1) → ℤ)
    (hprod : ∀ x : PIdx n, (d (x : PIdx n) : ℚ) * (d ((mirrorP n x : PIdx n) : Fin (n + 1)) : ℚ) ≠ 1)
    (hsupp : ∀ i : Fin (n + 1), d i ≠ 0 → i ∈ goldbachRowSet n) :
    Matrix.rank ((flattenInt n + Matrix.diagonal d).map (fun z => (z : ℚ))) =
      goldbachCount n := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      M = flattenInt n + Matrix.diagonal d := ⟨_, rfl⟩
  rw [← hM]
  have hMentry : ∀ i j : Fin (n + 1),
      M i j = flattenInt n i j + (if i = j then d i else 0) := by
    intro i j
    rw [hM, Matrix.add_apply, Matrix.diagonal_apply]
  -- 上界：非零行都落在素数行集合
  have hub : Matrix.rank (M.map (fun z => (z : ℚ))) ≤ goldbachCount n := by
    rw [← goldbachRowSet_card_eq_goldbachCount]
    refine Matrix.rank_le_card_of_support_subset
      (M.map (fun z => (z : ℚ))) (goldbachRowSet n) ?_
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    apply hi
    funext j
    have hz : flattenInt n i j = 0 := by
      rcases goldbachFlatten_entry_zero_or_one n i j with h0 | h1
      · simp [flattenInt, h0]
      · exfalso
        apply hnot
        have hmem := goldbachFlatten_apply_eq_one_iff.mp h1
        have hnpeq : n - (i : ℕ) = (j : ℕ) := by omega
        exact ⟨hmem.2.1, hnpeq ▸ hmem.2.2⟩
    have hd0 : d i = 0 := by
      by_contra hc
      exact hnot (by simpa only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter,
        Finset.mem_univ, true_and] using hsupp i hc)
    show (((M i j : ℤ) : ℚ) = 0)
    rw [hMentry i j, hz, hd0]
    by_cases hijn : i = j
    · rw [ite_eq_left hijn]
      norm_num
    · rw [ite_eq_right hijn]
      norm_num
  -- 子块恒等式
  have hperm : ∀ (i j : PIdx n), flattenInt n ↑i ↑j = permBlockR n ℤ i j :=
    fun i j => congrFun (congrFun (flattenInt_submatrix_eq_perm n) i) j
  have hfe : ∀ (i j : PIdx n), (flattenInt n ↑i ↑j : ℚ) = permBlockR n ℚ i j := by
    intro i j
    rw [hperm i j]
    simp only [permBlockR]
    by_cases hq : (j : ℕ) = n - (i : ℕ)
    · rw [ite_eq_left hq, ite_eq_left hq]
      norm_num
    · rw [ite_eq_right hq, ite_eq_right hq]
      norm_num
  have hsub : (M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))
      = permBlockR n ℚ + Matrix.diagonal (fun x : PIdx n => (d ↑x : ℚ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, hMentry]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hij' : i = j := Subtype.ext (Fin.ext hij)
      subst hij'
      simp only [reduceIte]
      rw [Int.cast_add, hfe]
    · have hne : i ≠ j := fun h => hij (by rw [h])
      have hfinne : (i : PIdx n).val ≠ (j : PIdx n).val :=
        fun h => hij (congrArg Fin.val h)
      rw [ite_eq_right hfinne, ite_eq_right hne, Int.cast_add, Int.cast_zero,
        add_zero, add_zero, hfe]
  -- 子块行列式非零（对角扰动的核空间刚性）
  have hdet : ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    rw [hsub]
    exact permBlockR_add_diag_det_ne_zero (R := ℚ) n (fun x : PIdx n => (d ↑x : ℚ)) hprod
  -- 下界：子块秩 = goldbachCount n
  have hrank_sub : Matrix.rank ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      = goldbachCount n := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
    exact goldbachRowSet_card_eq_goldbachCount n
  have hle : Matrix.rank ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      ≤ Matrix.rank (M.map (fun z => (z : ℚ))) :=
    Matrix.rank_submatrix_le _ (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))
  refine le_antisymm hub ?_
  rw [← hrank_sub]
  exact hle

end GoldbachATG

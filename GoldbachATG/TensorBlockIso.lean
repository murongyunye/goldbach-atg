/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG
import GoldbachATG.ATGInterface

/-!
# TensorBlockIso

共享标签展平矩阵 `diagMat A B d` 的单位块结构（联合任务书 Part B / Step 1）：

* 删除全零行与全零列后，`diagMat` 的子矩阵恰为单位阵 `I_d`——
  因为非零行 / 非零列恰是常值行 / 常值列，且常值行 `j` 与常值列 `k` 的交点为 `δ_{jk}`。
  于是「按跨切割指标取值相等索引」的块互不重叠，展平秩恰好为 `d`（=`r`）。
* Frobenius 平方和 `‖diagMat‖_F² = d`：整张矩阵只有 `d` 个 1，正好落在
  `(constRow A j, constRow B j)` 上。这就是 Step 2 中 `‖Y‖_F²` 与块结构的归一化关系。
* 若 `diagMat = Z + G + E`，取同一子块得 `Z₀ + G₀ = I_d - E₀`，
  即任务书的受扰动子块 `B = Z₀ + G₀ = I_r - E₀`。

本文件只形式化单个共享指标（`d` 值）的块结构；多共享指标的 Kronecker 张量积推广
不在现有 `diagMat` 框架内，留作后续。本文件不含 `sorry`，不新增公理，
仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
-/

namespace GoldbachATG

/-! ## 1. 常值行注入的单射性 -/

/-- `A` 非空时，常值行注入 `j ↦ constRow A j` 是单射。 -/
theorem constRow_injective (A : Type*) [Nonempty A] {d : ℕ} :
    Function.Injective (constRow A : Fin d → (A → Fin d)) := by
  intro j k h
  have h' := congrFun h (Classical.arbitrary A)
  simpa [constRow] using h'

/-! ## 2. 删零行列后的子矩阵 = I_d -/

/-- `diagMat A B d` 在常值行 / 常值列上的子矩阵恰是单位阵 `I_d`。
    常值行 `j` 与常值列 `k` 的交点为 `δ_{jk}`（不同块互不重叠）。 -/
theorem diagMat_submatrix_constRow_eq_one (A B : Type*) [Nonempty A] [Nonempty B]
    (d : ℕ) :
    (diagMat A B d).submatrix (constRow A) (constRow B) =
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext j k
  simpa [Matrix.one_apply] using (diagMat_constRow_apply A B j k)

/-- 该子块的秩恰为 `d`，即展平秩 `r = d`。 -/
theorem diagMat_submatrix_constRow_rank (A B : Type*) [Nonempty A] [Nonempty B]
    (d : ℕ) :
    Matrix.rank ((diagMat A B d).submatrix (constRow A) (constRow B)) = d := by
  rw [diagMat_submatrix_constRow_eq_one A B d, Matrix.rank_one]
  simp

/-! ## 3. Frobenius 归一化 -/

/-- `diagMat` 的元素非 0 即 1，故元素平方等于元素自身。 -/
theorem diagMat_entry_sq_eq_self (A B : Type*) (d : ℕ) (f : A → Fin d) (g : B → Fin d) :
    (diagMat A B d f g) ^ 2 = diagMat A B d f g := by
  classical
  by_cases h : SharedLabel A B d f g <;> simp [diagMat, h]

/-- `diagMat` 的 Frobenius 平方和为 `d`：整张矩阵恰有 `d` 个 1。 -/
theorem diagMat_frobenius_sq (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] (d : ℕ) :
    (∑ f : A → Fin d, ∑ g : B → Fin d, (diagMat A B d f g) ^ 2) = d := by
  classical
  simp_rw [diagMat_entry_sq_eq_self]
  have hrow : ∀ f : A → Fin d,
      (∑ g : B → Fin d, diagMat A B d f g) =
        (if ∃ j : Fin d, ∀ a : A, f a = j then (1 : ℝ) else 0) := by
    intro f
    by_cases hf : ∃ j : Fin d, ∀ a : A, f a = j
    · simp [hf]
      obtain ⟨j, hj⟩ := hf
      have hfj : f = constRow A j := funext hj
      subst f
      rw [Finset.sum_eq_single (constRow B j)]
      · simp [diagMat, sharedLabel_constRow]
      · intro g _ hgne
        by_cases hsl : SharedLabel A B d (constRow A j) g
        · obtain ⟨k, hk1, hk2⟩ := hsl
          have hkj : k = j := by
            have hh := hk1 (Classical.arbitrary A)
            simpa [constRow] using hh.symm
          subst k
          have hg_eq : g = constRow B j := funext hk2
          exact False.elim (hgne hg_eq)
        · simp [diagMat, hsl]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · simp [hf]
      apply Finset.sum_eq_zero
      intro g _
      simp only [diagMat]
      split_ifs with hsl
      · obtain ⟨j, hj, _⟩ := hsl
        exact False.elim (hf ⟨j, hj⟩)
      · rfl
  simp_rw [hrow]
  let s : Finset (A → Fin d) :=
    Finset.univ.filter (fun f => ∃ j : Fin d, ∀ a : A, f a = j)
  have hsum :
      (∑ f : A → Fin d, (if ∃ j : Fin d, ∀ a : A, f a = j then (1 : ℝ) else 0)) =
        (s.card : ℝ) := by
    rw [← Finset.sum_filter]
    change (∑ f ∈ s, (1 : ℝ)) = (s.card : ℝ)
    simp
  rw [hsum]
  have hs_eq : s = (Finset.univ : Finset (Fin d)).image (constRow A) := by
    ext f
    change (f ∈ Finset.univ.filter (fun f : A → Fin d => ∃ j : Fin d, ∀ a : A, f a = j)) ↔
      f ∈ (Finset.univ : Finset (Fin d)).image (constRow A)
    constructor
    · intro hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨j, hj⟩ := hf
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      exact (funext hj).symm
    · intro hf
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, fun _ => congrFun hj.symm _⟩
  rw [hs_eq, Finset.card_image_of_injective]
  · simp
  · exact constRow_injective A

/-! ## 4. 受扰动子块提取 B = Z₀ + G₀ = I_d - E₀ -/

/-- 若 `diagMat A B d = Z + G + E`，取常值行 / 常值列子块得
    `Z₀ + G₀ = I_d - E₀`（任务书 Step 1 的受扰动子块 `B`）。 -/
theorem diagMat_subblock_of_decomposition (A B : Type*) [Nonempty A] [Nonempty B]
    (d : ℕ) (Z G E : Matrix (A → Fin d) (B → Fin d) ℝ)
    (h : diagMat A B d = Z + G + E) :
    Z.submatrix (constRow A) (constRow B) + G.submatrix (constRow A) (constRow B) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - E.submatrix (constRow A) (constRow B) := by
  have hs := congrArg (fun M : Matrix (A → Fin d) (B → Fin d) ℝ =>
      M.submatrix (constRow A) (constRow B)) h
  rw [diagMat_submatrix_constRow_eq_one A B d] at hs
  rw [Matrix.submatrix_add, Matrix.submatrix_add] at hs
  rw [eq_sub_iff_add_eq]
  exact hs.symm

end GoldbachATG

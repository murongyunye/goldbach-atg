/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 误差预算界的取等实例（BudgetTight）

`ErrorTradeoff.goldbachCount_error_tradeoff` 给出误差预算不等式
`goldbachCount n ≤ R + K`。本模块证明该界在一般情形**不可改进**：在
`n = 5`（有序 Goldbach 表示数 `goldbachCount 5 = 2`，素对 `(2,3),(3,2)`）处
构造满足定理全部假设的显式实例，使 `R = K = 1` 且 `goldbachCount 5 = R + K`
**取等**；并给出最小预算定理——任何满足假设的实例必有 `R + K ≥ 2`。

构造（`b = 1, q = 0`，`q = 0` 是 `goldbachCount_error_tradeoff` 允许的）：
* `tightKi`：素行块 `{2, 3}` 上的第 2 列单位指示，秩 ≤ 1；
* `tightZi = 2 · (flattenInt 5 - tightKi)`：格点部分，秩 ≤ 1；
* `tightA = flattenInt 5` 的实数化：`A = Zi/2^1 + 2^0·Ki` 精确成立，
  贴近平方距离为 0 < 1，故 `goldbachCount 5 = 2 = 1 + 1 = R + K`。

主结果：
* `rank_le_one_of_rows_le_span`：行空间含于一条直线 ⇒ 秩 ≤ 1；
* `goldbachCount_five`：`goldbachCount 5 = 2`；
* `budget_tight_instance`：取等实例的存在性；
* `goldbachCount_error_tradeoff_tight`：实例 + 经主定理导出的 `≤ R + K`；
* `goldbachCount_error_tradeoff_minimal_budget`：任意实例的 `R + K ≥ 2`
  ——预算界取等、不可再降。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.ErrorTradeoff
import GoldbachATG.Spectral

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 秩 ≤ 1 的行空间判据 -/

/-- **秩 ≤ 1 的行空间判据**：若矩阵 `M` 的每一行都落在一个固定向量 `v` 张成的
（至多一维的）子空间里，则 `M` 的秩不超过 1。`v = 0` 时行空间为平凡子空间，
秩为 0；`v ≠ 0` 时 `span {v}` 恰为一维。 -/
theorem rank_le_one_of_rows_le_span {s : Type*} [Fintype s] [DecidableEq s]
    {α : Type*} [Field α] (M : Matrix s s α) (v : s → α)
    (h : ∀ i : s, M i ∈ Submodule.span α {v}) :
    Matrix.rank M ≤ 1 := by
  have hspan : Set.range M.row ⊆ (Submodule.span α {v} : Submodule α (s → α)) := by
    rintro x ⟨i, rfl⟩
    exact h i
  have h1 : Module.finrank α ↥(Submodule.span α {v}) ≤ 1 := by
    by_cases hv : v = 0
    · subst hv
      rw [Submodule.span_singleton_eq_bot.mpr rfl]
      simp
    · rw [finrank_span_singleton hv]
  calc Matrix.rank M
      = Module.finrank α ↥(Submodule.span α (Set.range M.row)) :=
        (Matrix.finrank_span_range_row M).symm
    _ ≤ Module.finrank α ↥(Submodule.span α {v}) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hspan)
    _ ≤ 1 := h1

/-! ## 2. `n = 5` 的小值核算与展平条目 -/

/-- `5 = 2 + 3 = 3 + 2`，有序 Goldbach 表示数为 2。 -/
theorem goldbachCount_five : goldbachCount 5 = 2 := by decide

/-- `flattenInt 5` 的第 3 行：仅在列 2 处为 1（`5 = 3 + 2`）。 -/
private theorem flattenInt_five_three (j : Fin 6) :
    flattenInt 5 (3 : Fin 6) j = if (j : ℕ) = 2 then (1 : ℤ) else 0 := by
  have h := goldbachFlatten_apply_prime (n := 5) (p := (3 : Fin 6))
    (by decide) (by decide) j
  simp only [flattenInt, h]
  by_cases hj : (j : ℕ) = 2 <;> simp [hj]

/-- `flattenInt 5` 的行 `i` 在 `(i : ℕ) ∉ {2, 3}` 时全零：这些行不给出
Goldbach 表示（`i = 0, 1, 4` 非素数；`i = 5` 时 `5 - 5 = 0` 非素数）。 -/
private theorem flattenInt_five_zero {i : Fin 6} (hi : (i : ℕ) ≠ 2) (hi3 : (i : ℕ) ≠ 3)
    (j : Fin 6) : flattenInt 5 i j = 0 := by
  have hnot : ¬ (Nat.Prime (i : ℕ) ∧ Nat.Prime (5 - (i : ℕ))) := by
    rintro ⟨hp, hq⟩
    have h1 : 2 ≤ (i : ℕ) := hp.two_le
    have h2 : 2 ≤ 5 - (i : ℕ) := hq.two_le
    omega
  have hrow : (goldbachFlatten 5).row i = 0 :=
    (goldbachFlatten_row_eq_zero_iff i).mpr hnot
  have hf : goldbachFlatten 5 i j = 0 := by simpa using congrFun hrow j
  simp [flattenInt, hf]

/-! ## 3. 取等实例的三个矩阵 -/

/-- 误差部分 `Ki`：素行块 `{2, 3}` 上的第 2 列单位指示（行 2、行 3 的列 2 为 1），
秩 ≤ 1 的单列模式。 -/
noncomputable def tightKi : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if (j : ℕ) = 2 ∧ ((i : ℕ) = 2 ∨ (i : ℕ) = 3) then (1 : ℤ) else 0

/-- 格点部分 `Zi = 2 · (flattenInt 5 - Ki)`：使 `Zi/2^1 + 2^0·Ki = flattenInt 5`
精确成立，且秩 ≤ 1。 -/
noncomputable def tightZi : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => 2 * (flattenInt 5 i j - tightKi i j)

/-- 贴近矩阵 `A`：展平矩阵的实数化，与 `goldbachFlatten 5` 的平方距离为 0。 -/
noncomputable def tightA : Matrix (Fin 6) (Fin 6) ℝ :=
  (flattenInt 5).map (fun z => (z : ℝ))

/-- `tightKi` 的行在 `(i : ℕ) ∉ {2, 3}` 时全零。 -/
private theorem tightKi_row_zero {i : Fin 6} (h : (i : ℕ) ≠ 2 ∧ (i : ℕ) ≠ 3) (j : Fin 6) :
    tightKi i j = 0 := by
  unfold tightKi
  rw [ite_eq_right (by
    intro hc
    rcases hc.2 with hc' | hc'
    · exact h.1 hc'
    · exact h.2 hc')]

/-- `tightKi` 的行在 `(i : ℕ) ∈ {2, 3}` 时恰为列 2 的单位向量。 -/
private theorem tightKi_row_eq {i : Fin 6} (h : (i : ℕ) = 2 ∨ (i : ℕ) = 3) (j : Fin 6) :
    tightKi i j = if (j : ℕ) = 2 then (1 : ℤ) else 0 := by
  unfold tightKi
  by_cases hj : (j : ℕ) = 2
  · rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj]
  · rw [ite_eq_right (by intro hc; exact hj hc.1), ite_eq_right hj]

/-- `tightKi` 的实数化条目：行指标在 `{2, 3}` 外为 0，在内为列 2 单位向量。 -/
private theorem tightKi_apply (i j : Fin 6) :
    ((tightKi i j : ℤ) : ℝ) =
      (if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then (1 : ℝ) else 0) *
        (if (j : ℕ) = 2 then (1 : ℝ) else 0) := by
  by_cases h : (i : ℕ) = 2 ∨ (i : ℕ) = 3
  · rcases h with h | h
    · have hiF : i = (2 : Fin 6) := Fin.val_inj.mp h
      subst hiF
      simp [tightKi]
    · have hiF : i = (3 : Fin 6) := Fin.val_inj.mp h
      subst hiF
      simp [tightKi]
  · simp [tightKi, h]

/-- `tightZi` 的行在 `(i : ℕ) ≠ 2` 时全零：`i = 3` 处 `flattenInt 5` 与
`tightKi` 的行恰相消，其余行两者皆零。 -/
private theorem tightZi_row_zero {i : Fin 6} (h : (i : ℕ) ≠ 2) (j : Fin 6) :
    tightZi i j = 0 := by
  by_cases h3 : (i : ℕ) = 3
  · have hiF : i = (3 : Fin 6) := Fin.val_inj.mp h3
    subst hiF
    simp [tightZi, flattenInt_five_three, tightKi]
  · simp only [tightZi]
    rw [flattenInt_five_zero h h3 j, tightKi_row_zero ⟨h, h3⟩ j]
    norm_num

/-! ## 4. 实例的秩与贴近性验证 -/

/-- 格点部分秩 ≤ 1：`tightZi` 仅第 2 行可能非零，全部行落在第 2 行张成的
至多一维子空间里。 -/
theorem tightZi_rank : Matrix.rank (tightZi.map (fun z => (z : ℝ))) ≤ 1 := by
  refine rank_le_one_of_rows_le_span _ ((tightZi.map (fun z => (z : ℝ))) 2) ?_
  intro i
  by_cases hc : (i : ℕ) = 2
  · have hiF : i = (2 : Fin 6) := Fin.val_inj.mp hc
    subst hiF
    exact Submodule.mem_span_singleton.mpr ⟨1, by simp⟩
  · have hrow : (tightZi.map (fun z => (z : ℝ))) i = 0 := by
      funext j
      simp [Matrix.map_apply, tightZi_row_zero hc j]
    rw [hrow]
    exact Submodule.zero_mem _

/-- 误差部分秩 ≤ 1：`tightKi` 的非零行（行 2、行 3）都是列 2 的单位向量。 -/
theorem tightKi_rank : Matrix.rank (tightKi.map (fun z => (z : ℝ))) ≤ 1 := by
  refine rank_le_one_of_rows_le_span _
    (fun j => if (j : ℕ) = 2 then (1 : ℝ) else 0) ?_
  intro i
  refine Submodule.mem_span_singleton.mpr
    ⟨(if (i : ℕ) = 2 ∨ (i : ℕ) = 3 then (1 : ℝ) else 0), ?_⟩
  by_cases hout : (i : ℕ) = 2 ∨ (i : ℕ) = 3
  · rcases hout with hout | hout
    · have hiF : i = (2 : Fin 6) := Fin.val_inj.mp hout
      subst hiF
      funext j
      simp [Matrix.map_apply, tightKi]
    · have hiF : i = (3 : Fin 6) := Fin.val_inj.mp hout
      subst hiF
      funext j
      simp [Matrix.map_apply, tightKi]
  · have h2 : (i : ℕ) ≠ 2 := fun hc => hout (Or.inl hc)
    have h3' : (i : ℕ) ≠ 3 := fun hc => hout (Or.inr hc)
    funext j
    simp [Matrix.map_apply, tightKi_row_zero ⟨h2, h3'⟩ j, hout]

/-- 格点分解恒等式：`tightA = tightZi / 2^1 + 2^0 · tightKi` 逐项精确成立
（`tightZi = 2·(flattenInt 5 - tightKi)` 的直接推论）。 -/
theorem tightA_apply (i j : Fin 6) :
    tightA i j = (tightZi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (tightKi i j : ℝ) := by
  simp only [tightA, Matrix.map_apply, tightZi]
  push_cast
  norm_num

/-- 贴近性：`tightA` 恰为 `goldbachFlatten 5`，平方 Frobenius 距离为 0 < 1。 -/
theorem tightA_close :
    ∑ p : Fin 6, ∑ q : Fin 6, (tightA p q - goldbachFlatten 5 p q) ^ 2 < 1 := by
  have h : ∀ p q : Fin 6, tightA p q - goldbachFlatten 5 p q = 0 := by
    intro p q
    simp only [tightA, Matrix.map_apply, flattenInt_cast]
    ring
  simp [h]

/-! ## 5. 主定理：误差预算界取等 -/

/-- **误差预算界取等实例**：存在满足 `goldbachCount_error_tradeoff` 全部假设的
`n = 5` 实例使 `goldbachCount 5 = 2 = 1 + 1 = R + K` 取等——预算不等式
`goldbachCount n ≤ R + K` 中的 `R + K` 一般不能更小。 -/
theorem goldbachCount_error_tradeoff_tight :
    ∃ (Zi Ki : Matrix (Fin 6) (Fin 6) ℤ) (A : Matrix (Fin 6) (Fin 6) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ 1 ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ 1 ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin 6, ∑ q : Fin 6, (A p q - goldbachFlatten 5 p q) ^ 2 < 1) ∧
      goldbachCount 5 = 2 ∧ goldbachCount 5 ≤ 1 + 1 := by
  refine ⟨tightZi, tightKi, tightA, tightZi_rank, tightKi_rank, tightA_apply, tightA_close,
    goldbachCount_five, ?_⟩
  exact goldbachCount_error_tradeoff 5 (b := 1) (q := 0) (R := 1) (K := 1)
    tightZi tightKi tightA tightA_apply tightZi_rank tightKi_rank tightA_close

/-- **取等实例**（分离陈述）：`goldbachCount 5 = 2` 且存在秩均 ≤ 1 的
格点/误差分解与精确贴近的 `A`。 -/
theorem budget_tight_instance :
    goldbachCount 5 = 2 ∧
    ∃ (Zi Ki : Matrix (Fin 6) (Fin 6) ℤ) (A : Matrix (Fin 6) (Fin 6) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ 1 ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ 1 ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      ∑ p : Fin 6, ∑ q : Fin 6, (A p q - goldbachFlatten 5 p q) ^ 2 < 1 := by
  obtain ⟨Zi, Ki, A, h1, h2, h3, h4, h5, _⟩ := goldbachCount_error_tradeoff_tight
  exact ⟨h5, ⟨Zi, Ki, A, h1, h2, h3, h4⟩⟩

/-- **最小预算定理**：在 `n = 5` 处，任何满足 `goldbachCount_error_tradeoff`
全部假设（`b = 1, q = 0`）的实例必有 `R + K ≥ 2 = goldbachCount 5`——
结合 `goldbachCount_error_tradeoff_tight` 的 `R = K = 1` 取等实例，
误差预算界 `goldbachCount 5 ≤ R + K` 被精确达到，一般不可改进。 -/
theorem goldbachCount_error_tradeoff_minimal_budget (R K : ℕ)
    (Zi Ki : Matrix (Fin 6) (Fin 6) ℤ) (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrankZ : Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ R)
    (hrankK : Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ K)
    (hclose : ∑ p : Fin 6, ∑ q : Fin 6, (A p q - goldbachFlatten 5 p q) ^ 2 < 1) :
    2 ≤ R + K := by
  have h := goldbachCount_error_tradeoff 5 (b := 1) (q := 0) (R := R) (K := K)
    Zi Ki A hA hrankZ hrankK hclose
  have h5 : goldbachCount 5 = 2 := goldbachCount_five
  omega

end GoldbachATG

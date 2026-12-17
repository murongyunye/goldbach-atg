/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 误差预算界的逐点取等（BudgetTightGeneral）

`ErrorTradeoff.goldbachCount_error_tradeoff` 给出误差预算不等式
`goldbachCount n ≤ R + K`。`BudgetTight` 在 `n = 5` 处构造了取等实例；
本模块把取等推广到**任意 `n` 与任意切分水平**：

设 `g := goldbachCount n`，素行集 `S := goldbachRowSet n`（card = g），
取任意子集 `T ⊆ S`。构造（`b = 1, q = 0`，`q = 0` 是
`goldbachCount_error_tradeoff` 允许的）：
* `genKi i j := if i ∈ T ∧ j = mirror n i then 1 else 0`——素行块在 `T` 行上的
  单位指示，行支撑 ⊆ `T`，秩 ≤ `|T|`；
* `genZi = 2 · (flattenInt n - genKi)`——素行块逐项与 `permBlockInt` 一致：
  `T` 行恰抵消、`S ∖ T` 行保留 2 倍单位向量、非素行为 0，行支撑 ⊆ `S ∖ T`，
  秩 ≤ `g - |T|`；
* `genA = flattenInt n` 的实数化：`A = Zi/2^1 + 2^0·Ki` 逐项精确成立，
  贴近平方距离为 0 < 1。

主结果：
* `budget_tight_general_exists`：对任意 `T ⊆ S` 存在满足
  `goldbachCount_error_tradeoff` 全部假设（`R = g - |T|`，`K = |T|`）的显式实例，
  且 `g = (g - |T|) + |T|`——预算界在**每个切分水平逐点取等**；
* `budget_tight_general`：完整陈述（含经主定理导出的 `≤ R + K` 与取等恒等式）；
* `budget_tight_general_pure_grid`：端点 `T = ∅`（纯格点，`K = 0`）；
* `budget_tight_general_full_error`：端点 `T = S`（纯误差，`R = 0`，
  `Zi` 为零矩阵）。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.BudgetTight

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 一般构造：三个矩阵 -/

/-- 误差部分 `Ki`：素行块在 `T` 行上的镜像列单位指示——`T` 行为列
`mirror n i` 的单位向量，其余行全零。 -/
noncomputable def genKi (n : ℕ) (T : Finset (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => if i ∈ T ∧ j = mirror n i then (1 : ℤ) else 0

/-- 格点部分 `Zi = 2 · (flattenInt n - Ki)`：素行块上 `T` 行恰抵消、
`S ∖ T` 行保留 2 倍单位向量、非素行全零。 -/
noncomputable def genZi (n : ℕ) (T : Finset (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => 2 * (flattenInt n i j - genKi n T i j)

/-- 贴近矩阵 `A`：展平矩阵的实数化（与切分集 `_T` 无关）。 -/
noncomputable def genA (n : ℕ) (_T : Finset (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (flattenInt n).map (fun z => (z : ℝ))

/-! ## 2. 行刻画 -/

/-- 素行块：素数对行 `p` 的 `flattenInt` 行恰为列 `mirror n p` 的单位向量。 -/
private theorem flattenInt_row_prime {n : ℕ} {p : Fin (n + 1)}
    (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (n - (p : ℕ))) (j : Fin (n + 1)) :
    flattenInt n p j = if j = mirror n p then (1 : ℤ) else 0 := by
  unfold flattenInt
  by_cases hj : (j : ℕ) = n - (p : ℕ)
  · have heq : j = mirror n p := Fin.ext hj
    rw [ite_eq_left heq, goldbachFlatten_apply_prime hp hq j]
    simp [hj]
  · have heq : j ≠ mirror n p := by
      intro hc
      rw [hc] at hj
      exact hj (mirror_val n p)
    rw [ite_eq_right heq, goldbachFlatten_apply_prime hp hq j]
    simp [hj]

/-- 非素行块：不在 `goldbachRowSet n` 中的行全零。 -/
private theorem flattenInt_row_zero {n : ℕ} {i : Fin (n + 1)}
    (h : i ∉ goldbachRowSet n) (j : Fin (n + 1)) : flattenInt n i j = 0 := by
  have hnot : ¬ (Nat.Prime (i : ℕ) ∧ Nat.Prime (n - (i : ℕ))) := by
    simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hrow : (goldbachFlatten n).row i = 0 :=
    (goldbachFlatten_row_eq_zero_iff i).mpr hnot
  have h0 : goldbachFlatten n i j = 0 := congrFun hrow j
  simp only [flattenInt]
  simp [h0]

/-- `genKi` 的行在 `i ∉ T` 时全零。 -/
private theorem genKi_row_zero {n : ℕ} {T : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    (h : i ∉ T) (j : Fin (n + 1)) : genKi n T i j = 0 := by
  simp only [genKi]
  rw [ite_eq_right (fun hc => h hc.1)]

/-- `genKi` 的行在 `i ∈ T` 时恰为列 `mirror n i` 的单位向量。 -/
private theorem genKi_row_eq {n : ℕ} {T : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    (h : i ∈ T) (j : Fin (n + 1)) : genKi n T i j = if j = mirror n i then (1 : ℤ) else 0 := by
  simp only [genKi]
  by_cases hj : j = mirror n i
  · rw [ite_eq_left ⟨h, hj⟩, ite_eq_left hj]
  · rw [ite_eq_right (fun hc => hj hc.2), ite_eq_right hj]

/-- `i ∉ S`（素行集）时 `genKi` 行全零（用到 `T ⊆ S`）。 -/
private theorem genKi_row_zero_of_notRow {n : ℕ} {T : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n)
    (h : i ∉ goldbachRowSet n) (j : Fin (n + 1)) : genKi n T i j = 0 := by
  have hTsub : T ⊆ goldbachRowSet n := Finset.coe_subset.mp hT
  exact genKi_row_zero (fun hc => h (hTsub hc)) j

/-- `i ∈ T` 时 `genZi` 行全零：`flattenInt` 行与 `genKi` 行恰相消。 -/
private theorem genZi_row_zero_of_memT {n : ℕ} {T : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) (h : i ∈ T) (j : Fin (n + 1)) :
    genZi n T i j = 0 := by
  have hS : i ∈ goldbachRowSet n := (Finset.coe_subset.mp hT) h
  have hcond : Nat.Prime (i : ℕ) ∧ Nat.Prime (n - (i : ℕ)) := by
    simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hS
  simp only [genZi]
  rw [flattenInt_row_prime hcond.1 hcond.2 j, genKi_row_eq h j]
  by_cases hj : j = mirror n i <;> simp [hj]

/-- `i ∉ S`（素行集）时 `genZi` 行全零：两项皆零。 -/
private theorem genZi_row_zero_of_notRow {n : ℕ} {T : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) (h : i ∉ goldbachRowSet n)
    (j : Fin (n + 1)) : genZi n T i j = 0 := by
  simp only [genZi]
  rw [flattenInt_row_zero h j, genKi_row_zero_of_notRow hT h j]
  norm_num

/-! ## 3. 秩上界 -/

/-- `genKi` 的行支撑 ⊆ `T`，故秩 ≤ `|T|`。 -/
private theorem rank_genKi_le (n : ℕ) (T : Finset (Fin (n + 1)))
    (_hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) :
    Matrix.rank ((genKi n T).map (fun z => (z : ℝ))) ≤ T.card := by
  refine Matrix.rank_le_card_of_support_subset _ T ?_
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  have hnotT : p ∉ T := fun hc => hnot (Finset.mem_coe.mpr hc)
  have h0 : ((genKi n T).map (fun z => (z : ℝ))) p = 0 := by
    funext q
    simp [Matrix.map_apply, genKi_row_zero hnotT q]
  exact hp h0

/-- `genZi` 的行支撑 ⊆ `S ∖ T`：`T` 行恰抵消、非素行全零、`S ∖ T` 行保留
2 倍单位向量——故秩 ≤ `card (S ∖ T) = g - |T|`。 -/
private theorem rank_genZi_le (n : ℕ) (T : Finset (Fin (n + 1)))
    (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) :
    Matrix.rank ((genZi n T).map (fun z => (z : ℝ))) ≤ (goldbachRowSet n \ T).card := by
  refine Matrix.rank_le_card_of_support_subset _ (goldbachRowSet n \ T) ?_
  intro p hp
  rw [Function.mem_support] at hp
  by_cases hpS : p ∈ goldbachRowSet n
  · refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hpS, ?_⟩)
    by_contra hpT
    have h0 : ((genZi n T).map (fun z => (z : ℝ))) p = 0 := by
      funext q
      simp [Matrix.map_apply, genZi_row_zero_of_memT hT hpT q]
    exact hp h0
  · have h0 : ((genZi n T).map (fun z => (z : ℝ))) p = 0 := by
      funext q
      simp [Matrix.map_apply, genZi_row_zero_of_notRow hT hpS q]
    exact absurd h0 hp

/-! ## 4. 贴近分解恒等式 -/

/-- 分解恒等式：`genA = genZi / 2^1 + 2^0 · genKi` 逐项精确成立
（`genZi = 2·(flattenInt - genKi)` 的直接推论）。 -/
private theorem genA_apply (n : ℕ) (T : Finset (Fin (n + 1))) (i j : Fin (n + 1)) :
    genA n T i j =
      ((genZi n T i j : ℤ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * ((genKi n T i j : ℤ) : ℝ) := by
  simp only [genA, Matrix.map_apply, genZi, genKi]
  push_cast
  ring

/-- 贴近性：`genA` 恰为 `goldbachFlatten n`，平方 Frobenius 距离为 0 < 1。 -/
private theorem genA_close (n : ℕ) (T : Finset (Fin (n + 1))) :
    ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (genA n T p q - goldbachFlatten n p q) ^ 2 < 1 := by
  have h : ∀ p q : Fin (n + 1), genA n T p q - goldbachFlatten n p q = 0 := by
    intro p q
    simp only [genA, Matrix.map_apply, flattenInt_cast]
    ring
  simp [h]

/-! ## 5. 主定理：预算界逐点取等 -/

/-- **预算界逐点取等（存在形式）**：对任意 `n` 与任意子集 `T ⊆ goldbachRowSet n`，
存在满足 `goldbachCount_error_tradeoff` 全部假设的显式实例（`b = 1, q = 0`，
`R = goldbachCount n - |T|`，`K = |T|`），且
`goldbachCount n = (goldbachCount n - |T|) + |T|`——
误差预算不等式 `goldbachCount n ≤ R + K` 中的 `R + K` 在每个切分水平
都不能低于 `goldbachCount n`，即界被精确达到。 -/
theorem budget_tight_general_exists (n : ℕ) (T : Finset (Fin (n + 1)))
    (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) :
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ goldbachCount n - T.card ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ T.card ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (A p q - goldbachFlatten n p q) ^ 2 < 1) ∧
      goldbachCount n = T.card + (goldbachCount n - T.card) := by
  classical
  have hle : T.card ≤ goldbachCount n := by
    have hsub : T ⊆ goldbachRowSet n := Finset.coe_subset.mp hT
    rw [← goldbachRowSet_card_eq_goldbachCount]
    exact Finset.card_le_card hsub
  have hcard : (goldbachRowSet n \ T).card = goldbachCount n - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.coe_subset.mp hT),
      goldbachRowSet_card_eq_goldbachCount]
  refine ⟨genZi n T, genKi n T, genA n T, ?_, ?_, genA_apply n T, genA_close n T, ?_⟩
  · rw [← hcard]
    exact rank_genZi_le n T hT
  · exact rank_genKi_le n T hT
  · omega

/-- **预算界逐点取等（完整形式）**：实例满足 `goldbachCount_error_tradeoff`
全部假设，经主定理导出 `goldbachCount n ≤ (goldbachCount n - |T|) + |T|`，
同时取等恒等式 `goldbachCount n = (goldbachCount n - |T|) + |T|` 成立——
预算界在每个切分水平取等。 -/
theorem budget_tight_general (n : ℕ) (T : Finset (Fin (n + 1)))
    (hT : (T : Set (Fin (n + 1))) ⊆ goldbachRowSet n) :
    goldbachCount n = (goldbachCount n - T.card) + T.card ∧
    goldbachCount n ≤ (goldbachCount n - T.card) + T.card ∧
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ goldbachCount n - T.card ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ T.card ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (A p q - goldbachFlatten n p q) ^ 2 < 1) := by
  obtain ⟨Zi, Ki, A, h1, h2, h3, h4, h5⟩ := budget_tight_general_exists n T hT
  have hle : T.card ≤ goldbachCount n := by
    have hsub : T ⊆ goldbachRowSet n := Finset.coe_subset.mp hT
    rw [← goldbachRowSet_card_eq_goldbachCount]
    exact Finset.card_le_card hsub
  refine ⟨by omega, ?_, ⟨Zi, Ki, A, h1, h2, h3, h4⟩⟩
  exact goldbachCount_error_tradeoff n (b := 1) (q := 0)
    (R := goldbachCount n - T.card) (K := T.card) Zi Ki A h3 h1 h2 h4

/-! ## 6. 端点实例 -/

/-- 端点 `T = ∅`：纯格点实例——`genKi` 行全零（`K = 0`），
格点部分独自承担全部展平秩（`R = goldbachCount n`）。 -/
theorem budget_tight_general_pure_grid (n : ℕ) :
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ goldbachCount n ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ 0 ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (A p q - goldbachFlatten n p q) ^ 2 < 1) := by
  obtain ⟨Zi, Ki, A, h1, h2, h3, h4, _⟩ := budget_tight_general_exists n ∅ (by simp)
  refine ⟨Zi, Ki, A, h1, ?_, h3, h4⟩
  simpa using h2

/-- 端点 `T = goldbachRowSet n`：纯误差实例——`genZi` 为零矩阵（`R = 0`），
误差部分独自承担全部展平秩（`K = goldbachCount n`）。 -/
theorem budget_tight_general_full_error (n : ℕ) :
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ 0 ∧
      Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ goldbachCount n ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (A p q - goldbachFlatten n p q) ^ 2 < 1) := by
  obtain ⟨Zi, Ki, A, h1, h2, h3, h4, _⟩ :=
    budget_tight_general_exists n (goldbachRowSet n)
      (Finset.coe_subset.mpr (Finset.Subset.refl _))
  rw [goldbachRowSet_card_eq_goldbachCount] at h2
  refine ⟨Zi, Ki, A, ?_, h2, h3, h4⟩
  rw [goldbachRowSet_card_eq_goldbachCount] at h1
  simpa using h1

end GoldbachATG

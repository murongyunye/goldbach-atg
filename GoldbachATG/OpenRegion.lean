/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 相图开放区显式反例（OpenRegion）

相图三分支——纯格（`Ki = 0`）、模 `2^q` 同余（`ModRigidity`）、贴近
（`GranularRigidity`，平方距离 < 1）——之外的「开放区」为：`b ≥ 1`、
`q ≥ 1`、`Ki ≠ 0`、非贴近（平方距离和 ≥ 1）、素行子块不同余于展平。
本模块给出一个显式实例证明**该区非空，且刚性结论在其中可假**：

实例（`n = 5`，素对 `(2,3),(3,2)`，`goldbachCount 5 = 2`）：
* `Zi = 0`（ℚ 化秩为 0）；
* `Ki` = 全 1 矩阵（非零）；
* `b = q = 1`，分解恒等式给出 `L`（实版为全 2 矩阵；ℤ 版为常数 2 矩阵）；
* 非贴近：`L` 与 `goldbachFlatten 5` 的平方距离和 ≥ 1（取 (2,0) 处单项 4）；
* 不同余：素行子块上 `L ≡ 0 (mod 2)` 而 `flattenInt 5 ≡ permBlockInt 5`，
  在 `(2,3)` 处取值 1，故 `ModRigidity` 的同余前提不成立。

于是 `goldbachCount_le_grid_rank_of_modCongr` / `goldbachCount_le_grid_rank_of_close`
的全部前提除同余/贴近外均满足，而结论 `goldbachCount n ≤ R` 在 `R = 0` 时为假
（`goldbachCount 5 = 2 > 0`）：**开放区内刚性下界可被打破**。

主结果：
* `openRegion_nonempty`：开放区非空（实数 `L` 版本，秩 ≤ 0 < 2 = goldbachCount 5）；
* `openRegion_rank_lt_count`：同一实例给出 `rank (Zi.map cast) < goldbachCount 5`；
* `openRegion_modCongr_premise_fails`：ℤ 版实例满足格点分解与秩上界前提，
  但模 `2^q` 同余前提不成立；
* `openRegion_R_zero_fails`：`¬ (goldbachCount 5 ≤ 0)`。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.DivisibleRank
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. `n = 5` 的小值核算 -/

/-- `n = 5` 的素行集合恰为 `{2, 3}`：素对 `(2,3)` 与 `(3,2)`。 -/
theorem goldbachRowSet_five : goldbachRowSet 5 = {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  ext p
  simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases p <;> decide

/-- 有序 Goldbach 表示数：`goldbachCount 5 = 2`（5 = 2 + 3 = 3 + 2）。 -/
theorem goldbachCount_five : goldbachCount 5 = 2 := by
  rw [goldbachCount_eq_goldbachRowSet_card, goldbachRowSet_five]
  simp

/-- `flattenInt 5` 在素对 `(2,3)` 处取值 1。 -/
theorem flattenInt_five_pair_one : flattenInt 5 (2 : Fin 6) (3 : Fin 6) = (1 : ℤ) := by
  have h : goldbachFlatten 5 (2 : Fin 6) (3 : Fin 6) = 1 :=
    goldbachFlatten_apply_eq_one_iff.mpr ⟨by decide, by decide, by decide⟩
  simp [flattenInt, h]

/-- `goldbachFlatten 5` 在 `(2,0)` 处取值 0（行 2 的唯一 1 在列 3）。 -/
theorem goldbachFlatten_five_two_zero :
    goldbachFlatten 5 (2 : Fin 6) (0 : Fin 6) = (0 : ℝ) := by
  rw [goldbachFlatten_apply_prime
    (p := (2 : Fin 6)) (by decide) (by decide) (0 : Fin 6)]
  simp

/-! ## 2. 开放区非空：显式实例 -/

/-- **相图开放区非空（主定理）**：存在 `b ≥ 1`、`q ≥ 1`、非零 `Ki`、格点分解
`L = Zi/2^b + 2^q·Ki`、非贴近（平方距离和 ≥ 1）的实例，使
`rank (Zi.map cast) ≤ 0 < 2 = goldbachCount 5`。
实例：`n = 5`，`Zi = 0`，`Ki` = 全 1，`b = q = 1`，`L` = 全 2 实矩阵。
距离单项取 `(2,0)` 处 `(2 − 0)² = 4 ≥ 1`；秩部分由 `Zi = 0` 与
`Matrix.rank_zero` 给出。 -/
theorem openRegion_nonempty :
    ∃ (b q : ℕ) (L : Matrix (Fin 6) (Fin 6) ℝ) (Zi Ki : Matrix (Fin 6) (Fin 6) ℤ),
      1 ≤ b ∧ 1 ≤ q ∧ Ki ≠ 0 ∧
      (∀ i j : Fin 6, (L i j : ℝ) =
          ((Zi i j : ℤ) : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * ((Ki i j : ℤ) : ℝ)) ∧
      (1 : ℝ) ≤ ∑ i : Fin 6, ∑ j : Fin 6, (L i j - goldbachFlatten 5 i j) ^ 2 ∧
      Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ 0 ∧
      goldbachCount 5 = 2 := by
  refine ⟨1, 1, fun _ _ => (2 : ℝ), 0, fun _ _ => (1 : ℤ), le_refl 1, le_refl 1,
    ?_, ?_, ?_, ?_, goldbachCount_five⟩
  · intro hne
    exact absurd (congrFun (congrFun hne (2 : Fin 6)) (3 : Fin 6))
      (by simp)
  · intro i j
    simp only [Matrix.zero_apply, Int.cast_zero]
    norm_num
  · -- 非贴近：单项 (2,0) 处 (2 − 0)² = 4 ≥ 1
    have hz : ∀ a b : Fin 6,
        (0 : ℝ) ≤ ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten 5 a b) ^ 2 :=
      fun _ _ => sq_nonneg _
    have hterm : ((2 : ℝ) - goldbachFlatten 5 (2 : Fin 6) (0 : Fin 6)) ^ 2 = 4 := by
      rw [goldbachFlatten_five_two_zero]; norm_num
    have h1 : ((2 : ℝ) - goldbachFlatten 5 (2 : Fin 6) (0 : Fin 6)) ^ 2
        ≤ ∑ b : Fin 6,
          ((fun _ _ => (2 : ℝ)) (2 : Fin 6) b - goldbachFlatten 5 (2 : Fin 6) b) ^ 2 :=
      Finset.single_le_sum (fun b _ => hz (2 : Fin 6) b) (Finset.mem_univ (0 : Fin 6))
    have h2 : (∑ b : Fin 6,
          ((fun _ _ => (2 : ℝ)) (2 : Fin 6) b - goldbachFlatten 5 (2 : Fin 6) b) ^ 2)
        ≤ ∑ a : Fin 6, ∑ b : Fin 6,
          ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten 5 a b) ^ 2 :=
      Finset.single_le_sum
        (f := fun a : Fin 6 =>
          ∑ b : Fin 6, ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten 5 a b) ^ 2)
        (fun a _ => Finset.sum_nonneg (fun b _ => hz a b)) (Finset.mem_univ (2 : Fin 6))
    calc (1 : ℝ) ≤ ((2 : ℝ) - goldbachFlatten 5 (2 : Fin 6) (0 : Fin 6)) ^ 2 := by
          rw [hterm]; norm_num
      _ ≤ ∑ b : Fin 6,
          ((fun _ _ => (2 : ℝ)) (2 : Fin 6) b - goldbachFlatten 5 (2 : Fin 6) b) ^ 2 := h1
      _ ≤ ∑ a : Fin 6, ∑ b : Fin 6,
          ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten 5 a b) ^ 2 := h2
  · exact le_of_eq Matrix.rank_zero

/-- **开放区内刚性下界不封顶**：同一实例给出
`rank (Zi.map cast) < goldbachCount 5`——格点秩严格小于展平秩。 -/
theorem openRegion_rank_lt_count :
    ∃ (b q : ℕ) (L : Matrix (Fin 6) (Fin 6) ℝ) (Zi Ki : Matrix (Fin 6) (Fin 6) ℤ),
      1 ≤ b ∧ 1 ≤ q ∧ Ki ≠ 0 ∧
      (∀ i j : Fin 6, (L i j : ℝ) =
          ((Zi i j : ℤ) : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * ((Ki i j : ℤ) : ℝ)) ∧
      (1 : ℝ) ≤ ∑ i : Fin 6, ∑ j : Fin 6, (L i j - goldbachFlatten 5 i j) ^ 2 ∧
      Matrix.rank (Zi.map (fun z => (z : ℚ))) < goldbachCount 5 := by
  obtain ⟨b, q, L, Zi, Ki, hb, hq, hKi, hA, hdist, hrank, hcount⟩ := openRegion_nonempty
  refine ⟨b, q, L, Zi, Ki, hb, hq, hKi, hA, hdist, ?_⟩
  rw [hcount]
  omega

/-! ## 3. 同余前提的必要性：ℤ 版反例 -/

/-- **模同余前提不成立**：ℤ 版开放区实例（`L` = 常数 2 矩阵、`Zi = 0`、
`Ki` = 全 1、`b = q = 1`、`R = 0`）满足 `goldbachCount_le_grid_rank_of_modCongr`
的全部前提——除模 `2^q` 同余外：素行子块上 `L ≡ 0 (mod 2)`，而
`flattenInt 5` 在 `(2,3)` 处取值 1。取 `R = 0` 时结论
`goldbachCount 5 ≤ R` 为假（`2 > 0`），故同余前提不可省略。 -/
theorem openRegion_modCongr_premise_fails :
    ∃ (b q R : ℕ) (L Zi Ki : Matrix (Fin 6) (Fin 6) ℤ),
      1 ≤ b ∧ 1 ≤ q ∧ Ki ≠ 0 ∧ R = 0 ∧
      (∀ i j : Fin 6, ((L i j : ℤ) : ℚ) =
          ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ) + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ)) ∧
      Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R ∧
      (¬ ∀ i j : PIdx 5,
        ((L ↑i ↑j : ℤ) : ZMod (2 ^ q)) = (flattenInt 5 ↑i ↑j : ZMod (2 ^ q))) ∧
      goldbachCount 5 = 2 := by
  refine ⟨1, 1, 0, fun _ _ => (2 : ℤ), 0, fun _ _ => (1 : ℤ), le_refl 1, le_refl 1,
    ?_, rfl, ?_, le_of_eq Matrix.rank_zero, ?_, goldbachCount_five⟩
  · intro hne
    exact absurd (congrFun (congrFun hne (2 : Fin 6)) (3 : Fin 6))
      (by simp)
  · intro i j
    simp only [Matrix.zero_apply, Int.cast_zero]
    norm_num
  · intro hcong
    -- 素行 `p = 2` 上取 `(i, j) = (2, 3)`：`L ≡ 0` 而 `flattenInt 5 2 3 = 1`
    have h1 : ((2 : ℤ) : ZMod 2) = ((flattenInt 5 (2 : Fin 6) (3 : Fin 6) : ℤ) : ZMod 2) :=
      hcong ⟨(2 : Fin 6), by simp [goldbachRowSet, Nat.prime_two, Nat.prime_three]⟩
        ⟨(3 : Fin 6), by simp [goldbachRowSet, Nat.prime_two, Nat.prime_three]⟩
    rw [flattenInt_five_pair_one] at h1
    have h3 : ((1 : ℤ) : ZMod 2) = (0 : ZMod 2) := by
      rw [← h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_refl 2
    exact one_ne_zero h3

/-- `R = 0` 时刚性下界结论为假：`goldbachCount 5 = 2 > 0`。 -/
theorem openRegion_R_zero_fails : ¬ (goldbachCount 5 ≤ 0) := by
  rw [goldbachCount_five]
  norm_num

end GoldbachATG

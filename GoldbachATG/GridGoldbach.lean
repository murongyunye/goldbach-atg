/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 格点实例化：稳健割秩界的无 log 推论与刚性等式

把 `RobustCutRank.goldbachCount_grid_rank_lower_bound`（ATG 稳健割秩界教材第三章
§1 定理 2.1 的 Goldbach 版）在「能量不超过展平自身」`∑∑ A² ≤ r`（`r = goldbachCount n`
是展平自身的能量 `∑∑ flatten²`，见 `goldbachSqSum_eq_goldbachCount`）的情形下化简：
`log₂(C/r) = 0` 项消失，得到干净的 ℕ 级不等式与刚性等式。

主结果：
* `goldbachCount_grid_rank_ge`：`q·r ≤ (q+b)·R`（无 log 秩下界）；
* `goldbachCount_grid_rank_eq`：**`(q+b)·R = q·r`** —— 在 `hexpo : b·R ≤ q·(r−R)` 与
  能量约束下，格点秩被粒度参数完全钉死；
* `goldbachFlatten_grid_consistency`：展平矩阵自身（`b = 0`、无整除误差、`R = r`）
  满足全部假设，验证框架非空且自洽。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.RobustCutRank
import GoldbachATG.Spectral

/-! ## 1. 无 log 干净秩下界 -/

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-- **无 log 格点秩下界**：取能量 `C = goldbachCount n`（`A` 的平方和不超过展平自身
的能量），主定理中的 `log₂(C/r)` 项消失，得到 `q·r ≤ (q+b)·R`。 -/
theorem goldbachCount_grid_rank_ge (n : ℕ) {b q R : ℕ}
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1)
    (hRs : R ≤ goldbachCount n) (hexpo : b * R ≤ q * (goldbachCount n - R))
    (hF : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (A p q) ^ 2 ≤ (goldbachCount n : ℝ))
    (hs : 0 < goldbachCount n) :
    q * goldbachCount n ≤ (q + b) * R := by
  have hmain := goldbachCount_grid_rank_lower_bound n Zi Ki A hA hrank hclose hRs hexpo hF
    (Nat.cast_pos.mpr hs) hs
  rw [div_self (Nat.cast_ne_zero.mpr (ne_of_gt hs)), Real.logb_one, mul_zero, add_zero] at hmain
  rw [← Nat.cast_mul, Nat.mul_assoc, Nat.mul_assoc] at hmain
  exact Nat.le_of_mul_le_mul_left (Nat.cast_le.mp hmain) (by norm_num)

/-- **格点刚性等式**：假设同 `goldbachCount_grid_rank_ge`。`hexpo` 给出
`(q+b)·R ≤ q·r`，秩下界给出反向不等式，两者夹出等式：在能量不超过展平自身的
约束下，格点秩被粒度参数 `(q, b)` 与 `r = goldbachCount n` 完全决定。 -/
theorem goldbachCount_grid_rank_eq (n : ℕ) {b q R : ℕ}
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1)
    (hRs : R ≤ goldbachCount n) (hexpo : b * R ≤ q * (goldbachCount n - R))
    (hF : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (A p q) ^ 2 ≤ (goldbachCount n : ℝ))
    (hs : 0 < goldbachCount n) :
    (q + b) * R = q * goldbachCount n := by
  have hge := goldbachCount_grid_rank_ge n Zi Ki A hA hrank hclose hRs hexpo hF hs
  have hqR : q * R ≤ q * goldbachCount n := Nat.mul_le_mul_left q hRs
  have hle : (q + b) * R ≤ q * goldbachCount n := by
    rw [Nat.add_mul]
    calc q * R + b * R
        ≤ q * R + q * (goldbachCount n - R) := Nat.add_le_add_left hexpo (q * R)
      _ = q * R + (q * goldbachCount n - q * R) := by rw [Nat.mul_sub]
      _ = q * goldbachCount n := by
          rw [Nat.add_comm (q * R) (q * goldbachCount n - q * R)]
          exact Nat.sub_add_cancel hqR
  exact Nat.le_antisymm hle hge

/-! ## 2. 一致性实例：展平矩阵自身

`flattenInt`、`flattenInt_cast`、`rank_flattenInt_le` 已挪到 `Spectral`（见该文件 §5），
以避免 `DivisibleRank → GridGoldbach → … → RankBound → DivisibleRank` 的 import 环。 -/

/-- **一致性检验**：展平矩阵自身满足刚性定理的全部假设（`b = 0`、无整除误差
`Ki = 0`、`R = goldbachCount n`、能量 `C = goldbachCount n`），刚性等式退化为
`(q + 0)·r = q·r`。这验证了 `goldbachCount_grid_rank_eq` 的假设非空、框架自洽。 -/
theorem goldbachFlatten_grid_consistency (n : ℕ) {q : ℕ} (hs : 0 < goldbachCount n) :
    (q + 0) * goldbachCount n = q * goldbachCount n := by
  classical
  have hA : ∀ i j : Fin (n + 1), goldbachFlatten n i j =
      ((flattenInt n i j : ℤ) : ℝ) / ((2 ^ 0 : ℕ) : ℝ) +
        ((2 ^ q : ℕ) : ℝ) * (((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j : ℤ) : ℝ) := by
    intro i j
    rw [flattenInt_cast]
    simp
  have hclose0 : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (goldbachFlatten n p q - goldbachFlatten n p q) ^ 2 < 1 := by
    simp
  have hF0 : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (goldbachFlatten n p q) ^ 2 ≤ (goldbachCount n : ℝ) := by
    rw [goldbachSqSum_eq_goldbachCount]
  exact goldbachCount_grid_rank_eq n (flattenInt n) 0 (goldbachFlatten n) hA
    (rank_flattenInt_le n) hclose0 le_rfl (by simp) hF0 hs

end GoldbachATG

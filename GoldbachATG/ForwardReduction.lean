/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# 前向归约骨架（ForwardReduction）

诚实定位：本模块**不**证明强哥德巴赫猜想。它把当前 ATG 形式化库的「方向缺口」显式化：
库中已有 `rank_flattenInt_eq : rank (ℚ化 (flattenInt n)) = goldbachCount n`（计数 → 秩的精确编码），
本模块给出其逆向读法——任何能迫使 ℚ 化展平矩阵秩 ≥ 1 的输入都给出 `0 < goldbachCount n`——
并把「迫使秩 ≥ 1」的算术/解析输入抽象为显式 `Prop` 参数（结构 `ForwardInput`），
使缺口成为一个可检查的结构字段，而不是藏在 `sorry` 里。

## 已排除的弱假设（由库内既有定理给出，本模块不重复证明）

* **OpenRegion.lean**：三条刚性前提（贴近、模同余、格点分解）全假的相图区域非空，
  且刚性下界在该区域失效（显式反例实例）——仅靠刚性/局部结构不足以迫使秩 ≥ 1。
* **SharedLabel.lean**：Goldbach 支撑的投影基数谱系给出 `a_S = m/n² < 1`，
  不满足 shared-label 对角积支撑的必要条件——「对角积支撑」型结构假设不适用于本展平。
* **SingularSeries.lean**：`main_term_positivity_not_counting` 表明有限奇异级数主项正性
  （`0 < c_X ≤ S_X(2)`）与 `goldbachCount 2 = 0` 并存——主项正性不能替代计数正性。
* **ZeroSlice.lean**：零切片排除型定理（`zero_slice_close_absurd`、`zero_slice_not_modCongr`、
  `zero_slice_zi_permBlock_not_congr`、`zero_slice_pure_grid_close_absurd`、`zero_slice_partition_gap`）
  均以 `hp : (goldbachRowSet n).Nonempty` 为前提——该前提与 `0 < goldbachCount n` 等价（结论本身），
  因此这些定理同样不能充当 `bridge`；`zero_slice_rank_zero` 只给出「秩 ≤ 0 ⇒ Zi = 0」的平凡方向。
  换言之：排除零切片所需的最小额外条件就是 `0 < rank (ℚ化 (flattenInt n))` 本身。

因此 `ForwardInput.bridge`（算术输入 ⇒ 展平秩 ≥ 1）必须包含能突破奇偶性障碍的全局/解析信息，
当前库尚未提供任何已证实例；本模块只固定归约的形状。
-/
import GoldbachATG.DivisibleRank
import Mathlib.Tactic

namespace GoldbachATG

open scoped Matrix

/-! ## 1. 秩正性 ↔ 计数正性（无条件，已证） -/

/-- `goldbachCount n > 0` 当且仅当 `flattenInt n` 的 ℚ 化秩 > 0。 -/
theorem goldbachCount_pos_iff_rank_pos (n : ℕ) :
    0 < goldbachCount n ↔
      0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  rw [rank_flattenInt_eq n]

/-- 秩 ≥ 1 的直接推论。 -/
theorem goldbachCount_pos_of_rank_pos (n : ℕ)
    (h : 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ)))) :
    0 < goldbachCount n :=
  (goldbachCount_pos_iff_rank_pos n).mpr h

/-- 与 `IsGoldbachSum` 的直接连接。 -/
theorem isGoldbachSum_of_rank_pos (n : ℕ)
    (h : 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ)))) :
    IsGoldbachSum n :=
  goldbachCount_pos_iff.mp (goldbachCount_pos_of_rank_pos n h)

/-! ## 2. 前向归约接口 -/

/-- 一个「算术/解析输入」的接口：`input` 是不提及 `flattenInt` 或 `goldbachCount`
的任意 `Prop`（由未来解析数论工作实例化），`hinput` 断言它成立，`bridge` 是当前库缺失的
ATG 桥（输入 ⇒ 展平秩 ≥ 1），作为显式结构字段而非 `sorry`。

注意：`bridge` 是唯一未证的部分。若 `input` 本身直接编码「存在 Goldbach 表示」或
「秩 ≥ 1」，则此接口退化回结论（循环）；可接受的实例化必须来自外部的素数分布/解析信息。 -/
structure ForwardInput (n : ℕ) : Type where
  input : Prop
  hinput : input
  bridge : input → 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ)))

/-- **前向归约主定理**：任何 `ForwardInput n` 给出 `0 < goldbachCount n`。 -/
theorem goldbachCount_pos_of_forwardInput (n : ℕ) (h : ForwardInput n) :
    0 < goldbachCount n :=
  goldbachCount_pos_of_rank_pos n (h.bridge h.hinput)

/-- 前向归约的 `IsGoldbachSum` 形式。 -/
theorem isGoldbachSum_of_forwardInput (n : ℕ) (h : ForwardInput n) : IsGoldbachSum n :=
  goldbachCount_pos_iff.mp (goldbachCount_pos_of_forwardInput n h)

/-- 对任意 `H : Prop`：只要已证 `H → 秩 ≥ 1`，就有 `H → 0 < goldbachCount n`。 -/
theorem goldbachCount_pos_of_imp_rank_pos (n : ℕ) {H : Prop} (hH : H)
    (h : H → 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ)))) :
    0 < goldbachCount n :=
  goldbachCount_pos_of_rank_pos n (h hH)

/-! ## 3. 等价形式：整个猜想 = 全称秩下界 -/

/-- 强哥德巴赫猜想等价于「每个偶数 `n ≥ 4` 的 ℚ 化展平矩阵秩 > 0」。
这只是 `rank_flattenInt_eq` 的重述，说明任何纯 ATG 证明最终都必须给出这一秩下界。 -/
theorem strongGoldbach_iff_rank_pos :
    StrongGoldbach ↔ ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  constructor
  · intro h n hn1 hn2
    exact (goldbachCount_pos_iff_rank_pos n).mp (goldbachCount_pos_iff.mpr (h n hn1 hn2))
  · intro h n hn1 hn2
    exact isGoldbachSum_of_rank_pos n (h n hn1 hn2)

end GoldbachATG

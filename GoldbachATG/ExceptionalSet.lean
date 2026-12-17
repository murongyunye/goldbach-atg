/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.ForwardReduction
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# GoldbachATG.ExceptionalSet

GRH 真正能承担的哥德巴赫输入是「例外集上界」，而非全称密度下界：
Hardy–Littlewood 在 GRH 下证明例外偶数的个数
`E(X) = #{4 ≤ n ≤ X | Even n ∧ ¬ IsGoldbachSum n} ≪ X^(1/2+ε)`，
但对每个偶数成立的正密度下界（`Conditional.densityHyp`）并**不**由 GRH 给出。

本模块把例外集接口形式化到 ATG 秩世界：

* `goldbachExceptions X`：到 `X` 为止的例外偶数集合（有限集）；
* `exceptionHyp θ`：`(goldbachExceptions X).card ≤ X^θ`（外部解析输入，GRH 给 θ = 1/2+ε）；
* `rank_pos_iff_not_mem_exceptions`：偶数且在范围内，非例外 ⇔ 展平秩 > 0（无条件）；
* `goldbachExceptions_empty_iff_strong`：例外集在所有范围为空 ⇔ 强哥德巴赫（条件主定理接口）。

本模块不证明 GRH，也不证明例外集上界——它固定接口并把「例外集 → ATG 秩」的推理闭合。
全部定理零 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Matrix

/-! ## 1. 例外集定义与成员刻画 -/

/-- 例外偶数集：`4 ≤ n ≤ X`、`Even n` 且 `¬ IsGoldbachSum n` 的 `n`。 -/
noncomputable def goldbachExceptions (X : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range (X + 1)).filter (fun n =>
      4 ≤ n ∧ Even n ∧ ¬ IsGoldbachSum n)

/-- `n` 是例外当且仅当 `n ≤ X`、`n ≥ 4`、偶数且无 Goldbach 表示。 -/
theorem mem_goldbachExceptions {n X : ℕ} :
    n ∈ goldbachExceptions X ↔ 4 ≤ n ∧ n ≤ X ∧ Even n ∧ ¬ IsGoldbachSum n := by
  unfold goldbachExceptions
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, h4, hne, hns⟩
    exact ⟨h4, Nat.lt_succ_iff.mp hlt, hne, hns⟩
  · rintro ⟨h4, hnX, hne, hns⟩
    exact ⟨Nat.lt_succ_iff.mpr hnX, h4, hne, hns⟩

/-! ## 2. 非例外 ⇔ 展平秩正（无条件） -/

/-- 对偶数 `n ≥ 4`，`IsGoldbachSum n` 当且仅当展平秩 > 0（重述已有等价，便于本模块用）。 -/
theorem isGoldbachSum_iff_rank_pos (n : ℕ) :
    IsGoldbachSum n ↔ 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  exact goldbachCount_pos_iff.symm.trans (goldbachCount_pos_iff_rank_pos n)

/-- 偶数且在范围内时，非例外 ⇔ 展平秩 > 0。 -/
theorem rank_pos_iff_not_mem_exceptions {n X : ℕ} (h4 : 4 ≤ n) (hnX : n ≤ X) (hne : Even n) :
    n ∉ goldbachExceptions X ↔
      0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  rw [← isGoldbachSum_iff_rank_pos n]
  constructor
  · intro hnmem
    by_contra hnot
    apply hnmem
    rw [mem_goldbachExceptions]
    exact ⟨h4, hnX, hne, hnot⟩
  · intro hIs hnmem
    exact (mem_goldbachExceptions.mp hnmem).2.2.2 hIs

/-- 偶数且在范围内、非例外 ⇒ 展平秩 > 0（上式的正向 convenience 形式）。 -/
theorem rank_pos_of_not_mem_exceptions {n X : ℕ} (h4 : 4 ≤ n) (hnX : n ≤ X) (hne : Even n)
    (hnmem : n ∉ goldbachExceptions X) :
    0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) :=
  (rank_pos_iff_not_mem_exceptions h4 hnX hne).mp hnmem

/-! ## 3. 例外集接口与条件主定理 -/

/-- **例外集假设**：存在指数 `θ` 使例外偶数个数 `E(X) ≤ X^θ`。
    GRH 给 θ = 1/2 + ε（任意 ε>0）；这是 GRH 真正能承担的输入。
    注意此假设不声称例外集空——它只控制其大小。 -/
def exceptionHyp (θ : ℝ) : Prop :=
  ∀ X : ℕ, ((goldbachExceptions X).card : ℝ) ≤ Real.rpow (X : ℝ) θ

/-- 例外集在所有范围为空 ⇔ 强哥德巴赫。这给出 bridge 的「例外集形式」条件接口。 -/
theorem goldbachExceptions_empty_iff_strong :
    (∀ X : ℕ, (goldbachExceptions X).card = 0) ↔ StrongGoldbach := by
  constructor
  · intro hempty n hn4 hne
    have hnotmem : n ∉ goldbachExceptions n := by
      intro hm
      have hcard : 0 < (goldbachExceptions n).card := Finset.card_pos.mpr ⟨n, hm⟩
      rw [hempty n] at hcard
      exact (Nat.lt_irrefl 0 hcard)
    have hIs : IsGoldbachSum n := by
      by_contra hnot
      apply hnotmem
      rw [mem_goldbachExceptions]
      exact ⟨hn4, le_refl n, hne, hnot⟩
    exact hIs
  · intro hsg X
    apply Finset.card_eq_zero.mpr
    ext n
    constructor
    · intro hn
      have hn' := (mem_goldbachExceptions.mp hn)
      exact (hn'.2.2.2 (hsg n hn'.1 hn'.2.2.1)).elim
    · intro hn
      simp at hn

end GoldbachATG

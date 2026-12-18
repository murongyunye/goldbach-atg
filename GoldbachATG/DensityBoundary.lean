/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Conditional
import GoldbachATG.ExceptionalRank
import Mathlib.Tactic

/-!
# DensityBoundary — 密度假设的去条件化边界 × 渐近密度衔接

`Conditional.densityHyp δ` 是「每个 `n ≥ 4` 的逐点密度下界」，而 GRH + 谱假设
真正能承担的是「**充分大** `n` 的渐近密度下界」。本模块把两者的差距精确形式化：

**第一部分：渐近密度衔接**（goldbachCount 渐近下界 → 全称密度假设）
* `densityHypEventually δ`：存在阈值 `N₀` 使 `max N₀ 4 ≤ n` 时密度下界成立；
* `densityHypEventually_of_density`：全称 ⇒ 渐近（取 `N₀ = 4`）；
* `densityHyp_of_eventually_and_finite`：渐近 + 有限区间 `[4, N₀)` 验证 ⇒ 全称；
* `densityHyp_iff_eventually_and_finite`：全称密度 ⇔ 渐近部分 ∧ 有限部分（等价拆分）；
* `strongGoldbach_of_eventualDensity`：衔接 `strongGoldbach_of_density` 的条件主定理。

这部分对接「解析阈值 + 有限区间机器验证」的全局 1+2 方法论：
解析输入只需给渐近部分，有限部分由数值验证覆盖。

**第二部分：去条件化边界**（密度零严格弱于逐点密度）
* `densityZeroHyp_of_densityHyp`：`densityHyp δ ∧ 0 < δ ⇒ densityZeroHyp`（正向，经强哥德巴赫中转）；
* `countDensityHyp` / `predDensityZero`：抽象计数函数 `c` 上的密度下界 / 谓词密度零；
* `oneExceptionCount`：`c 4 = 0`、`c n = n + 1`（`n ≠ 4`）——单点例外反例；
* `oneExceptionCount_predDensityZero`：例外集至多 `{4}`，故密度零；
* `oneExceptionCount_not_countDensityHyp`：但逐点密度下界（δ = 1）在 `n = 4` 失败；
* `densityZero_not_sufficient_for_density`：抽象层面密度零 ⇏ 逐点密度下界。

结论：**去条件化到密度零会丢失逐点信息**，渐近密度 + 有限验证是必要的拼接步骤。

全部声明零 `sorry`、零自定义公理，公理仅 `[propext, Classical.choice, Quot.sound]`。
-/

namespace GoldbachATG

open scoped BigOperators

/-! ## 1. 渐近密度下界（eventual 形式） -/

/-- **渐近密度下界**：存在阈值 `N₀`，对一切 `max N₀ 4 ≤ n` 成立
`δ·n/(log n)² ≤ goldbachCount n`。这是 GRH + 谱假设真正能承担的下界形态。 -/
def densityHypEventually (δ : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, max N₀ 4 ≤ n →
    δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)

/-- 全称密度假设 ⇒ 渐近密度下界（取 `N₀ = 4`）。 -/
theorem densityHypEventually_of_density {δ : ℝ} (h : densityHyp δ) : densityHypEventually δ := by
  refine ⟨4, ?_⟩
  intro n hn
  exact h n (by omega)

/-- **渐近 + 有限 ⇒ 全称**：渐近密度下界 `hEV` 加上阈值以下的有限区间验证
`hFIN`，恢复 `densityHyp δ`。这是「解析阈值 + 有限验证」拼接的密度假设版本。 -/
theorem densityHyp_of_eventually_and_finite {δ : ℝ} (hEV : densityHypEventually δ)
    (hFIN : ∀ n : ℕ, 4 ≤ n → n < Classical.choose hEV →
      δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)) : densityHyp δ := by
  intro n hn4
  let N₀ := Classical.choose hEV
  by_cases hnN : n < N₀
  · exact hFIN n hn4 hnN
  · exact (Classical.choose_spec hEV) n (by omega)

/-- 全称密度假设的等价拆分：渐近部分 ∧ 有限部分。 -/
theorem densityHyp_iff_eventually_and_finite {δ : ℝ} :
    densityHyp δ ↔ ∃ N₀ : ℕ,
      (∀ n : ℕ, max N₀ 4 ≤ n →
        δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)) ∧
      (∀ n : ℕ, 4 ≤ n → n < N₀ →
        δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)) := by
  constructor
  · intro h
    refine ⟨4, ?_, ?_⟩
    · intro n hn
      exact h n (by omega)
    · intro n hn4 _
      exact h n hn4
  · rintro ⟨N₀, hEV, hFIN⟩
    intro n hn4
    by_cases hnN : n < N₀
    · exact hFIN n hn4 hnN
    · exact hEV n (by omega)

/-- **条件主定理（渐近版）**：渐近密度 + 正性 + 有限验证 ⇒ 强哥德巴赫。
衔接 `strongGoldbach_of_density`，把解析输入的负担降到渐近部分。 -/
theorem strongGoldbach_of_eventualDensity {δ : ℝ} (hδpos : 0 < δ)
    (hEV : densityHypEventually δ)
    (hFIN : ∀ n : ℕ, 4 ≤ n → n < Classical.choose hEV →
      δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)) : StrongGoldbach :=
  strongGoldbach_of_density hδpos (densityHyp_of_eventually_and_finite hEV hFIN)

/-! ## 2. 去条件化边界：正向蕴含与严格反例 -/

/-- **正向**：正密度假设 ⇒ 例外集密度零（经强哥德巴赫中转）。
说明 `densityHyp(δ>0)` 严格强于 `densityZeroHyp`。 -/
theorem densityZeroHyp_of_densityHyp {δ : ℝ} (hδpos : 0 < δ) (h : densityHyp δ) :
    densityZeroHyp :=
  densityZeroHyp_of_strong (strongGoldbach_of_density hδpos h)

/-- 抽象计数函数 `c` 上的逐点密度下界（去条件化的测试床）。 -/
def countDensityHyp (c : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → δ * (n : ℝ) / (Real.log n) ^ 2 ≤ (c n : ℝ)

/-- 抽象谓词 `p` 的密度零：不满足 `p` 的 `n ∈ [4, X]` 个数相对 `X` 趋于 0。 -/
def predDensityZero (p : ℕ → Prop) [DecidablePred p] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (((Finset.range (X + 1)).filter (fun n => 4 ≤ n ∧ ¬ p n)).card : ℝ) ≤ ε * (X : ℝ)

/-- **单点例外反例计数**：`c 4 = 0`，其余 `c n = n + 1`（恒正且巨大）。 -/
def oneExceptionCount (n : ℕ) : ℕ := if n = 4 then 0 else n + 1

/-- 反例的例外集至多 `{4}`，故谓词密度零。 -/
theorem oneExceptionCount_predDensityZero :
    predDensityZero (fun n => 0 < oneExceptionCount n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro X hX
  have hsub : (Finset.range (X + 1)).filter (fun n => 4 ≤ n ∧ ¬ 0 < oneExceptionCount n) ⊆ {4} := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_singleton]
    have hz : oneExceptionCount n = 0 := Nat.eq_zero_of_not_pos hn.2.2
    by_contra hne4
    have hval : oneExceptionCount n = n + 1 := by simp [oneExceptionCount, hne4]
    omega
  have hcard : ((Finset.range (X + 1)).filter (fun n => 4 ≤ n ∧ ¬ 0 < oneExceptionCount n)).card ≤ 1 := by
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hinvX : 1 / ε < (X : ℝ) := lt_of_lt_of_le hN hNX
  have hone : (1 : ℝ) ≤ ε * (X : ℝ) := by
    have hlt : (1 : ℝ) < (X : ℝ) * ε := (div_lt_iff₀ hε).mp hinvX
    have hlt' : (1 : ℝ) < ε * (X : ℝ) := by simpa [mul_comm] using hlt
    exact le_of_lt hlt'
  exact le_trans (by exact_mod_cast hcard) hone

/-- 反例的逐点密度下界（δ = 1）在 `n = 4` 失败。 -/
theorem oneExceptionCount_not_countDensityHyp : ¬ countDensityHyp oneExceptionCount 1 := by
  intro h
  have h4 := h 4 (by norm_num)
  have hpos : (0 : ℝ) < (1 : ℝ) * (4 : ℝ) / (Real.log 4) ^ 2 := by
    positivity
  have hc4 : (oneExceptionCount 4 : ℝ) = 0 := by simp [oneExceptionCount]
  rw [hc4] at h4
  linarith

/-- **严格边界**：存在计数函数 `c` 与 `δ > 0`，使谓词密度零成立而逐点密度下界失败。
即密度零不足以去条件化出 `densityHyp`。 -/
theorem densityZero_not_sufficient_for_density :
    ∃ (c : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
      predDensityZero (fun n => 0 < c n) ∧ ¬ countDensityHyp c δ := by
  refine ⟨oneExceptionCount, 1, by norm_num,
    oneExceptionCount_predDensityZero, ?_⟩
  exact oneExceptionCount_not_countDensityHyp

end GoldbachATG

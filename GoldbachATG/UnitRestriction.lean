/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# GoldbachATG.UnitRestriction

圆法「特征求和桥」的单位限制接口约束（借鉴参考仓 `ma10_bridge.lean` 的 MA10 / N=12 反例，
在 Lean 4.37.0 下以本仓风格原创重写）。

参考仓证明了：带符号归一化的双线性桥右端是**单位限制**的 Type-II 和 `T×(N)`，
而原稿 MA1 §5 把 `T×(N)` 写成原始和 `rawTypeII(N)` 的字面替代在 `N = 12` 处为假——
因为非单位余项 `R_N`（`N - mn` 与 `N` 不互素的部分）在 `N = 12` 非零。

本模块不引入 DirichletCharacter / vonMangoldt / 圆法（那与 ATG 展平秩主线无关，
且参考仓 GRH/ 体积过大）。它抽取出该反例的**纯组合骨架**，并证明：

* 原始和 = 单位限制和 + 非单位余项（互斥划分，恒真）；
* 「用原始和替代单位限制和」成立当且仅当非单位余项为零；
* 在 `N = 12` 的 Type-II 指标对上，反射值 `8` 与 `12` 不互素，
  从而单位限制和为零、原始和为 1（权重恒 1），字面替代失败。

这给出未来若把圆法特征桥接入 `ForwardInput` 时必须遵守的接口约束：
桥的算术右端只能是单位限制和，不能是原始和。全部声明零 `sorry`，仅用标准三公理。
-/

namespace GoldbachATG

open scoped BigOperators

/-! ## 1. 单位限制分解（通用有限指标集） -/

/-- 单位限制和：在有限集 `s` 上只保留谓词 `p` 成立的项。 -/
def unitRestrictedSum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if p i then w i else 0

/-- 非单位余项：在有限集 `s` 上只保留谓词 `p` 不成立的项。 -/
def nonUnitSum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, if p i then 0 else w i

/-- 原始和 = 单位限制和 + 非单位余项（按谓词互斥划分）。 -/
theorem raw_eq_unit_add_nonUnit {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) :
    (∑ i ∈ s, w i) = unitRestrictedSum s p w + nonUnitSum s p w := by
  unfold unitRestrictedSum nonUnitSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : p i <;> simp [h]

/-- 若 `s` 中所有项都不满足 `p`，单位限制和为零。 -/
theorem unitRestrictedSum_eq_zero {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) (h : ∀ i ∈ s, ¬ p i) : unitRestrictedSum s p w = 0 := by
  unfold unitRestrictedSum
  apply Finset.sum_eq_zero
  intro i hi
  simp [h i hi]

/-- 字面替代（用原始和代替单位限制和）成立当且仅当非单位余项为零。 -/
theorem raw_eq_unit_iff_nonUnit_eq_zero {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) :
    (∑ i ∈ s, w i) = unitRestrictedSum s p w ↔ nonUnitSum s p w = 0 := by
  rw [raw_eq_unit_add_nonUnit s p w]
  constructor
  · intro h
    linarith
  · intro h
    rw [h, add_zero]

/-! ## 2. N = 12 的具体反例 -/

/-- Type-II 指标对的纯组合版本：`U < m`、`U < n`、`2mn < N`。 -/
def typeIIPairsPure (U N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
    (fun q => U < q.1 ∧ U < q.2 ∧ 2 * (q.1 * q.2) < N)

/-- 在 N = 12、U = 1 时唯一的 Type-II 对是 (2, 2)。 -/
theorem typeIIPairsPure_one_twelve : typeIIPairsPure 1 12 = {(2, 2)} := by
  decide

/-- 反射值 `N - mn` 与模数 `N` 互素的「单位」谓词。 -/
def reflectedUnit (N : ℕ) (q : ℕ × ℕ) : Prop :=
  (N - q.1 * q.2).Coprime N

/-- 单位谓词可判定。 -/
instance reflectedUnit_decidable (N : ℕ) (q : ℕ × ℕ) : Decidable (reflectedUnit N q) := by
  unfold reflectedUnit
  infer_instance

/-- N = 12 的唯一对 (2, 2) 上，反射值 8 与 12 不互素。 -/
theorem not_reflectedUnit_12 : ¬ reflectedUnit 12 (2, 2) := by
  decide

/-- N = 12 处单位限制和为零（权重恒 1）。 -/
theorem unitRestrictedSum_twelve_zero :
    unitRestrictedSum (typeIIPairsPure 1 12) (reflectedUnit 12) (fun _ => (1 : ℝ)) = 0 := by
  rw [typeIIPairsPure_one_twelve]
  apply unitRestrictedSum_eq_zero
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst i
  exact not_reflectedUnit_12

/-- N = 12 处原始和为 1（权重恒 1，唯一一对）。 -/
theorem rawSum_twelve_one :
    (∑ _q ∈ typeIIPairsPure 1 12, (1 : ℝ)) = 1 := by
  rw [typeIIPairsPure_one_twelve]
  simp

/-- N = 12 处字面替代失败：原始和 ≠ 单位限制和。 -/
theorem raw_ne_unitRestricted_twelve :
    (∑ _q ∈ typeIIPairsPure 1 12, (1 : ℝ)) ≠
      unitRestrictedSum (typeIIPairsPure 1 12) (reflectedUnit 12) (fun _ => (1 : ℝ)) := by
  rw [rawSum_twelve_one, unitRestrictedSum_twelve_zero]
  norm_num

/-- 非单位余项在 N = 12 处非零。 -/
theorem nonUnitSum_twelve_ne_zero :
    nonUnitSum (typeIIPairsPure 1 12) (reflectedUnit 12) (fun _ => (1 : ℝ)) ≠ 0 := by
  intro h
  have hraw := raw_eq_unit_add_nonUnit (typeIIPairsPure 1 12) (reflectedUnit 12) (fun _ => (1 : ℝ))
  rw [rawSum_twelve_one, unitRestrictedSum_twelve_zero, h, add_zero] at hraw
  norm_num at hraw

end GoldbachATG

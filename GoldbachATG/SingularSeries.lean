/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Rank

/-!
# GoldbachATG.SingularSeries

Hardy–Littlewood 奇异级数的**有限版**（ℚ 上、截断到 `p ≤ X` 的奇素数）正性下界，
以及「主项正性 ≠ 计数正性」的分离定理（严格化
Ruqing1963/6N-goldbach-autocorrelation 中的声明）：

* `primesFil X`：奇素数滤集 `3 ≤ p ≤ X`；
* `ssBase p = 1 - 1/(p-1)²`、`ssExtra n p = (p-1)/(p-2)`（`p ∣ n` 时）否则 1；
* `S_X X n = 2 * ∏_{p ∈ primesFil X} ssBase p * ssExtra n p`：有限奇异级数；
* `singularBase X = 2 * ∏_{p ∈ primesFil X} ssBase p`：基线主项 `c X`；
* `singular_series_ge_base`：`c X ≤ S_X X n`（每个 `p ∣ n` 修正因子 ≥ 1）；
* `singular_base_pos`：`0 < c X`（每因子 `1 - 1/(p-1)² > 0`，p ≥ 3）；
* `singularBase_ge_const`：显式常数下界 `2 * (3/4)^|primesFil X| ≤ c X`；
* `main_term_positivity_not_counting`：`goldbachCount 2 = 0` 而 `0 < c X` 且
  `c X ≤ S_X X 2`——存在偶数（n = 2）使 Goldbach 计数为零而有限奇异级数
  主项下界为正，即「主项的正性不蕴含（计数意义上的）正性」。

本文件不新增公理，全部闭合证明。
-/

namespace GoldbachATG

/-! ## 1. 基本构件 -/

/-- 有限奇异级数的素数滤集：`3 ≤ p ≤ X` 的素数。 -/
def primesFil (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)

/-- 基因子：`1 - 1/(p-1)²`。 -/
def ssBase (p : ℕ) : ℚ := 1 - 1 / ((p : ℚ) - 1) ^ 2

/-- 修正因子：`p ∣ n` 时为 `(p-1)/(p-2)`，否则为 `1`。 -/
def ssExtra (n p : ℕ) : ℚ :=
  if p ∣ n then ((p : ℚ) - 1) / ((p : ℚ) - 2) else 1

/-- 有限奇异级数（Hardy–Littlewood 奇异级数的截断 ℚ 版本）。 -/
def S_X (X n : ℕ) : ℚ :=
  2 * ∏ p ∈ primesFil X, ssBase p * ssExtra n p

/-- 基线主项 `c X`：去掉 `p ∣ n` 修正因子的奇异级数。 -/
def singularBase (X : ℕ) : ℚ :=
  2 * ∏ p ∈ primesFil X, ssBase p

/-- 滤集成员给出 `3 ≤ p`。 -/
theorem three_le_of_mem_primesFil {X p : ℕ} (hp : p ∈ primesFil X) : 3 ≤ p := by
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2.2
  omega

/-- `((p:ℚ) - 1)² ≥ 4`（p ≥ 3）。 -/
theorem cast_sub_one_sq_ge_four {p : ℕ} (hp : 3 ≤ p) :
    (4 : ℚ) ≤ ((p : ℚ) - 1) ^ 2 := by
  have h2 : (2 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr hp
    linarith
  nlinarith [h2]

/-! ## 2. 基因子的正性与下界 -/

/-- 基因子有显式常数下界：`3/4 ≤ ssBase p`（p ≥ 3）。 -/
theorem ssBase_ge_three_quarter {p : ℕ} (hp : 3 ≤ p) : 3 / 4 ≤ ssBase p := by
  have hsq := cast_sub_one_sq_ge_four hp
  have hpos : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := by linarith
  have hinv : (1 : ℚ) / ((p : ℚ) - 1) ^ 2 ≤ 1 / 4 := by
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) hsq
  unfold ssBase
  linarith

/-- 基因子为正：`0 < ssBase p`（p ∈ primesFil X）。 -/
theorem ssBase_pos {X p : ℕ} (hp : p ∈ primesFil X) : 0 < ssBase p := by
  have h3 := three_le_of_mem_primesFil hp
  have hsq := cast_sub_one_sq_ge_four h3
  have hpos : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 := by linarith
  have hlt : (1 : ℚ) / ((p : ℚ) - 1) ^ 2 < 1 := by
    have hle : (1 : ℚ) / ((p : ℚ) - 1) ^ 2 ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) hsq
    have : (1 : ℚ) / 4 < 1 := by norm_num
    linarith
  unfold ssBase
  linarith

/-- 修正因子 ≥ 1：`p ∣ n` 时 `(p-1)/(p-2) ≥ 1`（p ≥ 3），否则为 1。 -/
theorem ssExtra_ge_one (n : ℕ) {X p : ℕ} (hp : p ∈ primesFil X) : 1 ≤ ssExtra n p := by
  unfold ssExtra
  split_ifs with h
  · have h3 : 3 ≤ p := three_le_of_mem_primesFil hp
    have h3q : (3 : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr h3
    have hb : (0 : ℚ) < (p : ℚ) - 2 := by linarith
    rw [one_le_div_iff]
    exact Or.inl ⟨hb, by linarith⟩
  · exact le_refl 1

/-! ## 3. 主定理 -/

/-- ℚ 上的非负乘积引理（有序环上 `MulLeftMono` 不成立，故手写归纳）：每因子 ≥ 0
则乘积 ≥ 0。 -/
theorem prod_nonneg_q {f : ℕ → ℚ} {s : Finset ℕ} (h : ∀ p ∈ s, 0 ≤ f p) :
    0 ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact mul_nonneg (h p (Finset.mem_insert_self p s))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

/-- ℚ 上的逐点乘积比较引理（`Finset.prod_le_prod` 需要 `MulLeftMono`，在 ℚ 上
实例解析失败，故手写归纳）：每因子非负且逐点 ≤ 则乘积 ≤。 -/
theorem prod_le_prod_q {f g : ℕ → ℚ} {s : Finset ℕ}
    (h₀ : ∀ p ∈ s, 0 ≤ f p) (h : ∀ p ∈ s, f p ≤ g p) :
    ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    refine le_trans
      (mul_le_mul_of_nonneg_left (a := f p)
        (ih (fun q hq => h₀ q (Finset.mem_insert_of_mem hq))
          (fun q hq => h q (Finset.mem_insert_of_mem hq)))
        (h₀ p (Finset.mem_insert_self p s)))
      (mul_le_mul_of_nonneg_right (a := ∏ q ∈ s, g q)
        (h p (Finset.mem_insert_self p s))
        (prod_nonneg_q fun q hq =>
          le_trans (h₀ q (Finset.mem_insert_of_mem hq)) (h q (Finset.mem_insert_of_mem hq))))

/-- **定理 1（有限奇异级数 ≥ 基线主项）**：`c X ≤ S_X X n`。
证明：每个 `p ∣ n` 修正因子 ≥ 1，基因子为正，逐点
`ssBase p ≤ ssBase p * ssExtra n p` 后用 `prod_le_prod_q`。 -/
theorem singular_series_ge_base (X n : ℕ) : singularBase X ≤ S_X X n := by
  rw [singularBase, S_X]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod_q (fun p hp' => le_of_lt (ssBase_pos hp'))
      (fun p hp => le_mul_of_one_le_right (le_of_lt (ssBase_pos hp))
        (ssExtra_ge_one n hp))) (by norm_num : (0 : ℚ) ≤ 2)

/-- **定理 2（基线主项为正）**：`0 < c X`。
证明：每因子 `1 - 1/(p-1)² > 0`（p ≥ 3 ⟹ (p-1)² ≥ 4 > 1），`Finset.prod_pos`。 -/
theorem singular_base_pos (X : ℕ) : 0 < singularBase X := by
  rw [singularBase]
  exact mul_pos (by norm_num) (Finset.prod_pos (fun p hp => ssBase_pos hp))

/-- **推论（有限奇异级数为正）**：`0 < S_X X n` 对一切 `n` 成立。 -/
theorem singular_series_pos (X n : ℕ) : 0 < S_X X n :=
  lt_of_lt_of_le (singular_base_pos X) (singular_series_ge_base X n)

/-- **定理 4（显式常数下界）**：`2 * (3/4)^|primesFil X| ≤ c X`。
证明：每因子 ≥ 3/4，`Finset.prod_le_prod` + `Finset.prod_const`。 -/
theorem singularBase_ge_const (X : ℕ) :
    2 * (3 / 4 : ℚ) ^ (primesFil X).card ≤ singularBase X := by
  rw [singularBase]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℚ) ≤ 2)
  rw [← Finset.prod_const]
  exact prod_le_prod_q (fun p _ => by norm_num)
    (fun p hp => ssBase_ge_three_quarter (three_le_of_mem_primesFil hp))

/-- `goldbachCount 2 = 0`：2 无 Goldbach 表示（0、1、2 均无法使两个加项同为素数）。 -/
theorem goldbachCount_two : goldbachCount 2 = 0 := by decide

/-- **定理 3（分离定理：「主项正性 ≠ 计数正性」）**：
存在偶数 `n = 2` 使 Goldbach 有序计数 `goldbachCount 2 = 0`，而有限奇异级数
基线主项下界 `0 < c X` 且 `c X ≤ S_X X 2`。即有限奇异级数主项的正性
不蕴含（该计数意义上的）表示存在性——主项正性与计数正性严格分离。 -/
theorem main_term_positivity_not_counting (X : ℕ) :
    goldbachCount 2 = 0 ∧ 0 < singularBase X ∧ singularBase X ≤ S_X X 2 :=
  ⟨goldbachCount_two, singular_base_pos X, singular_series_ge_base X 2⟩

end GoldbachATG

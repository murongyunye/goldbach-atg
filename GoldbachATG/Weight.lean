/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Convolution

/-!
# GoldbachATG.Weight

素数对数权重与 Goldbach 对数相关：

* `logPrimeWeight n`：`n` 为素数时等于 `Real.log n`，否则为 `0`；
* `logPrimeWeight_nonneg` 与 `logPrimeWeight_pos_iff_prime`；
* `goldbachLogCorr n`：有序对数权相关
  `∑ p ∈ Finset.range (n + 1), logPrimeWeight p * logPrimeWeight (n - p)`；
* `goldbachLogCorr_nonneg`；
* `goldbachLogCorr_pos_iff`：对任意 `n`，正性等价于 `IsGoldbachSum n`；
* `goldbachLogCorr_eq_zero_iff_not` 与 `goldbachLogCorr_eq_sum`；
* `goldbachLogCorr_pos_iff_goldbachCount_pos`：与 `goldbachCount` 线性等价。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. 对数素数权重 -/

/-- 素数对数权重：素数处取 `Real.log n`，非素数处取 `0`。 -/
noncomputable def logPrimeWeight (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log n else 0

/-- 对数素数权重非负。 -/
theorem logPrimeWeight_nonneg (n : ℕ) : 0 ≤ logPrimeWeight n := by
  unfold logPrimeWeight
  split_ifs with h
  · have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h.one_lt
    exact le_of_lt (Real.log_pos h1)
  · exact le_refl 0

/-- 对数素数权重为正当且仅当自变量为素数（对 `0`、`1` 两边都假）。 -/
theorem logPrimeWeight_pos_iff_prime {n : ℕ} :
    0 < logPrimeWeight n ↔ Nat.Prime n := by
  unfold logPrimeWeight
  split_ifs with h
  · simp [h, Real.log_pos (by
      have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h.one_lt
      exact h1)]
  · simp [h]

/-- 非素数处以 `logPrimeWeight` 取零的显式形式。 -/
theorem logPrimeWeight_eq_zero_of_not_prime {n : ℕ} (h : ¬ Nat.Prime n) :
    logPrimeWeight n = 0 := by
  simp [logPrimeWeight, h]

/-! ## 2. 对数相关函数 -/

/-- Goldbach 对数相关：对所有有序素数对 `p + (n - p) = n` 求和
`log p * log (n - p)`。 -/
noncomputable def goldbachLogCorr (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), logPrimeWeight p * logPrimeWeight (n - p)

/-- 对数相关非负：每个求和项都是两个非负权重的乘积。 -/
theorem goldbachLogCorr_nonneg (n : ℕ) : 0 ≤ goldbachLogCorr n := by
  unfold goldbachLogCorr
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (logPrimeWeight_nonneg p) (logPrimeWeight_nonneg (n - p))

/-- 对数相关的正性精确刻画 Goldbach 表示。 -/
theorem goldbachLogCorr_pos_iff (n : ℕ) :
    0 < goldbachLogCorr n ↔ IsGoldbachSum n := by
  constructor
  · intro h
    unfold goldbachLogCorr at h
    by_contra hn
    have hzero : ∀ p ∈ Finset.range (n + 1),
        logPrimeWeight p * logPrimeWeight (n - p) = 0 := by
      intro p hp
      rw [Finset.mem_range] at hp
      by_cases hpp : Nat.Prime p
      · have hqn : ¬ Nat.Prime (n - p) := by
          intro hq
          exact hn ⟨p, n - p, hpp, hq, by omega⟩
        simp [logPrimeWeight, hpp, hqn]
      · simp [logPrimeWeight, hpp]
    rw [Finset.sum_eq_zero hzero] at h
    exact lt_irrefl (0 : ℝ) h
  · rintro ⟨p, q, hp, hq, hpq⟩
    unfold goldbachLogCorr
    have hmem : p ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    have hsub : n - p = q := by omega
    have hterm_pos : 0 < logPrimeWeight p * logPrimeWeight (n - p) := by
      apply mul_pos
      · exact logPrimeWeight_pos_iff_prime.mpr hp
      · rw [hsub]
        exact logPrimeWeight_pos_iff_prime.mpr hq
    have hsum_nonneg : ∀ x ∈ Finset.range (n + 1),
        0 ≤ logPrimeWeight x * logPrimeWeight (n - x) := fun x _ =>
      mul_nonneg (logPrimeWeight_nonneg x) (logPrimeWeight_nonneg (n - x))
    have hle := Finset.single_le_sum
      (f := fun x => logPrimeWeight x * logPrimeWeight (n - x))
      hsum_nonneg hmem
    exact lt_of_lt_of_le hterm_pos hle

/-- 对数相关等于素数对上的对数乘积之和。 -/
theorem goldbachLogCorr_eq_sum (n : ℕ) :
    goldbachLogCorr n =
      ∑ p ∈ Finset.range (n + 1),
        if Nat.Prime p ∧ Nat.Prime (n - p) then
          Real.log p * Real.log (n - p)
        else 0 := by
  unfold goldbachLogCorr
  refine Finset.sum_congr rfl ?_
  intro p hp_mem
  have hle : p ≤ n := by
    have := Finset.mem_range.mp hp_mem
    omega
  by_cases hp : Nat.Prime p
  · by_cases hq : Nat.Prime (n - p)
    · simp [logPrimeWeight, hp, hq, Nat.cast_sub hle]
    · simp [logPrimeWeight, hp, hq]
  · simp [logPrimeWeight, hp]

/-- 对数相关为零当且仅当不存在 Goldbach 表示。 -/
theorem goldbachLogCorr_eq_zero_iff_not (n : ℕ) :
    goldbachLogCorr n = 0 ↔ ¬ IsGoldbachSum n := by
  constructor
  · intro h hs
    have hpos := (goldbachLogCorr_pos_iff n).mpr hs
    linarith
  · intro hn
    have hle : goldbachLogCorr n ≤ 0 := by
      apply le_of_not_gt
      intro hpos
      exact hn ((goldbachLogCorr_pos_iff n).mp hpos)
    exact le_antisymm hle (goldbachLogCorr_nonneg n)

/-! ## 3. 与计数的关系 -/

/-- 对数相关的正性与 `goldbachCount` 的正性等价。 -/
theorem goldbachLogCorr_pos_iff_goldbachCount_pos (n : ℕ) :
    0 < goldbachLogCorr n ↔ 0 < goldbachCount n := by
  rw [goldbachLogCorr_pos_iff, goldbachCount_pos_iff]

end GoldbachATG

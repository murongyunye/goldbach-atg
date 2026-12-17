/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG

/-!
# GoldbachATG.Convolution

素数指示函数的卷积计数视角：

* `primeIndicator` 的基本取值引理；
* `goldbachConv n`：用 `Finset.sum` 写出的 Goldbach 卷积计数；
* `goldbachConv n = goldbachCount n`；
* `goldbachConv_pos_iff`：正性 ↔ `IsGoldbachSum`；
* 关于 `p ↦ n - p` 的对称性；
* 偶数 `n ≥ 4` 时由 `Nat.Prime (n - 2)` 给出的平凡表示（`p = 2`）；
* 小值核算（有序计数，按实际计算结果）：`goldbachCount 4 = 1`、`6 = 1`、`8 = 2`、`10 = 3`。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. `primeIndicator` 的基本取值 -/

theorem primeIndicator_zero : primeIndicator 0 = 0 := by
  simp [primeIndicator, Nat.not_prime_zero]

theorem primeIndicator_one : primeIndicator 1 = 0 := by
  simp [primeIndicator, Nat.not_prime_one]

theorem primeIndicator_two : primeIndicator 2 = 1 := by
  simp [primeIndicator, Nat.prime_two]

/-- 素数指示函数取值 1 当且仅当自变量为素数。 -/
theorem primeIndicator_eq_one_iff {n : ℕ} :
    primeIndicator n = 1 ↔ Nat.Prime n := by
  unfold primeIndicator
  by_cases h : Nat.Prime n
  · simp [h]
  · simp [h]

/-- `n ≠ 0` 时，`primeIndicator n ≠ 0` 与 `Nat.Prime n` 等价（也可直接用基文件中的
`primeIndicator_ne_zero_iff`）。 -/
theorem primeIndicator_ne_zero_iff_of_ne_zero {n : ℕ} (_hn : n ≠ 0) :
    primeIndicator n ≠ 0 ↔ Nat.Prime n :=
  primeIndicator_ne_zero_iff

/-- 指示函数的非负性。 -/
theorem primeIndicator_nonneg (n : ℕ) : 0 ≤ primeIndicator n := by
  unfold primeIndicator
  split_ifs <;> norm_num

/-! ## 2. 卷积计数定义 -/

/-- Goldbach 卷积计数：对 `p ∈ 0..n`，统计 `p` 与 `n - p` 同时为素数的次数
（有序计数）。 -/
def goldbachConv (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n + 1),
    (if Nat.Prime p then (1 : ℕ) else 0) *
      (if Nat.Prime (n - p) then (1 : ℕ) else 0)

/-- 单个求和项等于 `p` 与 `n - p` 同时为素数的指示。 -/
theorem goldbachConv_term_eq_indicator (n p : ℕ) :
    (if Nat.Prime p then (1 : ℕ) else 0) *
        (if Nat.Prime (n - p) then (1 : ℕ) else 0) =
      if Nat.Prime p ∧ Nat.Prime (n - p) then 1 else 0 := by
  by_cases hp : Nat.Prime p <;> by_cases hq : Nat.Prime (n - p) <;> simp [hp, hq]

/-- 卷积计数等于满足条件的有序下标集合的基数。 -/
theorem goldbachConv_eq_card_filter (n : ℕ) :
    goldbachConv n =
      ((Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card := by
  unfold goldbachConv
  simp_rw [goldbachConv_term_eq_indicator]
  exact (Finset.sum_boole (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
    (Finset.range (n + 1))).trans rfl

/-- `goldbachConv` 与 `goldbachCount` 一致。 -/
theorem goldbachConv_eq_goldbachCount (n : ℕ) :
    goldbachConv n = goldbachCount n := by
  rw [goldbachConv_eq_card_filter]
  unfold goldbachCount
  have hnodup : (List.range (n + 1)).Nodup := List.nodup_range
  have hnodup' :
      ((List.range (n + 1)).filter
        (fun p => decide (Nat.Prime p ∧ Nat.Prime (n - p) ∧ p ≤ n))).Nodup :=
    hnodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup']
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hp, hpp, hqp⟩
    refine ⟨hp, ?_⟩
    rw [decide_eq_true_iff]
    exact ⟨hpp, hqp, by omega⟩
  · rintro ⟨hp, hdec⟩
    have h := of_decide_eq_true hdec
    exact ⟨hp, h.1, h.2.1⟩

/-! ## 3. 正性与 Goldbach 表示 -/

theorem goldbachConv_pos_iff {n : ℕ} :
    0 < goldbachConv n ↔ IsGoldbachSum n := by
  rw [goldbachConv_eq_goldbachCount, goldbachCount_pos_iff]

theorem goldbachConv_pos_iff_exists (n : ℕ) :
    0 < goldbachConv n ↔
      ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p) := by
  rw [goldbachConv_eq_card_filter, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨p, hp, hpp, hqp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpp, hqp⟩⟩

/-! ## 4. 对称性：`p ↦ n - p` -/

/-- 卷积计数关于交换 `p` 与 `n - p` 对称。 -/
theorem goldbachConv_symm (n : ℕ) :
    goldbachConv n =
      ∑ p ∈ Finset.range (n + 1),
        (if Nat.Prime (n - p) then (1 : ℕ) else 0) *
          (if Nat.Prime p then (1 : ℕ) else 0) := by
  refine Finset.sum_bij (fun p _ => n - p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_range] at hp₁ hp₂
    omega
  · intro q hq
    refine ⟨n - q, ?_, ?_⟩
    · rw [Finset.mem_range] at hq ⊢
      omega
    · rw [Finset.mem_range] at hq
      omega
  · intro p hp
    rw [Finset.mem_range] at hp
    have hsub : n - (n - p) = p := by omega
    rw [hsub, mul_comm]

/-- 满足条件的下标集合在映射 `p ↦ n - p` 下不变。 -/
theorem goldbachConv_filter_map_sub (n : ℕ) :
    ((Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).image (fun p => n - p) =
      (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, hpp, hqp⟩, rfl⟩
    refine ⟨by omega, hqp, ?_⟩
    have hsub : n - (n - p) = p := by omega
    rwa [hsub]
  · rintro ⟨hq, hpq, hqq⟩
    refine ⟨n - q, ⟨by omega, hqq, ?_⟩, by omega⟩
    have hsub : n - (n - q) = q := by omega
    rwa [hsub]

/-- 表示 `(p, n - p)` 与其对偶 `(n - p, p)` 成对：过滤集合在 `p ↦ n - p` 下封闭，
不动点恰为 `p = n / 2`（当 `n` 为偶数时）。 -/
theorem goldbachConv_mem_iff_sub_mem {n p : ℕ} (hp : p ∈ Finset.range (n + 1)) :
    (Nat.Prime p ∧ Nat.Prime (n - p)) ↔
      (Nat.Prime (n - p) ∧ Nat.Prime (n - (n - p))) := by
  have hsub : n - (n - p) = p := by
    rw [Finset.mem_range] at hp
    omega
  rw [hsub]
  exact and_comm

/-- `goldbachCount` 与交换后的卷积求和一致。 -/
theorem goldbachCount_eq_symm_sum (n : ℕ) :
    goldbachCount n =
      ∑ p ∈ Finset.range (n + 1),
        (if Nat.Prime (n - p) then (1 : ℕ) else 0) *
          (if Nat.Prime p then (1 : ℕ) else 0) := by
  rw [← goldbachConv_eq_goldbachCount, goldbachConv_symm]

/-- 对任意表示 `(p, q)`，交换后 `(q, p)` 也是表示。 -/
theorem goldbachSum_swap {n p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p + q = n) :
    IsGoldbachSum n ∧ IsGoldbachSum n :=
  ⟨⟨p, q, hp, hq, hpq⟩, ⟨q, p, hq, hp, by omega⟩⟩

/-- 若 `p ≠ q`，交换得到的两个表示互异。 -/
theorem goldbachSum_swap_ne {n p q : ℕ} (_hpq : p + q = n) (hne : p ≠ q) :
    (p, q) ≠ (q, p) := by
  intro h
  exact hne (Prod.mk.inj h).1

/-- 对任意素数对 `(p, q)`，`n = p + q` 是 Goldbach 表示；对偶 `(q, p)` 亦给出同一 `n`。 -/
theorem goldbachSum_pair_of_even {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    IsGoldbachSum (p + q) :=
  ⟨p, q, hp, hq, rfl⟩

/-- 当 `p ≤ n` 时，表示 `(p, n - p)` 与其对偶 `(n - p, p)` 给出同一 `n`。 -/
theorem goldbachSum_pair_swap {n p : ℕ} (hle : p ≤ n)
    (hp : Nat.Prime p) (hq : Nat.Prime (n - p)) :
    IsGoldbachSum n ∧ IsGoldbachSum n := by
  have hsum : p + (n - p) = n := by omega
  exact ⟨⟨p, n - p, hp, hq, hsum⟩, ⟨n - p, p, hq, hp, by omega⟩⟩

/-! ## 5. 偶数 `n` 的平凡素数表示（`p = 2`） -/

/-- 若 `n ≥ 4` 且 `n - 2` 为素数，则 `n = 2 + (n - 2)` 是 Goldbach 表示。 -/
theorem isGoldbachSum_of_prime_sub_two {n : ℕ} (hn : 4 ≤ n)
    (hp : Nat.Prime (n - 2)) : IsGoldbachSum n :=
  ⟨2, n - 2, Nat.prime_two, hp, by omega⟩

/-- 对偶数 `n ≥ 4`，`Nat.Prime (n - 2)` 直接给出 Goldbach 表示。 -/
theorem isGoldbachSum_of_even_prime_sub_two {n : ℕ} (hn : 4 ≤ n) (_he : Even n)
    (hp : Nat.Prime (n - 2)) : IsGoldbachSum n :=
  isGoldbachSum_of_prime_sub_two hn hp

/-- 对应地，`goldbachConv n > 0`。 -/
theorem goldbachConv_pos_of_prime_sub_two {n : ℕ} (hn : 4 ≤ n)
    (hp : Nat.Prime (n - 2)) : 0 < goldbachConv n :=
  goldbachConv_pos_iff.mpr (isGoldbachSum_of_prime_sub_two hn hp)

/-- 具体实例：`n = 2 + p` 时 `p` 为素数即得 Goldbach 表示。 -/
theorem isGoldbachSum_two_add {p : ℕ} (hp : Nat.Prime p) : IsGoldbachSum (2 + p) :=
  ⟨2, p, Nat.prime_two, hp, rfl⟩

/-! ## 6. 小值核算 -/

/-- 4 = 2 + 2，有序计数为 1。 -/
theorem goldbachCount_four : goldbachCount 4 = 1 := by
  decide

/-- 6 = 3 + 3，有序计数为 1（1 与 5 不构成表示，5 + 1 亦不成立）。 -/
theorem goldbachCount_six : goldbachCount 6 = 1 := by
  decide

/-- 8 = 3 + 5 = 5 + 3，有序计数为 2。 -/
theorem goldbachCount_eight : goldbachCount 8 = 2 := by
  decide

/-- 10 = 3 + 7 = 5 + 5 = 7 + 3，有序计数为 3。 -/
theorem goldbachCount_ten : goldbachCount 10 = 3 := by
  decide

theorem goldbachConv_four : goldbachConv 4 = 1 := by
  rw [goldbachConv_eq_goldbachCount, goldbachCount_four]

theorem goldbachConv_six : goldbachConv 6 = 1 := by
  rw [goldbachConv_eq_goldbachCount, goldbachCount_six]

theorem goldbachConv_eight : goldbachConv 8 = 2 := by
  rw [goldbachConv_eq_goldbachCount, goldbachCount_eight]

theorem goldbachConv_ten : goldbachConv 10 = 3 := by
  rw [goldbachConv_eq_goldbachCount, goldbachCount_ten]

end GoldbachATG

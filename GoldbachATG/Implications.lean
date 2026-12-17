/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG

/-!
# GoldbachATG.Implications

强哥德巴赫猜想、弱（三元）哥德巴赫猜想与陈氏 1+2 定理之间的蕴含关系，
以及 Goldbach 表示计数的等价刻画。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-- 强哥德巴赫猜想蕴含陈氏定理（取 `N₀ = 4`）：强猜想的 `p + q` 分解中
    `q` 本身就是素数，故满足 `IsChenSum` 的「素数」分支。 -/
theorem strongGoldbach_implies_chen (h : StrongGoldbach) : ChenTheorem := by
  refine ⟨4, fun n hn he => ?_⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := h n hn he
  exact ⟨p, q, hp, Or.inl hq, hpq⟩

/-- 强哥德巴赫猜想蕴含弱（三元）哥德巴赫猜想。
    对奇数 `n ≥ 7`，`n - 3 ≥ 4` 且为偶数，强猜想给出 `n - 3 = p + q`，
    于是 `n = p + q + 3`（`n = 7` 时即 `2 + 2 + 3`）。 -/
theorem strongGoldbach_implies_ternary (h : StrongGoldbach) : TernaryGoldbach := by
  intro n hn hodd
  have hsub : 4 ≤ n - 3 := by omega
  have heven : Even (n - 3) := by
    rcases hodd with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  obtain ⟨p, q, hp, hq, hpq⟩ := h (n - 3) hsub heven
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

/-- 强哥德巴赫猜想与其 Goldbach 计数刻画等价：
    所有不小于 4 的偶数都有正的有序 Goldbach 表示数。 -/
theorem strongGoldbach_iff_count_pos :
    StrongGoldbach ↔ ∀ n : ℕ, 4 ≤ n → Even n → 0 < goldbachCount n := by
  constructor
  · intro h n hn he
    rw [goldbachCount_pos_iff]
    exact h n hn he
  · intro h n hn he
    exact goldbachCount_pos_iff.mp (h n hn he)

/-- 二元 Goldbach 表示 `p + q` 的奇偶分类：
    两素数均为奇素数时和为偶数；若有一个素数为 `2`，则为 `2 + 素数`。 -/
theorem isGoldbachSum_even_or_two_add_prime {n : ℕ} (h : IsGoldbachSum n) :
    Even n ∨ ∃ q : ℕ, Nat.Prime q ∧ n = 2 + q := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  by_cases hp2 : p = 2
  · subst hp2
    exact Or.inr ⟨q, hq, rfl⟩
  · by_cases hq2 : q = 2
    · subst hq2
      exact Or.inr ⟨p, hp, by omega⟩
    · left
      rcases hp.odd_of_ne_two hp2 with ⟨a, ha⟩
      rcases hq.odd_of_ne_two hq2 with ⟨b, hb⟩
      unfold Even
      exact ⟨a + b + 1, by omega⟩

/-- 奇数 `n` 若有二元 Goldbach 表示，则必可写成 `2 + 素数`。 -/
theorem exists_two_add_prime_of_isGoldbachSum_of_odd {n : ℕ}
    (h : IsGoldbachSum n) (ho : Odd n) :
    ∃ q : ℕ, Nat.Prime q ∧ n = 2 + q := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  rcases hp.eq_two_or_odd with hp2 | hpodd
  · exact ⟨q, hq, by omega⟩
  · by_cases hq2' : q = 2
    · subst hq2'
      exact ⟨p, hp, by omega⟩
    · exfalso
      rcases hp.odd_of_ne_two (by omega : p ≠ 2) with ⟨a, ha⟩
      rcases hq.odd_of_ne_two hq2' with ⟨b, hb⟩
      rcases ho with ⟨k, hk⟩
      omega

/-- 奇数 `n` 是二元 Goldbach 和当且仅当其可写成 `2 + 素数`。 -/
theorem isGoldbachSum_of_odd_iff {n : ℕ} (ho : Odd n) :
    IsGoldbachSum n ↔ ∃ q : ℕ, Nat.Prime q ∧ n = 2 + q := by
  constructor
  · intro h
    exact exists_two_add_prime_of_isGoldbachSum_of_odd h ho
  · rintro ⟨q, hq, rfl⟩
    exact ⟨2, q, Nat.prime_two, hq, rfl⟩

/-- 二元 Goldbach 表示的奇偶性加计数刻画。 -/
theorem isGoldbachSum_iff_count_pos_and_parity {n : ℕ} :
    IsGoldbachSum n ↔
      (Even n ∨ ∃ q : ℕ, Nat.Prime q ∧ n = 2 + q) ∧ 0 < goldbachCount n := by
  constructor
  · intro h
    exact ⟨isGoldbachSum_even_or_two_add_prime h, goldbachCount_pos_iff.mpr h⟩
  · intro h
    exact goldbachCount_pos_iff.mp h.2

/-- 正计数同样刻画 `IsGoldbachSum`，在已知奇偶分类时无需额外条件。 -/
theorem isGoldbachSum_iff_count_pos_of_even {n : ℕ} (_he : Even n) :
    IsGoldbachSum n ↔ 0 < goldbachCount n :=
  goldbachCount_pos_iff.symm

/-- 三元（弱）哥德巴赫猜想蕴含：每个不小于 10 的偶数都是四个素数之和
    （三个素数之和再加素数 3）：`n - 3 ≥ 7` 为奇数，三元表示给出
    `n - 3 = p + q + r`，于是 `n = p + q + r + 3`。 -/
theorem ternaryGoldbach_implies_even_four_primes (h : TernaryGoldbach) :
    ∀ n : ℕ, 10 ≤ n → Even n →
      ∃ p q r s : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime s ∧
        p + q + r + s = n := by
  intro n hn he
  have hodd : Odd (n - 3) := by
    rcases he with ⟨k, hk⟩
    refine ⟨k - 2, ?_⟩
    omega
  have h7 : 7 ≤ n - 3 := by omega
  obtain ⟨p, q, r, hp, hq, hr, hpqr⟩ := h (n - 3) h7 hodd
  exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩

end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG

/-!
# BoundedCheck

在 `GoldbachATG` 基础上扩展：

1. 通用有界核验引理 `goldbach_up_to_of_check`：若 `goldbachCheck N = true`，
   则所有 `k ∈ [2, N+1]` 对应的偶数 `2k` 都是 Goldbach 和；
2. 用 `native_decide` 核验更高界 `N = 10000`（覆盖 `4..20002` 的全部偶数）；
3. 若干具体偶数的构造性见证（素数对分解）；
4. `p = 2` 情形：若 `m` 为素数，则 `m + 2` 是 Goldbach 和；
   以及 `2k - 2` 为素数时 `2k` 是 Goldbach 和。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. 通用有界核验引理 -/

/-- 通用的有界核验推广：`goldbachCheck N = true` 蕴含所有 `2k`（`2 ≤ k ≤ N+1`）
都是两个素数之和。 -/
theorem goldbach_up_to_of_check {N : ℕ} (hN : goldbachCheck N = true) :
    ∀ k : ℕ, 2 ≤ k → k ≤ N + 1 → IsGoldbachSum (2 * k) := by
  intro k hk1 hk2
  unfold goldbachCheck at hN
  rw [List.all_eq_true] at hN
  have hmem : k - 2 ∈ List.range N := by
    rw [List.mem_range]
    omega
  have h' := hN (k - 2) hmem
  have hk : k - 2 + 2 = k := by omega
  simp only [hk] at h'
  exact isGoldbachSum_of_witness h'

/-! ## 2. 更高界：N = 10000，覆盖 4..20002 的偶数 -/

/-- `goldbachCheck 10000 = true`：所有 `2k`（k = 2..10001，即 4..20002 的偶数）
都是两素数之和。 -/
theorem goldbach_verified_upto_20002 : goldbachCheck 10000 = true := by
  native_decide

/-- 4..20002 的每一偶数均为 Goldbach 和。 -/
theorem goldbach_up_to_20002 (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ 10001) :
    IsGoldbachSum (2 * k) :=
  goldbach_up_to_of_check goldbach_verified_upto_20002 k hk1 hk2

/-- 以偶数 `n` 表述的版本：`4 ≤ n ≤ 20002` 且为偶数，则 `n` 是 Goldbach 和。 -/
theorem goldbach_even_up_to_20002 (n : ℕ) (hn1 : 4 ≤ n) (hn2 : n ≤ 20002)
    (hev : Even n) : IsGoldbachSum n := by
  obtain ⟨k, rfl⟩ := hev
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 10001 := by omega
  rw [show k + k = 2 * k by omega]
  exact goldbach_up_to_20002 k hk1 hk2

/-! ## 3. 构造性见证 -/

/-- 素性见证：`p` 是素数。 -/
abbrev witnessPrime (p : ℕ) : Prop := Nat.Prime p

/-- 通用构造：只要给出两个素数 `p, q` 且 `p + q = n`，即得 `IsGoldbachSum n` 见证。 -/
theorem isGoldbachSum_of_prime_pair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    IsGoldbachSum (p + q) :=
  ⟨p, q, hp, hq, rfl⟩

theorem goldbach_100 : IsGoldbachSum 100 :=
  isGoldbachSum_of_prime_pair (p := 3) (q := 97) (by norm_num) (by norm_num)

theorem goldbach_102 : IsGoldbachSum 102 :=
  isGoldbachSum_of_prime_pair (p := 5) (q := 97) (by norm_num) (by norm_num)

theorem goldbach_104 : IsGoldbachSum 104 :=
  isGoldbachSum_of_prime_pair (p := 3) (q := 101) (by norm_num) (by norm_num)

theorem goldbach_106 : IsGoldbachSum 106 :=
  isGoldbachSum_of_prime_pair (p := 3) (q := 103) (by norm_num) (by norm_num)

theorem goldbach_108 : IsGoldbachSum 108 :=
  isGoldbachSum_of_prime_pair (p := 5) (q := 103) (by norm_num) (by norm_num)

theorem goldbach_1000 : IsGoldbachSum 1000 :=
  isGoldbachSum_of_prime_pair (p := 3) (q := 997) (by norm_num) (by norm_num)

/-- 显式见证结构：记录偶数 `n` 及其素数分解 `p + q = n`。 -/
structure GoldbachWitness where
  n : ℕ
  p : ℕ
  q : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hpq : p + q = n

def witness100 : GoldbachWitness :=
  ⟨100, 3, 97, by norm_num, by norm_num, by norm_num⟩

def witness102 : GoldbachWitness :=
  ⟨102, 5, 97, by norm_num, by norm_num, by norm_num⟩

def witness104 : GoldbachWitness :=
  ⟨104, 3, 101, by norm_num, by norm_num, by norm_num⟩

theorem goldbach_100_of_witness : IsGoldbachSum witness100.n :=
  ⟨witness100.p, witness100.q, witness100.hp, witness100.hq, witness100.hpq⟩

/-! ## 4. `p = 2` 情形 -/

/-- 若 `m` 是素数，则 `m + 2 = 2 + m` 是两个素数之和。 -/
theorem isGoldbachSum_of_prime_add_two {m : ℕ} (hm : Nat.Prime m) :
    IsGoldbachSum (m + 2) :=
  ⟨2, m, Nat.prime_two, hm, by omega⟩

/-- 若 `2k - 2` 为素数，则 `2k` 是 Goldbach 和（`2 + (2k-2)`）。 -/
theorem isGoldbachSum_of_two_mul_of_prime_sub_two {k : ℕ}
    (h : Nat.Prime (2 * k - 2)) : IsGoldbachSum (2 * k) := by
  have hge : 2 * k - 2 ≥ 2 := h.two_le
  exact ⟨2, 2 * k - 2, Nat.prime_two, h, by omega⟩

/-- 4 以上偶数的 `p = 2` 情形表述：若 `n - 2` 为素数且 `4 ≤ n` 为偶数，
则 `n` 是 Goldbach 和。 -/
theorem isGoldbachSum_of_prime_sub_two {n : ℕ} (hn : 4 ≤ n) (_hev : Even n)
    (h : Nat.Prime (n - 2)) : IsGoldbachSum n :=
  ⟨2, n - 2, Nat.prime_two, h, by omega⟩

end GoldbachATG

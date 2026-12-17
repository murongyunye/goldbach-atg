/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.BoundedCheck

/-!
# BoundedCheck20000

在 `GoldbachATG.BoundedCheck` 基础上进一步扩展有限核验范围：

1. 用 `native_decide` 核验 `goldbachCheck 20000 = true`（覆盖 `4..40002` 的全部偶数）；
2. 通过 `goldbach_up_to_of_check` 推出所有 `k ∈ [2, 20001]` 对应的偶数 `2k` 都是 Goldbach 和；
3. 以偶数 `n` 表述：所有 `4 ≤ n ≤ 40002` 的偶数 `n` 都是 Goldbach 和。

实测 `native_decide` 耗时约 22 秒（Windows，Lean 4.37.0-rc2）。
本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-- `goldbachCheck 20000 = true`：所有 `2k`（k = 2..20001，即 4..40002 的偶数）
都是两素数之和。 -/
theorem goldbach_verified_upto_40002 : goldbachCheck 20000 = true := by
  native_decide

/-- 4..40002 的每一偶数均为 Goldbach 和（以 `2k` 形式表述）。 -/
theorem goldbach_up_to_40002 (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ 20001) :
    IsGoldbachSum (2 * k) :=
  goldbach_up_to_of_check goldbach_verified_upto_40002 k hk1 hk2

/-- 以偶数 `n` 表述的版本：`4 ≤ n ≤ 40002` 且为偶数，则 `n` 是 Goldbach 和。 -/
theorem goldbach_even_up_to_40002 (n : ℕ) (hn1 : 4 ≤ n) (hn2 : n ≤ 40002)
    (hev : Even n) : IsGoldbachSum n := by
  obtain ⟨k, rfl⟩ := hev
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 20001 := by omega
  rw [show k + k = 2 * k by omega]
  exact goldbach_up_to_40002 k hk1 hk2

end GoldbachATG

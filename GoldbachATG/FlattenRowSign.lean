/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 真实展平上的行符号翻转不变秩（RowScaleCriterion 的展平特化）

`RowScaleCriterion` 证明了对任意 ℚ 上有限矩阵，非零点态纯行缩放不改秩。
本模块把它**显式特化到真实展平** `flattenInt n`（映射至 ℚ 后的有限矩阵），
得到 ATG 可直接使用的具体推论：

1. `rank_flatten_row_scale_eq`：任意非零行符号/因子 s 作用于 `ℚ化(flattenInt n)`，
   秩仍等于 `goldbachCount n`（用 `rank_flattenInt_eq` 收尾）。
2. `primeSignFlip n`：按素数性取 ±1 的具体翻转——素数行（p 与 n−p 均素，即
   `goldbachRowSet n` 中的行）取 −1，其余取 +1；它处处非零。
3. `rank_prime_sign_flip_eq`：素数行符号翻转后秩仍为 `goldbachCount n`。
   这给出「符号结构不被秩看到」的具体展平实例：翻转把所有 Goldbach 表示行的符号
   取反，逐点和改变，但秩与计数不变。

ATG 意义：`goldbachCount n` 由非零行数精确编码（`rank_flattenInt_eq`），而行符号
是纯行缩放（`BoardRes`），秩对其盲。因此任何企图仅靠秩恢复「带符号相关量」的尝试
在此失效——与 `SignDetection` 的非单调见证、`ChenP2Rank` 的秩/计数分离一致。
本模块不证明强哥德巴赫；`ForwardInput.bridge` 仍是开放假设。
-/
import Mathlib
import GoldbachATG.RowScaleCriterion
import GoldbachATG.Spectral
import GoldbachATG.DivisibleRank

namespace GoldbachATG

/-! ## 1. ℚ 化展平的记号与一般行缩放推论 -/

/-- `flattenInt n` 的 ℚ 化矩阵（有限矩阵，RowScaleCriterion 适用）。 -/
noncomputable abbrev flattenQ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  (flattenInt n).map (fun z : ℤ => (z : ℚ))

/-- 任意非零点态行因子 s 作用于 ℚ 化展平，秩不变且等于 `goldbachCount n`。 -/
theorem rank_flatten_row_scale_eq (n : ℕ) (s : Fin (n + 1) → ℚ)
    (hs : ∀ i, s i ≠ 0) :
    Matrix.rank (Matrix.diagonal s * flattenQ n) = goldbachCount n := by
  rw [rank_row_scale_eq (flattenQ n) s hs, flattenQ, rank_flattenInt_eq n]

/-! ## 2. 素数行符号翻转的具体推论 -/

/-- 素数行符号：行 p 属于 `goldbachRowSet n`（p 与 n−p 均素）时取 −1，否则 +1。 -/
def primeSignFlip (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  if i ∈ goldbachRowSet n then -1 else 1

/-- 素数行符号翻转处处非零。 -/
theorem primeSignFlip_ne_zero (n : ℕ) (i : Fin (n + 1)) : primeSignFlip n i ≠ 0 := by
  unfold primeSignFlip
  split_ifs <;> norm_num

/-- 素数行符号翻转不改秩：翻转后秩仍为 `goldbachCount n`。
    这把所有 Goldbach 表示行的符号取反，逐点和改变，但秩（= 计数）不变。 -/
theorem rank_prime_sign_flip_eq (n : ℕ) :
    Matrix.rank (Matrix.diagonal (primeSignFlip n) * flattenQ n) = goldbachCount n :=
  rank_flatten_row_scale_eq n (primeSignFlip n) (primeSignFlip_ne_zero n)

end GoldbachATG

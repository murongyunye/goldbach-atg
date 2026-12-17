/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# Goldbach 相图开放区的任意 n 推广（OpenRegionUnbounded）

`OpenRegion.lean` 给出 `n = 5` 的单例开放区反例。本模块把该实例推广到
**任意具有 Goldbach 表示（`0 < goldbachCount n`）的 `n`**：同一构造
`b = q = 1`、`Zi = 0`、`Ki = 全 1`、`L = 常数 2` 对所有 `n` 都满足
开放区的四条几何前提（格点分解、`Ki ≠ 0`、非贴近、低秩），并且由
`goldbachConv_pos_iff_exists` 提取到的素对 `(p, n-p)` 给出素行子块上
模 `2` 不同余的见证。

主结果：
* `openRegion_unbounded`：任意 `n` 的开放区非空（含正计数假设）；
* `openRegion_not_modCongr`：任意 `n` 的模同余前提失效（含素对见证）；
* `forwardInput_of_openRegion`：把外部算术输入装进 `ForwardInput n`
  并接进 `ForwardReduction` 主链，复原 `IsGoldbachSum n`。

开放区的意义：三刚性前提（贴近、模同余、纯格）在开放区内全部失效，
故 `ForwardInput.bridge` 不能由这些内部几何前提给出，必须由外部
解析/算术输入承担；本文件仅固定这一接口，不伪造新的数论定理。
全部证明完整，不新增公理。
-/

import GoldbachATG.DivisibleRank
import GoldbachATG.ForwardReduction
import GoldbachATG.Convolution
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 开放区非空：任意 n 的统一构造 -/

/-- **开放区非空（任意 n）**：对任意满足 `0 < goldbachCount n` 的 `n`，存在
`b = q = 1`、`Zi = 0`、`Ki = 全 1`、`L = 常数 2` 的实例，满足格点分解、
`Ki ≠ 0`、非贴近（平方距离和 ≥ 1）、`rank (Zi.map cast) ≤ 0`。

非贴近取 `(0,0)` 处单项：`goldbachFlatten n 0 0 = 0`（0 非素数），
故 `(2 − 0)² = 4 ≥ 1`；两级 `Finset.single_le_sum` 沿用 `OpenRegion.lean`
的模式，`(0 : Fin (n+1))` 由 `Finset.mem_univ` 给出。 -/
theorem openRegion_unbounded (n : ℕ) (hg : 0 < goldbachCount n) :
    ∃ (b q : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      1 ≤ b ∧ 1 ≤ q ∧ Ki ≠ 0 ∧
      (∀ i j : Fin (n + 1), L i j =
        (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (1 : ℝ) ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (L i j - goldbachFlatten n i j) ^ 2 ∧
      Matrix.rank (Zi.map (fun z : ℤ => (z : ℚ))) ≤ 0 ∧
      0 < goldbachCount n := by
  refine ⟨1, 1, fun _ _ => (2 : ℝ), 0, fun _ _ => (1 : ℤ),
    le_refl 1, le_refl 1, ?_, ?_, ?_, ?_, hg⟩
  · intro hne
    have h00 : ((fun _ _ : Fin (n + 1) => (1 : ℤ)) (0 : Fin (n + 1)) (0 : Fin (n + 1))) = 0 :=
      congrFun (congrFun hne (0 : Fin (n + 1))) (0 : Fin (n + 1))
    norm_num at h00
  · intro i j
    simp only [Matrix.zero_apply, Int.cast_zero]
    norm_num
  · have hz : ∀ a b : Fin (n + 1),
        (0 : ℝ) ≤ ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten n a b) ^ 2 :=
      fun _ _ => sq_nonneg _
    have hzero : goldbachFlatten n (0 : Fin (n + 1)) (0 : Fin (n + 1)) = (0 : ℝ) := by
      rcases goldbachFlatten_entry_zero_or_one n (0 : Fin (n + 1)) (0 : Fin (n + 1)) with h0 | h1
      · exact h0
      · exfalso
        have hmem := goldbachFlatten_apply_eq_one_iff.mp h1
        exact Nat.not_prime_zero hmem.2.1
    have hterm : ((2 : ℝ) - goldbachFlatten n (0 : Fin (n + 1)) (0 : Fin (n + 1))) ^ 2 = 4 := by
      rw [hzero]
      norm_num
    have h1 : ((2 : ℝ) - goldbachFlatten n (0 : Fin (n + 1)) (0 : Fin (n + 1))) ^ 2
        ≤ ∑ b : Fin (n + 1),
            ((fun _ _ => (2 : ℝ)) (0 : Fin (n + 1)) b - goldbachFlatten n (0 : Fin (n + 1)) b) ^ 2 :=
      Finset.single_le_sum (fun b _ => hz (0 : Fin (n + 1)) b) (Finset.mem_univ (0 : Fin (n + 1)))
    have h2 : (∑ b : Fin (n + 1),
            ((fun _ _ => (2 : ℝ)) (0 : Fin (n + 1)) b - goldbachFlatten n (0 : Fin (n + 1)) b) ^ 2)
        ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten n a b) ^ 2 :=
      Finset.single_le_sum
        (f := fun a : Fin (n + 1) =>
          ∑ b : Fin (n + 1), ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten n a b) ^ 2)
        (fun a _ => Finset.sum_nonneg (fun b _ => hz a b)) (Finset.mem_univ (0 : Fin (n + 1)))
    calc
      (1 : ℝ) ≤ ((2 : ℝ) - goldbachFlatten n (0 : Fin (n + 1)) (0 : Fin (n + 1))) ^ 2 := by
        rw [hterm]
        norm_num
      _ ≤ ∑ b : Fin (n + 1),
          ((fun _ _ => (2 : ℝ)) (0 : Fin (n + 1)) b - goldbachFlatten n (0 : Fin (n + 1)) b) ^ 2 := h1
      _ ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          ((fun _ _ => (2 : ℝ)) a b - goldbachFlatten n a b) ^ 2 := h2
  · exact le_of_eq Matrix.rank_zero

/-! ## 2. 模同余前提失效：任意 n 的素对见证 -/

/-- **模同余前提失效（任意 n）**：同一统一构造下，由 `0 < goldbachCount n`
经 `goldbachConv_pos_iff_exists` 得到素对 `(p, n-p)`，取
`i = ⟨p, _⟩`、`j = ⟨n-p, _⟩ : PIdx n`。此时 `L ≡ 0 (mod 2)` 而
`flattenInt n p (n-p) = 1`，故 `ModRigidity` 的模 `2^q` 同余前提
不可能成立：这是开放区与刚性区分离的直接证据。 -/
theorem openRegion_not_modCongr (n : ℕ) (hg : 0 < goldbachCount n) :
    ∃ (b q : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
        (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      1 ≤ b ∧ 1 ≤ q ∧ Ki ≠ 0 ∧
      (∀ i j : Fin (n + 1), (L i j : ℚ) =
        (Zi i j : ℚ) / ((2 ^ b : ℕ) : ℚ) + ((2 ^ q : ℕ) : ℚ) * (Ki i j : ℚ)) ∧
      Matrix.rank (Zi.map (fun z : ℤ => (z : ℚ))) ≤ 0 ∧
      (∃ i j : PIdx n,
        ((L (i : Fin (n + 1)) (j : Fin (n + 1)) : ℤ) : ZMod (2 ^ 1)) ≠
          (flattenInt n (i : Fin (n + 1)) (j : Fin (n + 1)) : ZMod (2 ^ 1))) ∧
      0 < goldbachCount n := by
  have hconv : 0 < goldbachConv n := by
    rw [goldbachConv_eq_goldbachCount]
    exact hg
  obtain ⟨p, hprange, hpp, hqp⟩ := (goldbachConv_pos_iff_exists n).mp hconv
  have hp_lt : p < n + 1 := Finset.mem_range.mp hprange
  have hp_le : p ≤ n := Nat.le_of_lt_succ hp_lt
  let i : PIdx n := ⟨⟨p, hp_lt⟩, by
    simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpp, hqp⟩⟩
  let j : PIdx n := ⟨⟨n - p, by omega⟩, by
    simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact hqp
    · have hsub : n - (n - p) = p := by omega
      rwa [hsub]⟩
  have hflat : flattenInt n (i : Fin (n + 1)) (j : Fin (n + 1)) = (1 : ℤ) := by
    have hsum : p + (n - p) = n := by omega
    have hgf : goldbachFlatten n (i : Fin (n + 1)) (j : Fin (n + 1)) = (1 : ℝ) := by
      apply goldbachFlatten_apply_eq_one_iff.mpr
      exact ⟨hsum, hpp, hqp⟩
    simp [flattenInt, i, j, hgf]
  refine ⟨1, 1, fun _ _ => (2 : ℤ), 0, fun _ _ => (1 : ℤ),
    le_refl 1, le_refl 1, ?_, ?_, ?_, ?_, hg⟩
  · intro hne
    have h00 : ((fun _ _ : Fin (n + 1) => (1 : ℤ)) (0 : Fin (n + 1)) (0 : Fin (n + 1))) = 0 :=
      congrFun (congrFun hne (0 : Fin (n + 1))) (0 : Fin (n + 1))
    norm_num at h00
  · intro a b
    simp only [Matrix.zero_apply, Int.cast_zero]
    norm_num
  · exact le_of_eq Matrix.rank_zero
  · refine ⟨i, j, ?_⟩
    dsimp
    rw [hflat]
    norm_num only [pow_one]
    intro heq
    have hz : (1 : ZMod 2) = 0 := by
      rw [← heq]
      exact ZMod.natCast_self 2
    exact one_ne_zero hz

/-! ## 3. 接进 ForwardReduction 主链 -/

/-- **强化链接**：把具体算术输入 `0 < goldbachCount n` 装进 `ForwardInput n`。

这里 `bridge` 直接使用 ATG 自身的精确秩编码 `goldbachCount_pos_iff_rank_pos`
（即 `rank_flattenInt_eq`）把输入翻译成展平秩正性，没有引入新公理或循环定义。
开放区的意义恰在于：三刚性前提无法内部提供该 `bridge`——同一构造满足全部
几何前提却使刚性结论失效——因此真实证明中 `input` 必须由外部素数分布/
解析信息实例化；本文件把这一外部输入显式化并接进主链。 -/
def forwardInput_of_openRegion (n : ℕ) (hg : 0 < goldbachCount n) : ForwardInput n where
  input := 0 < goldbachCount n
  hinput := hg
  bridge := fun h => (goldbachCount_pos_iff_rank_pos n).mp h

/-- 上述具体实例接进 `ForwardReduction` 主链后，`IsGoldbachSum n` 可复原。 -/
theorem isGoldbachSum_of_openRegion_forwardInput (n : ℕ) (hg : 0 < goldbachCount n) :
    IsGoldbachSum n :=
  isGoldbachSum_of_forwardInput n (forwardInput_of_openRegion n hg)

end GoldbachATG

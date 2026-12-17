/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 符号矩阵的限制单调障碍（AtgBarrier 数学内容的独立重证）

来源：goldbach-proofs discussion #11360 附 gist 里的 `AtgBarrier.lean`
（研究台已验收，标准三公理）。原文件依赖外部张量布局库 TensorLayout
（arcadiastra 移植 OpenAI/math）。本模块用自足的 `IsPure` / `BoardRes` 定义
抓住同一数学本质，不引入任何外部依赖，纯 Mathlib。

在 2×2 棋盘上：white 恒为 1，striped 按行取 ±1（第一行 1、第二行 −1）。
striped 是「纯因子」（只依赖行坐标），因此 white 乘 striped 得 striped、
striped 乘 striped 又得 white，二者互相处于「限制」关系 `BoardRes`。
由单调性，任何 `BoardRes`-单调量 H 满足 `H white = H striped`；
但逐点求和 `∑ white = 4`、`∑ striped = 0`。

这精确形式化了 ATG 的 price 障碍：只看「沿纯因子缩放」单调的量，
无法区分总和不同的两个符号结构——秩、谱范数这类单调量因此不能单独恢复
带符号的相关和。它解释了为什么 ATG 的纯秩下界无法直接给出 Goldbach 计数正性。
-/
import Mathlib

namespace GoldbachATG

/-! ## 2×2 符号矩阵的互相限制与单调障碍 -/

/-- 二值坐标与棋盘格子。 -/
abbrev Bit := Fin 2
abbrev Pair := Bit × Bit

/-- 纯因子：取值只依赖第一坐标（沿第二坐标恒定）。 -/
def IsPure (c : Pair → ℝ) : Prop :=
  ∀ p q : Pair, p.1 = q.1 → c p = c q

/-- 限制关系：`b` 由 `a` 逐点乘一个纯因子 `c` 得到。 -/
def BoardRes (a b : Pair → ℝ) : Prop :=
  ∃ c : Pair → ℝ, IsPure c ∧ ∀ p, b p = a p * c p

/-- 白矩阵：所有格子取值为 1。 -/
def whiteBoard (_ : Pair) : ℝ := 1

/-- 条纹矩阵：第一行为 1、第二行为 −1。 -/
def stripeBoard (p : Pair) : ℝ := if p.1 = 0 then 1 else -1

private lemma stripeBoard_isPure : IsPure stripeBoard := by
  intro p q hpq
  unfold stripeBoard
  rw [hpq]

private lemma stripeBoard_mul_self : ∀ p : Pair, stripeBoard p * stripeBoard p = 1 := by
  intro p
  unfold stripeBoard
  split_ifs <;> norm_num

/-- white 与 striped 互相处于限制关系：white × striped = striped，striped × striped = white。 -/
theorem board_mutual_res :
    BoardRes whiteBoard stripeBoard ∧ BoardRes stripeBoard whiteBoard := by
  constructor
  · refine ⟨stripeBoard, stripeBoard_isPure, ?_⟩
    intro p
    unfold whiteBoard
    simp
  · refine ⟨stripeBoard, stripeBoard_isPure, ?_⟩
    intro p
    rw [stripeBoard_mul_self p]
    rfl

/-- 逐点和：white 为 4，striped 为 0。 -/
theorem board_totals :
    (∑ p : Pair, whiteBoard p) = 4 ∧ (∑ p : Pair, stripeBoard p) = 0 := by
  constructor
  · simp [whiteBoard]
  · simp [stripeBoard, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- 单调障碍：任何对 `BoardRes` 单调的泛函 H 在 white 与 striped 上取相同值，
    但两者逐点和不同。 -/
theorem board_no_separation (H : (Pair → ℝ) → ℝ)
    (mono : ∀ a b, BoardRes a b → H b ≤ H a) :
    H whiteBoard = H stripeBoard ∧
      (∑ p : Pair, whiteBoard p) ≠ ∑ p : Pair, stripeBoard p := by
  constructor
  · exact le_antisymm
      (mono _ _ board_mutual_res.2)
      (mono _ _ board_mutual_res.1)
  · rw [board_totals.1, board_totals.2]
    norm_num

end GoldbachATG

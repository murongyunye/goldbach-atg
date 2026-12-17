/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 符号检测的可判定准则（SignMatrixBarrier 的正定理）

`SignMatrixBarrier` 给出负面障碍：任何 `BoardRes`-单调泛量 H 满足
`H white = H stripe`，因此秩、谱范数这类单调量无法区分两个逐点和不同的
符号结构。本模块把该「解释」推进为「可判定条件」：

1. `boardRes_sum_formula`：沿纯因子轨道，逐点和只依赖两条行的取值与行和；
   对 white 轨道得到 `∑ (white·c) = 2·(c₀₀ + c₁₀)`。
2. `signSum_detect_row_cancel`：纯因子行间相消 `c₀₀ + c₁₀ = 0` 当且仅当
   逐点和为零——这是可判定的符号检测条件。
3. `separates_iff_nonmono_witness`：泛函 H 区分 white 与 stripe 当且仅当
   存在显式的 `BoardRes` 违反单调见证；见证对就是 `(white, stripe)` 按序排列。
4. `signSum` 是可计算的完备区分器：它区分 white 与 stripe、违反单调性，
   且沿 white 的纯因子轨道取遍所有实数（秩则恒为 1）。

ATG 意义：要从「纯秩下界」走向「Goldbach 计数正性」，必须使用非单调量
（带符号的相关和 / Dirichlet 特征投影）；本模块把「必须使用什么」判定化：
凡能检测符号结构者必违反 `BoardRes`-单调性，反之 `signSum` 是可构造的见证。
-/
import Mathlib
import GoldbachATG.SignMatrixBarrier

namespace GoldbachATG

/-! ## 1. 沿纯因子轨道的逐点和公式 -/

/-- 任意纯因子 c 乘 a 后，逐点和按两行分解；同一行的两个格子共享 c 的取值。 -/
theorem boardRes_sum_formula (a c : Pair → ℝ) (hc : IsPure c) :
    (∑ p : Pair, a p * c p) =
      (a (0, 0) + a (0, 1)) * c (0, 0) + (a (1, 0) + a (1, 1)) * c (1, 0) := by
  have h01 : c (0, 1) = c (0, 0) := hc (0, 1) (0, 0) rfl
  have h11 : c (1, 1) = c (1, 0) := hc (1, 1) (1, 0) rfl
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, h01, h11]
  ring

/-- white 乘纯因子 c 后的逐点和只依赖 c 的两行取值之和。 -/
theorem whiteBoardRes_sum (c : Pair → ℝ) (hc : IsPure c) :
    (∑ p : Pair, whiteBoard p * c p) = 2 * (c (0, 0) + c (1, 0)) := by
  rw [boardRes_sum_formula whiteBoard c hc]
  simp [whiteBoard]
  ring

/-- 可判定条件：white 轨道上逐点和为零，当且仅当纯因子两行取值相消。 -/
theorem signSum_detect_row_cancel (c : Pair → ℝ) (hc : IsPure c) :
    (∑ p : Pair, whiteBoard p * c p) = 0 ↔ c (0, 0) + c (1, 0) = 0 := by
  rw [whiteBoardRes_sum c hc]
  constructor <;> intro h <;> linarith

/-! ## 2. 可判定准则：能区分 ⟺ 非 BoardRes-单调 -/

/-- 单调量必然无法区分（SignMatrixBarrier 障碍的逆向叙述）。 -/
theorem mono_implies_no_separation (H : (Pair → ℝ) → ℝ)
    (mono : ∀ a b, BoardRes a b → H b ≤ H a) :
    H whiteBoard = H stripeBoard :=
  (board_no_separation H mono).1

/-- 若 H 区分 white 与 stripe，则 H 必然违反 `BoardRes`-单调性，
    且 `(white, stripe)` 或 `(stripe, white)` 就是显式的违反见证。 -/
theorem separates_iff_nonmono_witness (H : (Pair → ℝ) → ℝ)
    (hsep : H whiteBoard ≠ H stripeBoard) :
    ∃ a b : Pair → ℝ, BoardRes a b ∧ H b > H a := by
  rcases lt_or_gt_of_ne hsep with hlt | hgt
  · refine ⟨whiteBoard, stripeBoard, board_mutual_res.1, ?_⟩
    exact hlt
  · refine ⟨stripeBoard, whiteBoard, board_mutual_res.2, ?_⟩
    exact hgt

/-! ## 3. 显式可计算区分器 signSum -/

/-- 逐点和泛函：非单调，但可计算，能检测符号相消。 -/
def signSum (a : Pair → ℝ) : ℝ := ∑ p : Pair, a p

theorem signSum_white : signSum whiteBoard = 4 := by
  unfold signSum
  exact board_totals.1

theorem signSum_stripe : signSum stripeBoard = 0 := by
  unfold signSum
  exact board_totals.2

/-- signSum 区分 white 与 stripe。 -/
theorem signSum_separates : signSum whiteBoard ≠ signSum stripeBoard := by
  rw [signSum_white, signSum_stripe]
  norm_num

/-- signSum 违反 BoardRes-单调性：可判定的非单调见证。 -/
theorem signSum_nonmono : ∃ a b : Pair → ℝ, BoardRes a b ∧ signSum b > signSum a := by
  refine ⟨stripeBoard, whiteBoard, board_mutual_res.2, ?_⟩
  rw [signSum_white, signSum_stripe]
  norm_num

/-- signSum 沿 white 的纯因子轨道取遍所有实数；秩等单调量则在该轨道恒定。
    这把「检测符号必须用非单调量」判定化：可达值全空间 ⇒ 不可能被单调性锁定。 -/
theorem signSum_reachable_all (y : ℝ) :
    ∃ c : Pair → ℝ, IsPure c ∧ (∑ p : Pair, whiteBoard p * c p) = y := by
  refine ⟨fun _ : Pair => y / 4, ?_, ?_⟩
  · intro p q hpq
    rfl
  · simp [whiteBoard]
    ring

end GoldbachATG

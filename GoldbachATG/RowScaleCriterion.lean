/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 纯行缩放的秩盲性与一般棋盘相消判据（可判定条件的维度推广）

`SignDetection` 在 2×2 toy 上给出可判定条件：white 轨道逐点和为零 ⟺ 纯因子两行相消，
并证明「能区分符号 ⟺ 违反 `BoardRes`-单调性」。本模块把它推广到任意维度，
并补上判据的理论根基——**秩盲性的一般定理**：

1. `rank_row_scale_eq`：任意 m×n 矩阵，非零点态纯行因子 c 的对角缩放保持秩。
   `BoardRes a b`（b(i,j) = a(i,j)·c(i)，c 只依赖行）在矩阵世界里恰是左乘对角矩阵
   `B = diag(c)·A`；因子非零时秩不变，故秩在整条 `BoardRes` 轨道上恒定——
   这就是 SignMatrixBarrier / SignDetection 中「秩无法检测符号相消」的一般原因，
   直接适用于真实展平 `flattenInt n`（映射至 ℚ 后为有限矩阵）。
2. `rank_white_eq_stripe`：white/stripe 的矩阵形式同秩，作为推论。
3. 一般棋盘加权和公式 `board_sum_formula` 与相消判据 `white_sum_row_cancel`：
   加权和为 0 ⟺ 行因子之和为 0（列数非零），把 2×2 判据推广到任意有限横盘。

ATG 意义：从 toy 到真实展平，秩对纯行符号缩放一律不变，因此任何仅靠秩的量都不能
检测 `goldbachCount` 所依赖的带符号结构；判定符号必须走出 `BoardRes`-单调类，
这与 `SignDetection` 的非单调见证和 `ChenP2Rank.chen_rank_gap_exact` 一致。
-/
import Mathlib
import GoldbachATG.SignMatrixBarrier
import GoldbachATG.SignDetection

namespace GoldbachATG

/-! ## 1. 纯行缩放下秩不变（BoardRes 的矩阵化推广） -/

/-- 非零点态纯行因子 c 的对角缩放保持秩：`(diag c · A).rank = A.rank`。
    这是 `BoardRes` 的矩阵形式（b(i,j)=a(i,j)·c(i)），说明秩在整条符号缩放轨道上恒定。 -/
theorem rank_row_scale_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin m → ℚ)
    (hc : ∀ i, c i ≠ 0) :
    (Matrix.diagonal c * A).rank = A.rank := by
  apply le_antisymm
  · exact Matrix.rank_mul_le_right (Matrix.diagonal c) A
  · have hleft : Matrix.diagonal (fun i => (c i)⁻¹) * (Matrix.diagonal c * A) = A := by
      ext i j
      simp only [Matrix.diagonal_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (hc i), one_mul]
    calc
      A.rank = (Matrix.diagonal (fun i => (c i)⁻¹) * (Matrix.diagonal c * A)).rank := by
        rw [hleft]
      _ ≤ (Matrix.diagonal c * A).rank :=
        Matrix.rank_mul_le_right (Matrix.diagonal (fun i => (c i)⁻¹)) (Matrix.diagonal c * A)

/-- 无零点假设时的单侧不等式：纯行缩放秩不增。 -/
theorem rank_row_scale_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (c : Fin m → ℚ) :
    (Matrix.diagonal c * A).rank ≤ A.rank :=
  Matrix.rank_mul_le_right (Matrix.diagonal c) A

/-! ## 2. white/stripe 矩阵形式的同秩推论 -/

/-- white 矩阵：全为 1。 -/
def whiteMatrixQ (m n : ℕ) : Matrix (Fin m) (Fin n) ℚ := fun _ _ => 1

/-- stripe 矩阵：按行取 ±1（纯行因子作用于 white）。 -/
def stripeMatrixQ (m n : ℕ) : Matrix (Fin m) (Fin n) ℚ :=
  fun i _ => if (i : ℕ) = 0 then (1 : ℚ) else -1

/-- stripe 是 white 的非零纯行缩放。 -/
theorem stripe_eq_row_scale (m n : ℕ) :
    stripeMatrixQ m n =
      Matrix.diagonal (fun i : Fin m => if (i : ℕ) = 0 then (1 : ℚ) else -1) * whiteMatrixQ m n := by
  ext i j
  simp [stripeMatrixQ, whiteMatrixQ]

/-- white 与 stripe 同秩：秩盲于行符号翻转的严格推论。 -/
theorem rank_white_eq_stripe (m n : ℕ) :
    (whiteMatrixQ m n).rank = (stripeMatrixQ m n).rank := by
  let c : Fin m → ℚ := fun i => if (i : ℕ) = 0 then (1 : ℚ) else -1
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    dsimp [c]
    split_ifs <;> norm_num
  rw [stripe_eq_row_scale m n, rank_row_scale_eq (whiteMatrixQ m n) c hc]

/-! ## 3. 一般棋盘的加权和相消判据 -/

/-- 加权和按行分解：纯行因子 c 下 `∑ a·c = ∑_i c(i)·(行和)`。 -/
theorem board_sum_formula {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι × κ → ℝ) (c : ι → ℝ) :
    (∑ p : ι × κ, a p * c p.1) = ∑ i : ι, c i * ∑ j : κ, a (i, j) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- 一般 white 棋盘的相消判据：加权和为 0 ⟺ 行因子之和为 0
    （ κ 非空 ⇒ 列数为正，可约去）。 -/
theorem white_sum_row_cancel {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (c : ι → ℝ) :
    (∑ p : ι × κ, (1 : ℝ) * c p.1) = 0 ↔ ∑ i : ι, c i = 0 := by
  rw [board_sum_formula]
  have hcol : (Fintype.card κ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := κ))
  have hsum : (∑ _j : κ, (1 : ℝ)) = (Fintype.card κ : ℝ) := by simp
  rw [hsum]
  rw [← Finset.sum_mul]
  exact mul_eq_zero.trans (or_iff_left hcol)

end GoldbachATG

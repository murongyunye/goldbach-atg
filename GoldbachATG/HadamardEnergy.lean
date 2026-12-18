/-
  HadamardEnergy.lean
  ===================

  把已完成的两条 det 上界工具链接起来，并形式化「Hadamard 逐行界严格强于
  DetUpper 的 AM–GM 全局界」这一事实（此前只是文档 §6.56 的声称，缺形式化证据）：

    1. 逐行平方和之积 ≤ (总平方和 / n) ^ n
       —— 直接把 DetUpper.prod_le_pow_sum_div_card 作用在行能量族上；AM ≥ GM。
       等号当且仅当各行能量相等。

    2. 由此 Hadamard 路径独立推出 DetUpper 的 AM–GM 上界：
       det² ≤ ∏ 行能量 ≤ (总能量/n)^n —— 给出 AM–GM det 界的第二证明。

    3. 逐行能量预算版 det 上界：若第 i 行平方和 ≤ cᵢ，则 det² ≤ ∏ cᵢ。

    4. 逐行预算之和 ≤ C 时 ∏ cᵢ ≤ (C/n)^n —— 把逐行预算收回到全局能量界，
       与 §3 串成 det² ≤ ∏cᵢ ≤ (C/n)^n 的完整链。

  纯 Mathlib + 复用 GoldbachATG.HadamardDetBound / DetUpper，标准三公理、无占位声明。
  诚实边界：det 上界工具链内部的关系定理，不触碰 ForwardInput.bridge、
  不提供哥德巴赫正性证明。
-/
import Mathlib
import GoldbachATG.HadamardDetBound
import GoldbachATG.DetUpper

open scoped BigOperators

namespace GoldbachATG

noncomputable section

/-- 逐行平方和之积不超过 AM–GM 全局界：Hadamard 逐行界严格强于 AM–GM 全局界。 -/
theorem prod_row_sum_sq_le_pow_sum_sq_div_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ≤
      ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) / (n : ℝ)) ^ n := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    (prod_le_pow_sum_div_card Finset.univ
      (fun i : Fin n => ∑ j : Fin n, (A i j) ^ 2)
      (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))))

/-- Hadamard 路径独立推出 DetUpper 的 AM–GM det 上界（第二证明）。 -/
theorem det_sq_le_amgm_via_hadamard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 ≤ ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) / (n : ℝ)) ^ n := by
  exact (abs_det_sq_le_prod_row_sum_sq A).trans (prod_row_sum_sq_le_pow_sum_sq_div_card A)

/-- 逐行能量预算下的 det 上界：若第 i 行平方和 ≤ cᵢ，则 det² ≤ ∏ cᵢ。 -/
theorem det_sq_le_prod_of_row_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (hc : ∀ i, ∑ j : Fin n, (A i j) ^ 2 ≤ c i) :
    A.det ^ 2 ≤ ∏ i : Fin n, c i := by
  calc
    A.det ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := abs_det_sq_le_prod_row_sum_sq A
    _ ≤ ∏ i : Fin n, c i := by
      gcongr with i
      exact hc i

/-- 逐行预算之和 ≤ C 时 ∏ cᵢ ≤ (C/n)^n（需 cᵢ ≥ 0）；n = 0 时两边同为 1。 -/
theorem prod_row_energy_le_pow_of_sum_le {n : ℕ} (c : Fin n → ℝ) (C : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hC : ∑ i, c i ≤ C) :
    (∏ i, c i) ≤ (C / (n : ℝ)) ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    simp
  · have hgm : (∏ i : Fin n, c i) ≤ ((∑ i : Fin n, c i) / (n : ℝ)) ^ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (prod_le_pow_sum_div_card Finset.univ c (fun i _ => hc i))
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : (∑ i : Fin n, c i) / (n : ℝ) ≤ C / (n : ℝ) :=
      div_le_div_of_nonneg_right hC (le_of_lt hnpos)
    have hleft : 0 ≤ (∑ i : Fin n, c i) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun i _ => hc i)) (le_of_lt hnpos)
    exact hgm.trans (pow_le_pow_left₀ hleft hdiv n)

end

end GoldbachATG

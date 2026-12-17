/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 支撑权改变时的秩阈值平移（AtgShift 数学内容的独立重证）

来源：goldbach-proofs discussion #11360 附 gist 里的 `AtgShift.lean`
（研究台已验收，纯 Mathlib、标准三公理）。独立重写，数学内容一致。

设 V ⊆ (Fin n → ℝ) 为子模，B 为一个坐标集（支撑筛选）。对权向量 q，定义
`h q v = ∑_{j ∈ B, v_j ≠ 0} q_j`（只在 v 的非零坐标上累计权），
`R q t = finrank (span {v : V | h q v ≤ t})`（阈值 t 以下的秩）。
结论：把权从 p 改到 q，秩阈值只需增加 `∑_{j∈B} |p_j − q_j|` 就能覆盖：
`R p t ≤ R q (t + ∑|p−q|)`。

ATG 意义：这是「支撑权扰动的 Lipschitz 控制」——把支撑上的权由 p 换成 q 时，
可达秩的阈值按权的 ℓ¹ 偏差平移。它是 RobustCutRank / KernelBound 一类
误差预算引理的抽象骨架，只依赖有限维线性代数。
-/
import Mathlib

namespace GoldbachATG

/-! ## 支撑权扰动的秩阈值平移 -/

/-- 支撑权扰动下的秩阈值平移。
    记号：`h q v = ∑ j ∈ B.filter (v.val j ≠ 0), q j`；
    `R q t = finrank ℝ (span {v : V | h q v ≤ t})`。
    在 `p, q` 非负的条件下，`R p t ≤ R q (t + ∑ j ∈ B, |p j − q j|)`。 -/
theorem supportWeight_rank_threshold_shift
    (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)) :
    let h := fun (q : Fin n → ℝ) (v : V) =>
      ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun (q : Fin n → ℝ) (t : ℝ) =>
      Module.finrank ℝ (Submodule.span ℝ {v : V | h q v ≤ t})
    ∀ p q : Fin n → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
    ∀ t : ℝ, R p t ≤ R q (t + (∑ j ∈ B, |p j - q j|)) := by
  classical
  intro h R p q hp hq t
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  intro v hv
  change h p v ≤ t at hv
  change h q v ≤ t + (∑ j ∈ B, |p j - q j|)
  let S := B.filter (fun j => v.val j ≠ 0)
  calc
    h q v ≤ ∑ j ∈ S, (p j + |p j - q j|) := by
      apply Finset.sum_le_sum
      intro j _
      linarith [neg_le_abs (p j - q j)]
    _ = h p v + ∑ j ∈ S, |p j - q j| := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hv (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ B) (fun j _ _ => abs_nonneg _))

end GoldbachATG

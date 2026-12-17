/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 外积张成空间的行列归属（AtgSlice 数学内容的独立重证）

来源：goldbach-proofs discussion #11360 附 gist 里的 `AtgSlice.lean`
（研究台已验收，纯 Mathlib、标准三公理）。这里按本仓库命名与文档规范独立重写，
数学内容一致，不引入任何外部依赖。

设 U ⊆ (Fin m → ℝ)、V ⊆ (Fin n → ℝ) 为子模，W = span {u ⊗ v} 是所有
形如 `w(p) = u(p.1) · v(p.2)` 的外积张成的子空间（视为 `Fin m × Fin n → ℝ`）。
结论：任意 `w ∈ W` 的每一行属于 V、每一列属于 U。

这是 ATG「外积张成 → 逐行/逐列支撑」的基础引理：把全局秩一张量扩张的成员条件
降解到每一行、每一列落在给定子空间，无需任何算术假设。
-/
import Mathlib

namespace GoldbachATG

/-! ## 外积张成空间的行列归属 -/

/-- 外积张成空间的行列归属：若 `w` 属于
    `span {fun p => u p.1 * v p.2 | u ∈ U, v ∈ V}`，
    则对每个 `i`，行函数 `j ↦ w (i,j)` 属于 V；
    对每个 `j`，列函数 `i ↦ w (i,j)` 属于 U。 -/
theorem outerTensorSpan_rows_mem_cols
    (m n : ℕ) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ)) :
    let W := Submodule.span ℝ
      {w : Fin m × Fin n → ℝ | ∃ u ∈ U, ∃ v ∈ V, w = fun p => u p.1 * v p.2}
    ∀ w ∈ W, (∀ i, (fun j => w (i, j)) ∈ V) ∧ (∀ j, (fun i => w (i, j)) ∈ U) := by
  classical
  intro W w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      refine ⟨fun i => V.smul_mem (u i) hv, fun j => ?_⟩
      rw [show (fun i => u i * v j) = v j • u from by
        funext i
        exact mul_comm _ _]
      exact U.smul_mem (v j) hu
  | zero =>
      exact ⟨fun _ => V.zero_mem, fun _ => U.zero_mem⟩
  | add x y _ _ hx hy =>
      exact ⟨fun i => V.add_mem (hx.1 i) (hy.1 i), fun j => U.add_mem (hx.2 j) (hy.2 j)⟩
  | smul c x _ hx =>
      exact ⟨fun i => V.smul_mem c (hx.1 i), fun j => U.smul_mem c (hx.2 j)⟩

end GoldbachATG

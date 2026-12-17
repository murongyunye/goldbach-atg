/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.ForwardReduction
import GoldbachATG.Weight

/-!
# GoldbachATG.WeightedBridge

把外部圆法结果与 ATG 展平秩桥接起来的接口模块。

调研（见 `docs/BRIDGE-PREREQUISITES-ANALYSIS.md`）定位到：
`ForwardInput.bridge` 的唯一缺口是「外部解析输入 ⇒ 秩 ≥ 1」。goldbach.tech 研究台
已核验的 `L-goldbach-effective-arc-endpoint-bridge` 给出「主弧 `c·n` 下界 +
次弧 `−(c/2)·n` 下界 ⇒ 加权对数卷积 `goldbachLogCorr n > 0`」；而本仓库已有
`goldbachLogCorr_pos_iff_goldbachCount_pos`（`Weight.lean`）与
`goldbachCount_pos_iff_rank_pos`（`ForwardReduction.lean`）。

本模块把这两环接起来，给出：

* `rank_pos_of_logCorr_pos`：加权对数卷积正性 ⇒ 展平秩 > 0（非循环桥）；
* `logCorrForwardInput`：以 `0 < goldbachLogCorr n` 为 `input` 的 `ForwardInput` 实例；
* `ArcDecomposition` / `rank_pos_eventually_of_arc_bounds`：把圆法主弧/次弧下界
  压缩成充分大偶数上的秩正性——缺口精确落在「次弧节省」这一解析命题上。

本模块不证明强哥德巴赫猜想：主弧下界与次弧节省是外部解析输入（`ArcDecomposition` 由外部提供）。
全部定理零 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Matrix

/-! ## 1. 加权对数卷积正性 ⇒ 展平秩正性（非循环桥） -/

/-- 加权对数卷积正性直接给出 `IsGoldbachSum`。 -/
theorem isGoldbachSum_of_logCorr_pos (n : ℕ) (h : 0 < goldbachLogCorr n) : IsGoldbachSum n :=
  (goldbachLogCorr_pos_iff n).mp h

/-- **非循环桥**：外部可证的加权对数卷积正性 ⇒ `flattenInt n` 的 ℚ 化秩 > 0。 -/
theorem rank_pos_of_logCorr_pos (n : ℕ) (h : 0 < goldbachLogCorr n) :
    0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  exact (goldbachCount_pos_iff_rank_pos n).mp
    ((goldbachLogCorr_pos_iff_goldbachCount_pos n).mp h)

/-- 以加权对数卷积正性为输入的 `ForwardInput` 实例。此 `input` 不含 `flattenInt`
    与 `goldbachCount`，可由圆法（主弧/次弧估计）独立建立。 -/
noncomputable def logCorrForwardInput (n : ℕ) (h : 0 < goldbachLogCorr n) : ForwardInput n where
  input := 0 < goldbachLogCorr n
  hinput := h
  bridge := fun hc =>
    (goldbachCount_pos_iff_rank_pos n).mp
      ((goldbachLogCorr_pos_iff_goldbachCount_pos n).mp hc)

/-- `logCorrForwardInput` 的输出与直接桥一致。 -/
theorem logCorrForwardInput_rank_pos (n : ℕ) (h : 0 < goldbachLogCorr n) :
    0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) :=
  (logCorrForwardInput n h).bridge h

/-! ## 2. 圆法分解接口与弧界压缩 -/

/-- 一个偶数 `n` 的圆法分解数据：把加权对数卷积写成主弧项与次弧项之和。
    该结构由外部圆法工作提供（本模块不构造）。 -/
structure ArcDecomposition (n : ℕ) where
  major : ℝ
  minor : ℝ
  decomp : goldbachLogCorr n = major + minor

/-- 主弧/次弧下界 ⇒ 充分大偶数的展平秩 > 0。这里的两个下界是外部解析输入：
    主弧 `c·n` 下界在 goldbach.tech 已核验（`L-goldbach-arc-major-floor`），
    次弧 `−(c/2)·n` 下界即其仍开放的 `L-goldbach-arc-minor-saving`（取 ε = c/2）。 -/
theorem rank_pos_eventually_of_arc_bounds
    (D : ∀ n : ℕ, ArcDecomposition n)
    {c : ℝ} (hc : 0 < c)
    (hmajor : ∀ n : ℕ, 4 ≤ n → Even n → c * (n : ℝ) ≤ (D n).major)
    (hminor : ∀ n : ℕ, 4 ≤ n → Even n → -(c / 2) * (n : ℝ) ≤ (D n).minor) :
    ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  intro n hn4 hne
  apply rank_pos_of_logCorr_pos n
  rw [(D n).decomp]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm := hmajor n hn4 hne
  have hm' := hminor n hn4 hne
  nlinarith

/-- 对固定偶数 `n`，由该 `n` 的弧界直接构造 `ForwardInput`。 -/
noncomputable def arcForwardInput (n : ℕ) (_hn4 : 4 ≤ n) (_hne : Even n)
    (d : ArcDecomposition n) {c : ℝ} (hc : 0 < c)
    (hmajor : c * (n : ℝ) ≤ d.major)
    (hminor : -(c / 2) * (n : ℝ) ≤ d.minor) : ForwardInput n := by
  have hpos : 0 < goldbachLogCorr n := by
    rw [d.decomp]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  exact logCorrForwardInput n hpos

end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# GRH + Hypothesis S 条件桥（Li–Liu 路线 × ATG 秩接口）

诚实定位：本模块**不**证明 GRH、Hypothesis S 或强哥德巴赫猜想。
它把调研（`docs/BRIDGE-PREREQUISITES-ANALYSIS.md`）定位到的唯一被 Lean 核对过的
bridge 路线——Jiamin Li + Jianya Liu《A conditional proof of the Goldbach conjecture》
(Hexagon 2612.01076v1) 的「GRH + Hypothesis S ⇒ 加权 HL 渐近 ⇒ 正密度下界」——
写成**显式假设接口**，再与本仓库的 ATG 秩语言拼接。

一手来源（外部，本模块不 import 其 Lean 库）：
* Li–Liu 论文：https://hexagonmath.org/2612.01076
* Zhou 的条件 Lean 库：https://github.com/subfish-zhou/conditional-goldbach-lean (c55db645)
* Shoal 项目现状：https://shoal.club/shoal/goldbach-spectral-bridge
  （GRH + S ⇒ Goldbach 已形式化并 Comparator 核对；S 开放，R 已反证）

## 本地贡献（ATG 侧）

外部解析假设只负责给出 `densityHyp δ`（全称密度下界）；本仓库把这条下界翻译成
展平矩阵的秩下界并闭合到 Goldbach：

    GRH + S --(外部 Li–Liu)--> ∃ δ>0, densityHyp δ
            --(ATG)--> 0 < rank(ℚ化 flattenInt n) --(rank_flattenInt_eq)--> IsGoldbachSum n

其中第二步是 `ForwardReduction.lean` 的 `goldbachCount_pos_iff_rank_pos`，
第三步是 `rank_flattenInt_eq`。此外还给出与 ATG 刚性的拼接：
密度下界 + 粒度吸附/模同余刚性 ⇒ 格点部分秩下界（`gridRank_ge_of_analytic_*`）。

## 非循环性

`bridge` 字段的类型要求外部输入推出**全称** `densityHyp δ`，因此无法用单点计数
或结论本身退化实例化（与 `ForwardInput` 的注释一致：若把结论塞进 `spectral` 字段则
接口退化为重述，实例化必须来自外部解析库）。GRH 单独只给例外集上界
`E(X) ≪ X^(1/2+ε)`，不足以实例化本接口——见调研文档 §3。
-/
import GoldbachATG.Conditional
import GoldbachATG.ForwardReduction
import Mathlib.Tactic

namespace GoldbachATG

/-! ## 1. 外部解析输入接口 -/

/-- **外部解析输入包**：`GRH` 与 `spectral` 是不提及 `flattenInt` / `goldbachCount`
的解析命题（由外部库实例化：`spectral` 取 Li–Liu 的 Hypothesis S，或取零对关联
假设 PC），`bridge` 是外部已证主定理的结论形态——两者共同推出某个正常数 δ 的
全称密度下界。

本结构只是接口：`GRH`、`spectral` 的具体解析内容留待外部库提供，本模块不定义、
不证明它们，也不使用 `axiom`。 -/
structure AnalyticDensityInput : Type where
  GRH : Prop
  spectral : Prop
  bridge : GRH → spectral → {δ : ℝ // 0 < δ ∧ densityHyp δ}

/-- Li–Liu 的 Hypothesis S 路线：接口别名，强调 `spectral` 的语义。 -/
abbrev LiLiuInput := AnalyticDensityInput

/-- 零对关联（PC）路线：在 GRH 下 PC ⇔ 加权 HL 渐近（Li–Liu 论文），
因此同样可以实例化本接口。 -/
abbrev PairCorrelationInput := AnalyticDensityInput

/-- 从外部解析输入取出密度假设（含正常数见证）。 -/
theorem densityHyp_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) : ∃ δ : ℝ, 0 < δ ∧ densityHyp δ := by
  let hd := h.bridge hGRH hs
  exact ⟨hd.1, hd.2.1, hd.2.2⟩

/-! ## 2. 条件主定理 -/

/-- **条件强哥德巴赫**：外部 GRH + 谱假设 ⇒ `StrongGoldbach`。
数论重量全部由外部 `bridge` 承担；本地只拼接 `Conditional.lean` 的
`strongGoldbach_of_density`。 -/
theorem strongGoldbach_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) : StrongGoldbach := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact strongGoldbach_of_density hδpos hδ

/-- 逐点条件形式：外部输入 + `4 ≤ n` ⇒ `IsGoldbachSum n`。 -/
theorem isGoldbachSum_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) {n : ℕ} (h4 : 4 ≤ n) : IsGoldbachSum n := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact goldbach_of_density hδpos hδ h4

/-- 逐点计数正性：外部输入 + `4 ≤ n` ⇒ `0 < goldbachCount n`。 -/
theorem goldbachCount_pos_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) {n : ℕ} (h4 : 4 ≤ n) : 0 < goldbachCount n := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  have h1n : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) h4
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h4)
  have hlogpos : (0 : ℝ) < Real.log n :=
    Real.log_pos (Nat.cast_lt.mpr h1n)
  have hdivpos : (0 : ℝ) < δ * n / (Real.log n) ^ 2 :=
    div_pos (mul_pos hδpos hnpos) (pow_pos hlogpos 2)
  exact Nat.cast_pos.mp (lt_of_lt_of_le hdivpos (hδ n h4))

/-- **接入前向归约**：外部 GRH + S 实例化 `ForwardInput n`（`n ≥ 4`）。
这是本模块的核心接口定理：把外部解析输入直接装进 `ForwardReduction.lean`
的桥结构，使「外部输入 ⇒ 计数正 ⇒ 秩正」整条链可被检查。 -/
noncomputable def forwardInput_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n) : ForwardInput n := by
  let hd := h.bridge hGRH hs
  refine ⟨densityHyp hd.1 ∧ 0 < hd.1, ⟨hd.2.2, hd.2.1⟩, ?_⟩
  rintro ⟨hδ', hδpos'⟩
  have hcnt : 0 < goldbachCount n := by
    have h1n : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) h4
    have hnpos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h4)
    have hlogpos : (0 : ℝ) < Real.log n :=
      Real.log_pos (Nat.cast_lt.mpr h1n)
    have hdivpos : (0 : ℝ) < hd.1 * n / (Real.log n) ^ 2 :=
      div_pos (mul_pos hδpos' hnpos) (pow_pos hlogpos 2)
    exact Nat.cast_pos.mp (lt_of_lt_of_le hdivpos (hδ' n h4))
  exact (goldbachCount_pos_iff_rank_pos n).mp hcnt

/-! ## 3. 与 ATG 刚性的拼接（条件格点秩下界） -/

/-- **贴近侧**：外部 GRH + S 给出正常数 δ 与格点部分秩下界
`δ·n/(log n)² ≤ R`。拼接 `R_ge_of_density_of_close`；ATG 贡献是
「近似落在贴近相图区域即可」，不要求近似本身是展平。 -/
theorem gridRank_ge_of_analytic_close (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n)
    {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact ⟨δ, hδpos, R_ge_of_density_of_close n hδ h4 hq L Zi Ki hA hclose hrank⟩

/-- **同余侧**：外部 GRH + S + 模 `2^q` 同余给出同一格点秩下界。
同余刚性不需要贴近性假设，覆盖更大的相图区域。 -/
theorem gridRank_ge_of_analytic_modCongr (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n)
    {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact ⟨δ, hδpos, R_ge_of_density_of_modCongr n hδ h4 hq L Zi Ki hA hcong hrank⟩

end GoldbachATG

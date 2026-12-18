/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# GRH + Hypothesis S 条件桥（Li–Liu 路线 × ATG 秩接口）

本模块只把外部假设提供的偶数密度下界翻译成逐点表示和 ATG 秩下界。
GRH、谱假设以及从二者到密度下界的推导都没有在这里证明。
-/
import GoldbachATG.Conditional
import GoldbachATG.ForwardReduction
import Mathlib.Tactic

namespace GoldbachATG

/-! ## 1. 外部解析输入接口 -/

/-- 桥接字段需由调用方提供；两个命题的名称不约束其内容。 -/
structure AnalyticDensityInput : Type where
  GRH : Prop
  spectral : Prop
  bridge : GRH → spectral → {δ : ℝ // 0 < δ ∧ densityHyp δ}

/-- Li–Liu 的 Hypothesis S 路线：接口别名，强调 `spectral` 的语义。 -/
abbrev LiLiuInput := AnalyticDensityInput

/-- 零对关联路线的接口别名。 -/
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

/-- 逐点条件形式：外部输入 + `4 ≤ n` + `Even n` ⇒ `IsGoldbachSum n`。 -/
theorem isGoldbachSum_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) {n : ℕ} (h4 : 4 ≤ n) (he : Even n) : IsGoldbachSum n := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact goldbach_of_density hδpos hδ h4 he

/-- 逐点计数正性：外部输入 + `4 ≤ n` + `Even n` ⇒ `0 < goldbachCount n`。 -/
theorem goldbachCount_pos_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) {n : ℕ} (h4 : 4 ≤ n) (he : Even n) : 0 < goldbachCount n := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  have h1n : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) h4
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h4)
  have hlogpos : (0 : ℝ) < Real.log n :=
    Real.log_pos (Nat.cast_lt.mpr h1n)
  have hdivpos : (0 : ℝ) < δ * n / (Real.log n) ^ 2 :=
    div_pos (mul_pos hδpos hnpos) (pow_pos hlogpos 2)
  exact Nat.cast_pos.mp (lt_of_lt_of_le hdivpos (hδ n h4 he))

/-- **接入前向归约**：外部 GRH + S 实例化 `ForwardInput n`（偶数 `n ≥ 4`）。
这是本模块的核心接口定理：把外部解析输入直接装进 `ForwardReduction.lean`
的桥结构，使「外部输入 ⇒ 计数正 ⇒ 秩正」整条链可被检查。 -/
noncomputable def forwardInput_of_analytic (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n) (he : Even n) : ForwardInput n := by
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
    exact Nat.cast_pos.mp (lt_of_lt_of_le hdivpos (hδ' n h4 he))
  exact (goldbachCount_pos_iff_rank_pos n).mp hcnt

/-! ## 3. 与 ATG 刚性的拼接（条件格点秩下界） -/

/-- **贴近侧**：外部 GRH + S 给出正常数 δ 与格点部分秩下界
`δ·n/(log n)² ≤ R`。拼接 `R_ge_of_density_of_close`；ATG 贡献是
「近似落在贴近相图区域即可」，不要求近似本身是展平。 -/
theorem gridRank_ge_of_analytic_close (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n) (he : Even n)
    {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) := by
  obtain ⟨δ, hδpos, hδ⟩ := h.bridge hGRH hs
  exact ⟨δ, hδpos, R_ge_of_density_of_close n hδ h4 he hq L Zi Ki hA hclose hrank⟩

/-- **同余侧**：外部 GRH + S + 模 `2^q` 同余给出同一格点秩下界。
同余刚性不需要贴近性假设，覆盖更大的相图区域。 -/
theorem gridRank_ge_of_analytic_modCongr (h : AnalyticDensityInput)
    (hGRH : h.GRH) (hs : h.spectral) (n : ℕ) (h4 : 4 ≤ n) (he : Even n)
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
  exact ⟨δ, hδpos, R_ge_of_density_of_modCongr n hδ h4 he hq L Zi Ki hA hcong hrank⟩

end GoldbachATG

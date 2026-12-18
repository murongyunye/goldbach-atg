/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# AsymptoticAnalyticBridge — 渐近解析输入到 ATG 条件链的拼接内核

全称下界和渐近下界都只量化偶数。有限验证与输入的常数和阈值绑定。

本模块补上这个缺口：
* `AnalyticEventuallyInput`：bridge 只要求渐近下界 `densityHypEventually δ` 的输入包；
* `EventuallyFiniteVerifier`：阈值以下 `[4, N₀)` 的有限验证器；
* `analyticInput_of_eventually`：渐近输入 + 有限验证 ⇒ 全称版 `AnalyticDensityInput`，
  于是 `GRHPlusSBridge` 的全部条件主定理（强哥德巴赫、前向归约、格点秩下界）自动可用；
* 渐近版条件主定理与 `ForwardInput` 实例化。

诚实定位：本模块不证明 GRH、Hypothesis S 或任何数论下界；它只把外部输入的负担
从「全称」降到「渐近 + 有限验证」，并拼回 ATG 链。全部声明零 `sorry`、公理仅
`[propext, Classical.choice, Quot.sound]`。
-/
import GoldbachATG.GRHPlusSBridge
import GoldbachATG.DensityBoundary

namespace GoldbachATG

open scoped BigOperators

/-! ## 1. 渐近解析输入接口 -/

/-- 显式给出阈值，避免从存在证明中非计算地选取验证区间。 -/
structure AnalyticEventuallyInput : Type where
  GRH : Prop
  spectral : Prop
  cutoff : ℕ
  bridge : GRH → spectral → {δ : ℝ // 0 < δ ∧ ∀ n : ℕ, max cutoff 4 ≤ n → Even n →
    δ * n / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)}

/-- Li–Liu Hypothesis S 路线的渐近接口别名。 -/
abbrev LiLiuEventuallyInput := AnalyticEventuallyInput

/-- 零对关联（PC）路线的渐近接口别名。 -/
abbrev PairCorrelationEventuallyInput := AnalyticEventuallyInput

/-- 仅需验证当前输入实际返回的 δ，以及 cutoff 以前的偶数。 -/
def EventuallyFiniteVerifier (h : AnalyticEventuallyInput) : Prop :=
  ∀ (g : h.GRH) (s : h.spectral) (n : ℕ), 4 ≤ n → Even n → n < h.cutoff →
    (h.bridge g s).1 * n / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)

/-! ## 2. 渐近输入 ⇒ 全称输入（拼接内核） -/

/-- **拼接内核**：渐近解析输入 + 有限验证 ⇒ 全称版 `AnalyticDensityInput`。
于是 `GRHPlusSBridge` 的全部条件主定理自动可用。 -/
noncomputable def analyticInput_of_eventually (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) : AnalyticDensityInput where
  GRH := h.GRH
  spectral := h.spectral
  bridge := by
    intro hGRH hs
    let hd := h.bridge hGRH hs
    exact ⟨hd.1, hd.2.1,
      densityHyp_iff_eventually_and_finite.mpr ⟨h.cutoff, hd.2.2, fin hGRH hs⟩⟩

/-- 从渐近外部输入取出 δ 与渐近下界。 -/
theorem densityHypEventually_of_analytic (h : AnalyticEventuallyInput)
    (hGRH : h.GRH) (hs : h.spectral) :
    ∃ δ : ℝ, 0 < δ ∧ densityHypEventually δ := by
  let hd := h.bridge hGRH hs
  exact ⟨hd.1, hd.2.1, ⟨h.cutoff, hd.2.2⟩⟩

/-! ## 3. 渐近版条件主定理（接回 GRHPlusSBridge 全套） -/

/-- 渐近外部输入 + 有限验证 ⇒ `StrongGoldbach`。 -/
theorem strongGoldbach_of_analyticEventually (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral) : StrongGoldbach :=
  strongGoldbach_of_analytic (analyticInput_of_eventually h fin) hGRH hs

/-- 逐点条件形式。 -/
theorem isGoldbachSum_of_analyticEventually (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral)
    {n : ℕ} (h4 : 4 ≤ n) (he : Even n) : IsGoldbachSum n :=
  isGoldbachSum_of_analytic (analyticInput_of_eventually h fin) hGRH hs h4 he

/-- 逐点计数正性。 -/
theorem goldbachCount_pos_of_analyticEventually (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral)
    {n : ℕ} (h4 : 4 ≤ n) (he : Even n) : 0 < goldbachCount n :=
  goldbachCount_pos_of_analytic (analyticInput_of_eventually h fin) hGRH hs h4 he

/-- 接入前向归约：渐近外部输入 + 有限验证实例化 `ForwardInput n`。 -/
noncomputable def forwardInput_of_analyticEventually (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral)
    (n : ℕ) (h4 : 4 ≤ n) (he : Even n) : ForwardInput n :=
  forwardInput_of_analytic (analyticInput_of_eventually h fin) hGRH hs n h4 he

/-! ## 4. 与 ATG 刚性的拼接（渐近版格点秩下界） -/

/-- 贴近侧渐近版格点秩下界。 -/
theorem gridRank_ge_of_analyticEventually_close (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral)
    (n : ℕ) (h4 : 4 ≤ n) (he : Even n) {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) :=
  gridRank_ge_of_analytic_close (analyticInput_of_eventually h fin) hGRH hs n h4 he hq
    L Zi Ki hA hclose hrank

/-- 同余侧渐近版格点秩下界。 -/
theorem gridRank_ge_of_analyticEventually_modCongr (h : AnalyticEventuallyInput)
    (fin : EventuallyFiniteVerifier h) (hGRH : h.GRH) (hs : h.spectral)
    (n : ℕ) (h4 : 4 ≤ n) (he : Even n) {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) :=
  gridRank_ge_of_analytic_modCongr (analyticInput_of_eventually h fin) hGRH hs n h4 he hq
    L Zi Ki hA hcong hrank

end GoldbachATG

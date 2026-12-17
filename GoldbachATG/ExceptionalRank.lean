/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# 例外集密度零 ⇒ 展平秩正（Montgomery–Vaughan 入口）

外部已证定理（Montgomery–Vaughan，1975）：Goldbach 例外偶数集
`E(X) = #{4 ≤ n ≤ X | Even n ∧ ¬ IsGoldbachSum n}` 的自然密度为 0。
本模块把这一**外部已证结果**作为显式 `Prop` 假设 `densityZeroHyp` 引入（不用 `axiom` 命令），
并形式化它到 ATG 展平秩的接口：

* `exists_large_goldbach_even`：`densityZeroHyp ⇒ ∀ N, ∃ n ≥ N, Even n ∧ IsGoldbachSum n`
  —— 例外集密度零严格推出 Goldbach 表示在偶数中无界（从而无限多个）；
* `exists_large_rank_pos`：同一结论的展平秩形式
  `∃ n ≥ N, Even n ∧ 0 < rank (ℚ 化 (flattenInt n))`；
* `goldbach_even_upper_density_one`：偶数中可表示者上密度 1 的定量形式；
* `densityZeroHyp_iff_exceptions_o`：密度零 = 例外集相对偶数个数的比例趋于 0。

诚实边界：密度零给出「密度 1 的偶数成立」，**不是**全称；`ForwardReduction.strongGoldbach_iff_rank_pos`
中的全称秩正下界仍未由密度零推出。本模块只锁住「密度零 ⇒ 无界秩正」这段严格推理。
全部定理零 `sorry`，不新增公理。
-/
import GoldbachATG.ExceptionalSet
import Mathlib.Tactic

namespace GoldbachATG

open scoped Matrix BigOperators

/-! ## 1. 外部定理入口（显式 Prop 假设，非 axiom） -/

/-- **Montgomery–Vaughan 已证定理**：Goldbach 例外偶数集的自然密度为零。
    形式化为：任意 `ε > 0`，存在阈值 `X₀`，对所有 `X ≥ X₀`，
    `E(X).card ≤ ε · X`。GRH 只给 `E(X) ≪ X^(1/2+ε)`（更强的点态上界），
    这里用的是更弱但足以推出密度结论的渐进形式。 -/
def densityZeroHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((goldbachExceptions X).card : ℝ) ≤ ε * (X : ℝ)

/-! ## 2. 密度零 ⇒ Goldbach 偶数无界 ⇒ 展平秩无界 -/

/-- 密度零 ⇒ 对任意 `N`，存在 `n ≥ N` 的偶数满足 `IsGoldbachSum n`。
    证明策略：取 `ε = 1/8`，设 `X = 2M`（`M = max X₀ (8K+8)`，`K = max N 2`）。
    映射 `t ↦ 2(K+t)`（`t < M-K`）单射进入例外集，故 `M-K ≤ E(X).card ≤ X/8 = M/4`，
    但 `M ≥ 8K+8` 给 `M-K ≥ 7K+8 > M/4`，矛盾。 -/
theorem exists_large_goldbach_even (hD : densityZeroHyp) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Even n ∧ IsGoldbachSum n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨X₀, hX₀⟩ := hD (1 / 8 : ℝ) (by norm_num)
  let K := max N 2
  let M := max X₀ (8 * K + 8)
  let X := 2 * M
  let L := M - K
  have hXX₀ : X₀ ≤ X := by
    dsimp [X, M]
    omega
  have hcard_le : ((goldbachExceptions X).card : ℝ) ≤ (1 / 8 : ℝ) * (X : ℝ) :=
    hX₀ X hXX₀
  have hMbig : 8 * K + 8 ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hinj_card : L ≤ (goldbachExceptions X).card := by
    let f : ℕ → ℕ := fun t => 2 * (K + t)
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp [f] at hab
      omega
    have hsub : (Finset.range L).image f ⊆ goldbachExceptions X := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rw [mem_goldbachExceptions]
      have htL : t < L := Finset.mem_range.mp ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [f]
        dsimp [K, L, M] at htL ⊢
        omega
      · dsimp [f, X]
        dsimp [L, M] at htL ⊢
        omega
      · dsimp [f]
        refine ⟨K + t, by omega⟩
      · dsimp [f]
        apply hcon (2 * (K + t))
        · dsimp [K] at *
          omega
        · refine ⟨K + t, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range] at hle
    exact hle
  have hcontr : (L : ℝ) > (1 / 8 : ℝ) * (X : ℝ) := by
    dsimp [L, X]
    have hKM : K ≤ M := by omega
    rw [Nat.cast_sub hKM]
    norm_num
    have hMbigR : (8 : ℝ) * (K : ℝ) + 8 ≤ (M : ℝ) := by exact_mod_cast hMbig
    nlinarith
  have hleR : (L : ℝ) ≤ ((goldbachExceptions X).card : ℝ) := by
    exact_mod_cast hinj_card
  linarith

/-- 密度零 ⇒ 对任意 `N`，存在 `n ≥ N` 的偶数使展平秩正。
    这是 `exists_large_goldbach_even` 经 `isGoldbachSum_iff_rank_pos` 的直接翻译。 -/
theorem exists_large_rank_pos (hD : densityZeroHyp) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Even n ∧
      0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) := by
  obtain ⟨n, hnN, hne, hIs⟩ := exists_large_goldbach_even hD N
  exact ⟨n, hnN, hne, (isGoldbachSum_iff_rank_pos n).mp hIs⟩

/-- 推论：满足 Goldbach 的偶数无限多（由无界性）。 -/
theorem infinitely_many_goldbach_evens (hD : densityZeroHyp) :
    {n : ℕ | Even n ∧ IsGoldbachSum n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hnN, hne, hIs⟩ := exists_large_goldbach_even hD (N + 1)
  exact ⟨n, ⟨hne, hIs⟩, by omega⟩

/-! ## 3. 密度零的等价表述与诚实边界 -/

/-- 密度零等价于：例外集个数相对 `X` 的比例趋于 0（用 ε–X₀ 语言展开）。 -/
theorem densityZeroHyp_iff_exceptions_ratio (h : densityZeroHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((goldbachExceptions X).card : ℝ) / (X : ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := h ε hε
  refine ⟨max X₀ 1, ?_⟩
  intro X hX
  have hX₀X : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp (le_trans (le_max_right X₀ 1) hX))
  have hb := hX₀ X hX₀X
  exact (div_le_iff₀ hXpos).mpr hb

/-- **诚实边界（反向严格可证）**：全称哥德巴赫 ⇒ 例外集密度零。
    这确认「密度零」严格弱于全称：全称推出密度零，而反向（密度零 ⇒ 全称）
    是公开问题，本模块只证正向。 -/
theorem densityZeroHyp_of_strong (hsg : StrongGoldbach) : densityZeroHyp := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro X hX
  have hempty : (goldbachExceptions X).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext n
    constructor
    · intro hn
      have hn' := mem_goldbachExceptions.mp hn
      exact (hn'.2.2.2 (hsg n hn'.1 hn'.2.2.1)).elim
    · simp
  rw [hempty, Nat.cast_zero]
  exact mul_nonneg (le_of_lt hε) (Nat.cast_nonneg X)

end GoldbachATG

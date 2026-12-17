/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# Li–Liu Hypothesis S：解析算子范数条件 × ATG 密度桥

诚实边界：`hypothesisS ⇒ densityHyp` 的数论推导属于外部 Li–Liu 定理
（Jiamin Li + Jianya Liu, Hexagon 2612.01076v1, Theorem 6.1/6.2），
本模块承担该定理的解析假设形态与 ATG 秩接口之间的桥接形式化，
不替代外部加权 Hardy–Littlewood 渐近证明。

本地贡献分两层：
1. 把 `AnalyticDensityInput.spectral` 从占位命题改成可核对的解析命题：
   `liuEta` / `liuDelta` 给出 η_N、δ_N，`liuHypothesisS` 给出
   `‖T_N‖ ≤ δ_N / (2η_N(1−η_N))` 且 `η_N ≤ 1/4` 的充分大偶数条件；
2. 证明该条件自身的算术一致性：η_N > 0、1−η_N > 0、分母正、
   η_N ≤ 1/4 的等价交叉乘形式，以及范数上界化简为
   `S_N² / (2h_N²√(log³N)(1−η_N))`。

非循环性：`LiuSpectralData` 只含 `S`、`h`、`TNorm` 及其解析正性，
字段中不出现 `goldbachCount`、`densityHyp`、`flattenInt` 或 ATG 秩对象。
数论重量仍由 `bridge` 参数显式承担；本模块只固定实例化形状并接回主链。
-/
import GoldbachATG.GRHPlusSBridge
import Mathlib.Tactic

noncomputable section

namespace GoldbachATG

/-! ## 1. 解析数据结构与 Hypothesis S -/

/-- Li–Liu 解析输入：奇异级数主项 `S`、辅助尺度 `h` 和算子范数 `TNorm`。
字段只描述解析量及其正性/非负性，刻意不提及 Goldbach 计数、密度假设或展平矩阵。 -/
structure LiuSpectralData : Type where
  S : ℕ → ℝ
  h : ℕ → ℝ
  TNorm : ℕ → ℝ
  hSpos : ∀ N : ℕ, 4 ≤ N → 0 < S N
  hhpos : ∀ N : ℕ, 4 ≤ N → 0 < h N
  hTnonneg : ∀ N : ℕ, 4 ≤ N → 0 ≤ TNorm N

/-- `η_N = h(N)²(log N)³ / (N·S(N))`，按文档 §3 的解析尺度定义。 -/
def liuEta (d : LiuSpectralData) (N : ℕ) : ℝ :=
  d.h N ^ 2 * (Real.log (N : ℝ)) ^ 3 / ((N : ℝ) * d.S N)

/-- `δ_N = S(N)/N · (log N)^(3/2)`；用 `sqrt` 避开分数幂 rpow。 -/
def liuDelta (d : LiuSpectralData) (N : ℕ) : ℝ :=
  d.S N / (N : ℝ) * Real.sqrt ((Real.log (N : ℝ)) ^ 3)

/-- Hypothesis S 的算子范数形态：存在阈值，使每个足够大的偶数满足
`η_N ≤ 1/4` 与 `‖T_N‖ ≤ δ_N/(2η_N(1−η_N))`。 -/
def liuHypothesisS (d : LiuSpectralData) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    liuEta d N ≤ (1 / 4 : ℝ) ∧
      d.TNorm N ≤ liuDelta d N / (2 * liuEta d N * (1 - liuEta d N))

/-- 上述阈值形式与 `Filter.atTop` 的 eventually 形式等价。 -/
theorem liuHypothesisS_iff_eventually (d : LiuSpectralData) :
    liuHypothesisS d ↔
      ∀ᶠ N : ℕ in Filter.atTop,
        Even N →
          liuEta d N ≤ (1 / 4 : ℝ) ∧
            d.TNorm N ≤ liuDelta d N / (2 * liuEta d N * (1 - liuEta d N)) := by
  rw [liuHypothesisS, Filter.eventually_atTop]

/-! ## 2. 本地算术一致性引理 -/

/-- 对 `4 ≤ N`，`η_N` 严格为正：分子中 `h²` 与 `log³` 正，分母中 `N` 与 `S` 正。 -/
theorem liuEta_pos (d : LiuSpectralData) (N : ℕ) (h4 : 4 ≤ N) :
    0 < liuEta d N := by
  have h1n : 1 < N := lt_of_lt_of_le (by norm_num) h4
  have hnposNat : 0 < N := lt_trans (by norm_num) h1n
  have hnpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hnposNat
  have hlogpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (Nat.cast_lt.mpr h1n)
  have hh2pos : 0 < d.h N ^ 2 := pow_pos (d.hhpos N h4) 2
  have hlog3pos : 0 < (Real.log (N : ℝ)) ^ 3 := pow_pos hlogpos 3
  exact div_pos (mul_pos hh2pos hlog3pos) (mul_pos hnpos (d.hSpos N h4))

/-- `η ≤ 1/4` 时 `1−η` 严格为正。 -/
theorem liu_one_sub_eta_pos (η : ℝ) (hη : η ≤ 1 / 4) :
    0 < 1 - η := by
  linarith

/-- `η > 0` 且 `η ≤ 1/4` 时 Hypothesis S 的分母严格为正。 -/
theorem liu_denom_pos (η : ℝ) (hηpos : 0 < η) (hη : η ≤ 1 / 4) :
    0 < 2 * η * (1 - η) := by
  exact mul_pos (mul_pos (by norm_num) hηpos) (liu_one_sub_eta_pos η hη)

/-- `η_N ≤ 1/4` 的交叉乘形式；分母 `N·S(N)` 正，故可安全消去。 -/
theorem liu_eta_le_quarter_iff (d : LiuSpectralData) (N : ℕ) (h4 : 4 ≤ N) :
    liuEta d N ≤ (1 / 4 : ℝ) ↔
      4 * d.h N ^ 2 * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) * d.S N := by
  have h1n : 1 < N := lt_of_lt_of_le (by norm_num) h4
  have hnposNat : 0 < N := lt_trans (by norm_num) h1n
  have hnpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hnposNat
  have hdenpos : 0 < (N : ℝ) * d.S N := mul_pos hnpos (d.hSpos N h4)
  rw [liuEta]
  rw [div_le_iff₀ hdenpos]
  constructor <;> intro h <;> nlinarith

/-- Hypothesis S 的范数上界可化简为去掉 `η` 分母后的解析表达式：
`δ_N/(2η_N(1−η_N)) = S_N²/(2h_N²√(log³N)(1−η_N))`。
关键是 `log N > 0` 给出 `sqrt(log³N) > 0`，并用 `Real.sq_sqrt` 把
`(sqrt(log³N))²` 替换回 `log³N` 后做域化简。 -/
theorem liu_norm_bound_simplify (d : LiuSpectralData) (N : ℕ) (h4 : 4 ≤ N)
    (hη : liuEta d N ≤ (1 / 4 : ℝ)) :
    liuDelta d N / (2 * liuEta d N * (1 - liuEta d N)) =
      d.S N ^ 2 /
        (2 * d.h N ^ 2 * Real.sqrt ((Real.log (N : ℝ)) ^ 3) *
          (1 - liuEta d N)) := by
  have h1n : 1 < N := lt_of_lt_of_le (by norm_num) h4
  have hnposNat : 0 < N := lt_trans (by norm_num) h1n
  have hnpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hnposNat
  have hlogpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (Nat.cast_lt.mpr h1n)
  have hSpos : 0 < d.S N := d.hSpos N h4
  have hhpos : 0 < d.h N := d.hhpos N h4
  have hlog3nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 3 := le_of_lt (pow_pos hlogpos 3)
  have hrpos : 0 < Real.sqrt ((Real.log (N : ℝ)) ^ 3) :=
    Real.sqrt_pos.2 (pow_pos hlogpos 3)
  have hηpos : 0 < liuEta d N := liuEta_pos d N h4
  have honepos : 0 < 1 - liuEta d N := liu_one_sub_eta_pos (liuEta d N) hη
  have hηne : liuEta d N ≠ 0 := hηpos.ne'
  have honene : 1 - liuEta d N ≠ 0 := honepos.ne'
  have hsq : (Real.sqrt ((Real.log (N : ℝ)) ^ 3)) ^ 2 =
      (Real.log (N : ℝ)) ^ 3 := Real.sq_sqrt hlog3nonneg
  have hηne' :
      d.h N ^ 2 * (Real.sqrt ((Real.log (N : ℝ)) ^ 3)) ^ 2 /
          ((N : ℝ) * d.S N) ≠ 0 := by
    simpa [hsq, liuEta] using hηne
  have honene' :
      1 - d.h N ^ 2 * (Real.sqrt ((Real.log (N : ℝ)) ^ 3)) ^ 2 /
          ((N : ℝ) * d.S N) ≠ 0 := by
    simpa [hsq, liuEta] using honene
  simp only [liuDelta, liuEta]
  rw [← hsq]
  field_simp [hnpos.ne', hSpos.ne', hhpos.ne', hrpos.ne', hηne', honene']
  simp

/-! ## 3. 接回 ATG 主链 -/

/-- 用 Li–Liu 算子范数条件实例化 `AnalyticDensityInput`。
`bridge` 是外部 Li–Liu 定理的显式参数，本模块不代替其数论证明。 -/
def liuInput (GRHcond : Prop) (d : LiuSpectralData)
    (bridge : GRHcond → liuHypothesisS d →
      {δ : ℝ // 0 < δ ∧ densityHyp δ}) : AnalyticDensityInput :=
  ⟨GRHcond, liuHypothesisS d, bridge⟩

/-- Li–Liu 路线接回主链的条件强哥德巴赫结论：
GRH 条件 + Hypothesis S + 外部桥 ⇒ `StrongGoldbach`。 -/
theorem strongGoldbach_of_liu (GRHcond : Prop) (d : LiuSpectralData)
    (bridge : GRHcond → liuHypothesisS d →
      {δ : ℝ // 0 < δ ∧ densityHyp δ})
    (hGRH : GRHcond) (hs : liuHypothesisS d) : StrongGoldbach :=
  strongGoldbach_of_analytic (liuInput GRHcond d bridge) hGRH hs

end GoldbachATG

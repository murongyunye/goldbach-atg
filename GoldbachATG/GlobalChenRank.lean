/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# GlobalChenRank.lean —— 全局 1+2 拼接与 1+a 谱系接入 ATG 展平秩

本模块回应两点外部进展，并把它们**以显式 Prop 假设**接进 ATG 展平秩世界（不新增公理）：

1. **全局 1+2（涵盖所有偶数，无「充分大」阈值）**：Li–Shen / Our Proof 以
   Dirichlet–GRH（Alpöge–Claude 的 Lean 证明，标准三公理）把解析阈值压到
   `log N ≤ 4600`，再与 Oliveira e Silva–Herzog–Pardi 的二元 Goldbach 机器验证
   `N ≤ 4·10¹⁸` 衔接，得到 `∀ N ≥ 4`，`N = p + m`，`m` 为素数或两个不同素数之积。
   本模块把它记作 `GlobalChenTheorem`，并形式化其**拼接内核**：
   「解析阈值 `N₀` 之上 + 有限区间 `4 ≤ n < N₀` 的机器验证」⇒ 全称命题。
   同一模板 `strongGoldbach_of_eventual_and_finite` 也适用于 Helfgott–Platt
   的弱哥德巴赫证明模式。

2. **1+a 谱系（1+2 / 1+1.9 / 1+1.894 / 1+1.75）**：Ruiyi Zhang 的 1+1.75
   （`r ≤ q^{3/4}`，13 个带符号行估计 + switched upper bound，margin > 2.28·10⁻⁴）
   把第二项收窄为「小因子 `r` 的半素数 `r·q`」。统一写为
   `IsOnePlusAlphaSum k d n`：`n = p + r·q`，`r^k ≤ q^d`，对应 `a = (k+d)/k`：
     - 1+2      ↔ (k,d) = (1,1)
     - 1+1.9    ↔ (k,d) = (10,9)
     - 1+1.75   ↔ (k,d) = (4,3)
     - 1+1.894  ↔ (k,d) = (500,447)

**核心结论（缺口不随 a 收窄而消失）**：
`onePlusAlpha_witness_branch` 精确给出每个 1+a witness 的二择一——
`r = 1` 直接是 Goldbach witness；`r` 素数则 `r·q` 非素数（半素分支）。
于是 `onePlusAlpha_gap_exact`（对任意 k,d，含 1+1.75）说明：
只要目标偶数没有 Goldbach 表示，Chen 展平秩仍正而 Goldbach 展平秩为零。
大小约束 `r^k ≤ q^d` 在秩层面完全不出现——`a → 1` 不缩小秩盲缺口，
1+1 必须单独要求某个 witness 的 `r = 1`。

本文件不含 `sorry`，不新增公理，外部结果一律作显式 Prop 假设。
-/
import GoldbachATG.ChenP2Rank
import GoldbachATG.ForwardReduction

namespace GoldbachATG

open scoped BigOperators Matrix

/-! ## 1. 全局 1+2 接口与拼接内核 -/

/-- 全局陈氏 1+2：每个 `n ≥ 4` 的偶数是素数 +（素数或两素数之积）。
    外部已证结果（Li–Shen / Our Proof，Dirichlet–GRH + 4·10¹⁸ 验证），
    这里作显式 Prop 假设，不新增公理。无阈值，强于 `ChenTheorem`。 -/
def GlobalChenTheorem : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsChenSum n

/-- 拼接内核：解析阈值 `N₀` 之上成立 + 有限区间 `4 ≤ n < N₀` 的机器验证
    ⇒ 对所有 `n ≥ 4` 成立。这是全局 1+2 与弱哥德巴赫共用的「充分大 + 有限验证」
    逻辑模板；纯一阶推理，不依赖具体界。 -/
theorem global_of_eventual_and_finite {P : ℕ → Prop} (N₀ : ℕ)
    (hlarge : ∀ n, N₀ ≤ n → P n)
    (hsmall : ∀ n, 4 ≤ n → n < N₀ → P n) :
    ∀ n, 4 ≤ n → P n := by
  intro n hn4
  by_cases h : N₀ ≤ n
  · exact hlarge n h
  · exact hsmall n hn4 (Nat.lt_of_not_ge h)

/-- 全局 1+2 的拼接：陈氏充分大界 + 有限区间逐项验证 ⇒ `GlobalChenTheorem`。 -/
theorem globalChen_of_eventual_and_finite (N₀ : ℕ)
    (hlarge : ∀ n, N₀ ≤ n → Even n → IsChenSum n)
    (hsmall : ∀ n, 4 ≤ n → n < N₀ → Even n → IsChenSum n) :
    GlobalChenTheorem :=
  global_of_eventual_and_finite (P := fun n => Even n → IsChenSum n) N₀ hlarge hsmall

/-- 由带阈值的 `ChenTheorem` 加有限验证得全局版。 -/
theorem globalChen_of_chen (h : ChenTheorem)
    (hsmall : ∀ n, 4 ≤ n → n < Classical.choose h → Even n → IsChenSum n) :
    GlobalChenTheorem :=
  globalChen_of_eventual_and_finite (Classical.choose h) (Classical.choose_spec h) hsmall

/-- 全局版蕴含原（充分大）版：取阈值 4。 -/
theorem chen_of_globalChen (h : GlobalChenTheorem) : ChenTheorem :=
  ⟨4, by intro n hn he; exact h n hn he⟩

/-- 同样的拼接模板给出强哥德巴赫的「解析尾 + 有限验证」形式。 -/
theorem strongGoldbach_of_eventual_and_finite (N₀ : ℕ)
    (hlarge : ∀ n, N₀ ≤ n → Even n → IsGoldbachSum n)
    (hsmall : ∀ n, 4 ≤ n → n < N₀ → Even n → IsGoldbachSum n) :
    StrongGoldbach :=
  global_of_eventual_and_finite (P := fun n => Even n → IsGoldbachSum n) N₀ hlarge hsmall

/-- 全局 1+2 输入下的 Chen 展平秩下界：对**每个**偶数 `n ≥ 4` 秩 ≥ 1，无阈值。 -/
theorem rank_chenFlatten_pos_of_globalChen (h : GlobalChenTheorem) :
    ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) := by
  intro n hn4 he
  exact rank_chenFlatten_pos_of_isChenSum (h n hn4 he)

/-- 全局 1+2 下，若某偶数无 Goldbach 表示，则 Chen 秩正而 Goldbach 秩零
    （把缺口定理提升到逐点全称语境）。 -/
theorem globalChen_gap_at (h : GlobalChenTheorem) {n : ℕ} (hn4 : 4 ≤ n) (he : Even n)
    (hnot : ¬ IsGoldbachSum n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) ∧
    Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) = 0 :=
  chen_rank_gap_exact (h n hn4 he) hnot

/-! ## 2. 1+a 谱系统一接口 -/

/-- 1+a 型表示：`n = p + r·q`，`p`、`q` 素数，`r = 1` 或素数，且 `r^k ≤ q^d`。
    参数 `k d` 编码 `a = (k+d)/k`；大小约束用整数幂表述，避开实数幂。 -/
def IsOnePlusAlphaSum (k d n : ℕ) : Prop :=
  ∃ p r q : ℕ, Nat.Prime p ∧ (r = 1 ∨ Nat.Prime r) ∧ Nat.Prime q ∧
    n = p + r * q ∧ r ^ k ≤ q ^ d

/-- 1+a 全称命题（外部结果接口，作显式 Prop 假设，不新增公理）。 -/
def OnePlusAlpha (k d : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsOnePlusAlphaSum k d n

/-- 任一 1+a 表示都是 Chen 1+2 表示：第二项 `r·q` 是素数（`r=1`）或两素数之积。 -/
theorem isChenSum_of_isOnePlusAlpha {k d n : ℕ} (h : IsOnePlusAlphaSum k d n) :
    IsChenSum n := by
  rcases h with ⟨p, r, q, hp, hr, hq, hn, _hbound⟩
  rcases hr with rfl | hrp
  · exact ⟨p, q, hp, Or.inl hq, by simpa using hn.symm⟩
  · exact ⟨p, r * q, hp, Or.inr ⟨r, q, hrp, hq, rfl⟩, hn.symm⟩

/-- 任一 1+a witness 给出 Chen 展平秩 ≥ 1。 -/
theorem rank_chenFlatten_pos_of_isOnePlusAlpha {k d n : ℕ} (h : IsOnePlusAlphaSum k d n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) :=
  rank_chenFlatten_pos_of_isChenSum (isChenSum_of_isOnePlusAlpha h)

/-- 1+a 全称输入 ⇒ 全局 Chen 展平秩下界。 -/
theorem rank_chenFlatten_pos_of_onePlusAlpha {k d} (h : OnePlusAlpha k d) :
    ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) := by
  intro n hn4 he
  exact rank_chenFlatten_pos_of_isOnePlusAlpha (h n hn4 he)

/-- 1+a 全称输入蕴含全局 1+2。 -/
theorem globalChen_of_onePlusAlpha {k d} (h : OnePlusAlpha k d) : GlobalChenTheorem := by
  intro n hn4 he
  exact isChenSum_of_isOnePlusAlpha (h n hn4 he)

/-! ## 3. 缺口精确定位：大小约束不缩小秩盲区 -/

/-- 每个 1+a witness 的二择一：`r = 1` 直接是 Goldbach witness；
    `r` 素数 ⇒ `r·q` 非素数。大小约束 `r^k ≤ q^d` 与此二择一无关。 -/
theorem onePlusAlpha_witness_branch {_k _d n p r q : ℕ}
    (hp : Nat.Prime p) (hr : r = 1 ∨ Nat.Prime r) (hq : Nat.Prime q)
    (hn : n = p + r * q) :
    (r = 1 ∧ IsGoldbachSum n) ∨ (Nat.Prime r ∧ ¬ Nat.Prime (r * q)) := by
  rcases hr with rfl | hrp
  · left
    constructor
    · rfl
    · exact ⟨p, q, hp, hq, by simpa using hn.symm⟩
  · right
    exact ⟨hrp, semiprime_not_prime hrp hq⟩

/-- 缺口定理对**任意** `(k,d)` 成立（含 1+1.75 的 (4,3)）：
    无 Goldbach 表示时 Chen 秩正、Goldbach 秩零。大小约束不出现在结论中。 -/
theorem onePlusAlpha_gap_exact {k d n : ℕ} (h : IsOnePlusAlphaSum k d n)
    (hnot : ¬ IsGoldbachSum n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) ∧
    Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) = 0 :=
  chen_rank_gap_exact (isChenSum_of_isOnePlusAlpha h) hnot

/-- 半素分支落在 Chen 展平却不落在 Goldbach 展平的列级见证。 -/
theorem onePlusAlpha_semiprime_column_zero {_k _d n p r q : ℕ}
    (hp : Nat.Prime p) (hrp : Nat.Prime r) (hq : Nat.Prime q)
    (hn : n = p + r * q) :
    flattenInt n ⟨p, by omega⟩ ⟨r * q, by omega⟩ = 0 :=
  semiprime_column_zero_in_flatten n p r q hp hrp hq hn.symm

/-! ## 4. 谱系特化（1+2 / 1+1.9 / 1+1.75 / 1+1.894） -/

/-- 1+2：`r ≤ q`，即 `(k,d) = (1,1)`。 -/
abbrev IsOnePlusTwoSum (n : ℕ) : Prop := IsOnePlusAlphaSum 1 1 n

/-- 1+1.9：`r¹⁰ ≤ q⁹`，即 `(k,d) = (10,9)`。 -/
abbrev IsOnePlusOnePointNineSum (n : ℕ) : Prop := IsOnePlusAlphaSum 10 9 n

/-- 1+1.75：`r⁴ ≤ q³`（等价 `r ≤ q^{3/4}`），即 `(k,d) = (4,3)`。 -/
abbrev IsOnePlusOnePoint75Sum (n : ℕ) : Prop := IsOnePlusAlphaSum 4 3 n

/-- 1+1.894：`r⁵⁰⁰ ≤ q⁴⁴⁷`，即 `(k,d) = (500,447)`。 -/
abbrev IsOnePlusOnePoint894Sum (n : ℕ) : Prop := IsOnePlusAlphaSum 500 447 n

/-- 1+1.75 展开为 Chen 表示。 -/
theorem isChenSum_of_isOnePlusOnePoint75 {n : ℕ} (h : IsOnePlusOnePoint75Sum n) :
    IsChenSum n := isChenSum_of_isOnePlusAlpha h

/-- 1+1.75 下缺口依旧：无 Goldbach 表示时 Chen 秩正而 Goldbach 秩零。 -/
theorem onePlusOnePoint75_gap_exact {n : ℕ} (h : IsOnePlusOnePoint75Sum n)
    (hnot : ¬ IsGoldbachSum n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) ∧
    Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) = 0 :=
  onePlusAlpha_gap_exact h hnot

end GoldbachATG

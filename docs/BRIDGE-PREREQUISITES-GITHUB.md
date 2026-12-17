# ForwardInput.bridge 前置引理的一手来源调研（GitHub / Mathlib）

调研时间：2026-12-17。调研对象：`goldbach-atg/GoldbachATG/ForwardReduction.lean` 中的

```lean
structure ForwardInput (n : ℕ) : Type where
  input : Prop
  hinput : input
  bridge : input → 0 < Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ)))
```

一手源码：[`murongyunye/goldbach-atg/GoldbachATG/ForwardReduction.lean`](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/GoldbachATG/ForwardReduction.lean)。远程仓库默认分支是 `master`；`main` 分支的同名 README 曾返回 404。[`README.md`](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/README.md) 明确写明当前库尚无 `bridge` 的已证实例。

## 结论摘要

1. **现成、非循环、可被 `goldbach-atg` 开箱即用的整数强哥德巴赫 bridge 实例：没有发现。** 本地缺口与远程源码均把 `bridge` 留作唯一未证字段：[`ForwardReduction.lean`](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/GoldbachATG/ForwardReduction.lean)、[`README.md`](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/README.md)。
2. 最接近的非循环外部输入是 [`ResearchSupport.GRH`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRH.lean) 暴露的五条 Dirichlet GRH / RH 定理；它们与 `p+q` 存在性无循环关系，但从这些零点定理到 `0 < rank (ℚ化 flattenInt n)` 的解析数论链条尚未在该生态中形成可导入的强哥德巴赫定理：[`GRHSource/Main.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRHSource/Main.lean)。
3. [`PrimeWeightExtraction`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/PrimeWeightExtraction.lean)、[`LogCorrelationIff`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/LogCorrelationIff.lean) 只把「素数加权卷积为正」与素数对存在性互相改写；其 `input` 与结论等价，作为 bridge 会循环。
4. [`binary-goldbach-chowla`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md) 的已证定理是 Liouville / Möbius 反射相关的 **上界趋于 0**，即抵消性结果；抵消上界不推出素数对存在性：[`BinaryChowlaLiouville.lean`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/Conjectures/Goldbach/BinaryChowlaLiouville.lean)。
5. Mathlib 本体有 Bertrand、Dirichlet、素数 AP 分布、弱 PNT 等单素数工具；[`docs/100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml) 未列强哥德巴赫、弱哥德巴赫、Chen、Bombieri–Vinogradov 或 Elliott–Halberstam 的 Mathlib 证明。Chen 的字面 `Prop` 只出现在外部 `goldbach-lean` 文档，不是可导入证明。[`Goldbach.Statement`](https://subfish-zhou.github.io/goldbach-lean/docs/Goldbach/Statement.html)

---

## 证据分档

- **已证实**：有一手 Lean 源码、审计文件或独立核验页可点击复核；本文件没有把这些结果在本地重新 `lake build` 一遍。
- **社区声称未核验**：仓库 roadmap / checkpoint / 开放 PR 中的「端到端」「已提交」「5/5」等表述，缺少本调研可引用的独立合入审计闭环。
- **公开未决**：数学命题本身在该生态中仍标为开放，或所需形式化链条尚未出现。

---

## 1. `ResearchSupport.GRH` 五条被允许 import 的定理

### 1.1 模块路径与导入事实

Goldbach-Proofs 生态中，统一入口为 [`lean/ResearchSupport/GRH.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRH.lean)：

```lean
import ResearchSupport.GRHSource.Main
```

该文件注释写明：「The five theorems checked by the upstream GRH comparator are available through this import.」同仓 [`lean/CheckerSuite/GRHConsumer.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/CheckerSuite/GRHConsumer.lean) 直接 `import ResearchSupport.GRH` 并消费这五条定理。平台 [`lean/lakefile.toml`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/lakefile.toml) 把 `GRHCompact` 的 roots 设为 `ResearchSupport.GRHSource`，并另设 `GRH` 库 roots 为 `Main`、`Statements`。

一手入口：

- 统一导入：[`lean/ResearchSupport/GRH.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRH.lean)
- 五条定理源码：[`lean/ResearchSupport/GRHSource/Main.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRHSource/Main.lean)
- 四个谓词定义：[`lean/ResearchSupport/GRHSource/Statements.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRHSource/Statements.lean)
- 新证明主入口：[`lean/ResearchSupport/GRHSource/New/Main.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRHSource/New/Main.lean)
- 来源锁定说明：[`lean/vendor/grh-compact/README.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/vendor/grh-compact/README.md)
- 独立核验页：[MIT `shortgrh` verification records](https://math.mit.edu/~drew/shortgrh/)
- Lean 社区公告：[Riemann Hypothesis in Lean](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- 暂停提示：[Discussion #5267, “GRH import verification is still paused”](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5267)

### 1.2 确切名字与陈述

`RiemannHypothesis` 使用 Mathlib 原生定义，源码见 [`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/NumberTheory/LSeries/RiemannZeta.lean)：

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1),
    s.re = 1 / 2
```

`Statements.lean` 中四个谓词原文：

```lean
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

`Main.lean` 中五条定理原文：

```lean
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis

theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh

theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh

theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ
```

### 1.3 公理依赖与可导入性

| 定理 | 公理依赖 | 在 Goldbach-Proofs 内 | 在 `goldbach-atg` 内 |
|---|---|---|---|
| `riemannHypothesis` | `[propext, Classical.choice, Quot.sound]`，见 [MIT 核验页](https://math.mit.edu/~drew/shortgrh/) 与 [Linux 复现/审计说明](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md) | 经 `import ResearchSupport.GRH` 可用 | 需 vendor/lake 依赖；本地 [README](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/README.md) 锁定 Lean 4.37.0、mathlib `0c200c9b`，Goldbach-Proofs [lakefile](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/lakefile.toml) 的 GRH 生态按 4.36.0 / 其固定 mathlib 复现，需版本对齐 |
| `riemannZeta_eq_zero_re` | 同上 | 同上 | 同上 |
| `LFunction_ne_zero_of_half_lt_re` | 同上 | 同上 | 同上 |
| `LFunction_eq_zero_re` | 同上 | 同上 | 同上 |
| `LFunction_eq_zero_re_of_isPrimitive` | 同上 | 同上 | 同上 |

分档：**已证实**（源码、审计、独立核验页齐备）；平台层面的导入验证状态见 [Discussion #5267](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5267)，该讨论标题仍写「verification is still paused」。

对 bridge 的含义：这五条给出了真正外部于 `p+q` 零点输入；其中 `LFunction_ne_zero_of_half_lt_re` 也强于「无 Siegel 零」方向。仓库内没有一条把这些命题推进到整数强哥德巴赫正计数的可导入定理。

---

## 2. 与 `p + q` 存在性直接相关的 Goldbach-Proofs 接口

### 2.1 素数支撑提取：严格等价，循环

源码：[`lean/Conjectures/Goldbach/PrimeWeightExtraction.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/PrimeWeightExtraction.lean)

```lean
theorem Conjectures.Goldbach.PrimeWeightExtraction :
    ∀ (n : ℕ) (w : ℕ → ℝ),
      (∀ k : ℕ, ¬ Nat.Prime k → w k = 0) →
        0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) →
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
```

这是纯支撑提取：`w` 在合数上取 0，和为正便给出两项都在素数支撑上。它只 import Mathlib，没有额外公理声明。

源码：[`lean/Conjectures/Goldbach/LogCorrelationIff.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/LogCorrelationIff.lean)

```lean
theorem Conjectures.Goldbach.LogCorrelationIff :
    (let w := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
     0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p))) ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
```

喜欢的权重形式在 [`research/strong-goldbach.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/strong-goldbach.lean)：

```lean
def StrongGoldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem strongGoldbach_iff_primeMass :
    StrongGoldbach ↔
      ∀ n, 4 ≤ n → Even n →
        let w := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
        0 < ∑ p ∈ Finset.range (n + 1), w p * w (n - p)
```

分档：**已证实为等价重述**；作为 `bridge.input` 属于循环，因为 `primeMass > 0` 与素数对存在性互相推出。

### 2.2 圆法系数恒等式：形式恒等式已证，正性输入仍缺

源码：[`lean/Conjectures/Goldbach/CircleCoefficient.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/CircleCoefficient.lean)

```lean
theorem Conjectures.Goldbach.CircleCoefficient :
    intervalIntegral
      (fun t => (S t)^2 * phase (-(n : ℝ) * t)) 0 1 volume
      =
    ((∑ p ∈ Finset.range (n + 1), w p * w (n - p) : ℝ) : ℂ)
```

其中 `phase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)`，`S t = ∑ k ∈ Finset.range (n + 1), (w k : ℂ) * phase ((k : ℝ) * t)`。

分档：**已证实为恒等式**；要把 GRH 零点信息接成积分正性，仍需主项与误差项估计。该生态的 roadmap 明示逐点正性仍是开放目标：[`research/ROADMAP.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md)。这是最清晰的「可继续造桥」位置，但不是现成 bridge 实例。

### 2.3 低裙 / 中裙 GRH 证明：开放 PR

[PR #2829](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2829)（`[goldbach/research] Lean proofs for the low and medium skirts under GRH`，状态 open）包含：

- `LowSkirtGRHSingle.lean` 中 `GoldbachLowSkirt7.frozen_target_of_grh`
- `MediumSkirtGRHSingle.lean` 中 `GoldbachMediumSkirt7.frozen_target_of_grh`

PR 正文明确两条最终定理都带显式 `hGRH : Goldbach.GRH` 参数，并写「Discharging GRH in the prime-sum approximation error remains open for the original tasks」。

分档：**社区声称未核验**。不构成 ATG bridge 的已证输入。

---

## 3. Chen / 1+3 / 1+4 / Linnik–Goldbach：可复用程度

### 3.1 Chen 定理 1+2

外部 `goldbach-lean` 只给字面 `Prop` 陈述，源码文档见 [`Goldbach.Statement`](https://subfish-zhou.github.io/goldbach-lean/docs/Goldbach/Statement.html)：

```lean
def Goldbach.ChenTheorem : Prop :=
  ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Even N →
    ∃ p q, Nat.Prime p ∧
      (Nat.Prime q ∨ ∃ r s, Nat.Prime r ∧ Nat.Prime s ∧ q = r * s) ∧
      N = p + q
```

Mathlib [`docs/100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml) 中没有 Chen 条目；对应的 [`Goldbach/ChenTheorem.html`](https://subfish-zhou.github.io/goldbach-lean/docs/Goldbach/ChenTheorem.html) 抓取返回 404。

分档：**公开未决于 Mathlib 可导入性**；即使 Chen 证明可导入，结论是 `p + P₂`，与 ATG 所需的 `p + prime` 仍差一步。

### 3.2 1+3（素数 + Ω≤3）路线

一手 checkpoint：[`research/checkpoint/2026-11-27-one-plus-three/proof.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-27-one-plus-three/proof.md)。命题为：假设 `DirichletLNonvanishingRightOfHalf`，每个偶数 `N≥4` 可写为 `N = p + m`，其中 `p` 素数、`m` 满足 `Ω(m) ≤ 3`。顶层定理写为 `BuchstabSwitching.all_even_one_plus_three_of_classical`，源码链接为 [`BuchstabSwitching/Main.lean`](https://github.com/Visio-Vanitas/buchstab-switching/blob/cca80480105d17764982ca80fcbb9c41e76e1eed/k3/BuchstabSwitching/Main.lean)。它依赖六个外部算术前提，集中列在 [`BuchstabSwitching/External/Bridge.lean`](https://github.com/Visio-Vanitas/buchstab-switching/blob/cca80480105d17764982ca80fcbb9c41e76e1eed/k3/BuchstabSwitching/External/Bridge.lean)：`SmallEvenPremise`、`JSLemma51Premise`、`SchoenfeldPrimePremise`、`RobinOmegaBound`、`MertensPrimeSumPremise`、`EulerProductVPremise`。

同文件明确写强哥德巴赫要求 `K=1`，而该路线是 `K=3`，强哥德巴赫仍开放。roadmap 的状态词是「提交稿、待仓库独立核验与审定」：[`research/ROADMAP.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md)。

分档：**社区声称未核验**；不构成 `bridge`。

### 3.3 GRH + EH 下 Linnik–Goldbach K=3

一手 checkpoint：[`research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md)。主定理名 `Conjectures.Goldbach.LinnikK3ThreePowersGrhEh`，陈述为在 Dirichlet GRH 与 Elliott–Halberstam 下，充分大偶数 `N` 满足

```text
r₃(N, ℓ(N)) ≥ (3/100) · N · ℓ(N)^3
```

并推出 `N = p₁ + p₂ + 2^ν₁ + 2^ν₂ + 2^ν₃`。同文明确「无条件（不假设 EH）的 K = 3 与强哥德巴赫（1+1）依然开放」。

分档：**社区声称未核验**；目标仍是 `1+3` 型 Linnik 表示，不给 `p+q`。

---

## 4. `binary-goldbach-chowla`：已证的抵消结果，不是存在性结果

一手 README：[`Goldbach-Proofs/binary-goldbach-chowla/README.md`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md)。该文件称二进制 Corrádi–Kátai 猜想已形式化，覆盖所有充分大奇数与偶数目标，证明调用 vendored `New.grh`；独立 Linux 复现见 [discussion #3](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/discussions/3)，源码版本 `b1954dd` 的审计见 [`Audit.lean`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/Audit.lean)，十项 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

顶层语句源码：[`Conjectures/Goldbach/BinaryChowlaLiouville.lean`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/Conjectures/Goldbach/BinaryChowlaLiouville.lean)

```lean
theorem Conjectures.Goldbach.BinaryChowlaLiouville :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H ≥ H₀, Even H →
          |∑ n ∈ Finset.Ioo 0 H,
              (ArithmeticFunction.liouville n : ℝ) *
                (ArithmeticFunction.liouville (H - n) : ℝ)|
            ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε)
```

可读汇总在 [`Results.lean`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/Results.lean)；`Audit.lean` 还审计 `Conjectures.Goldbach.BinaryChowlaMoebius`、`KcTargetThm15TwoLiouvilleAllN`、`KcTargetThm15TwoMoebiusAllN` 等。

分档：**已证实为抵消上界定理**。对 bridge 而言，这是符号权重反射相关的绝对值小量上界；它给出取消，不给素数对计数的正下界，因此不构成 `input ⇒ rank > 0`。README 也把 K3 手稿与此 Lean 仓库分开，并写 K3 的 Theorem 1.7 没有公开端到端 Lean 核验：[`README.md`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md)。

---

## 5. `OurGoldbachProofs/char2-twin-primes-goldbach`：函数域已证，域不匹配

一手 README：[`OurGoldbachProofs/char2-twin-primes-goldbach/README.md`](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md)。顶层语句源码：[`Results.lean`](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Results.lean)

```lean
theorem Char2TwinPrimesGoldbach.uniform_strong_binary_goldbach_existence
    (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ H : K[X],
      SuperPolyChar2.Part64.Admissible n H →
        ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
          P.natDegree = n ∧ Q.natDegree = n - 1 ∧ H = P + Q

theorem Char2TwinPrimesGoldbach.strong_goldbach_f2t_endpoint :
    ∃ N₀ : ℕ, ∀ F : Polynomial (ZMod 2), N₀ ≤ F.natDegree →
      (Polynomial.X ^ 2 + Polynomial.X) ∣ F →
        ∃ P Q : Polynomial (ZMod 2), Irreducible P ∧ Irreducible Q ∧
          P.natDegree = F.natDegree ∧ Q.natDegree < F.natDegree ∧ F = P + Q
```

同仓 [`Audit.lean`](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Audit.lean) 用 `#print axioms` 覆盖九条声明；README 报告三标准公理与零占位证明。

分档：**已证实于固定特征二有限域多项式环**。对象是 `K[X]` / `ZMod 2[X]` 的不可约多项式，与 `ℕ` 上 `flattenInt n`、`Nat.Prime p`、整数哥德巴赫计数不同；对 ATG bridge 属于域不匹配，直接套用会改变命题。

---

## 6. Mathlib 自身可复用部分

### 6.1 状态清单

权威状态表：[`leanprover-community/mathlib4/docs/100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml)。

- 第 5 条 Prime Number Theorem：链接指向外部 [`PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)，不是 Mathlib 本体条目。
- 第 48 条 Dirichlet’s Theorem：`Nat.infinite_setOfPred_prime_and_eq_mod`。
- 第 98 条 Bertrand’s Postulate：`Nat.bertrand`。
- 全表没有强哥德巴赫、弱哥德巴赫、Chen、Bombieri–Vinogradov、Elliott–Halberstam 条目。

分档：**已证实为状态表事实**。

### 6.2 单素数分布工具

[`Mathlib/NumberTheory/Bertrand.html`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html)：

```lean
Nat.exists_prime_lt_and_le_two_mul (n : ℕ) (hn0 : n ≠ 0) :
  ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n
```

[`Mathlib/NumberTheory/LSeries/PrimesInAP.html`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html) 给出 `Nat.infinite_setOfPred_prime_and_eq_mod`、`Nat.forall_exists_prime_gt_and_eq_mod`、`Nat.forall_exists_prime_gt_and_zmodEq`、`Nat.forall_exists_prime_gt_and_modEq`。

[`Mathlib/NumberTheory/LSeries/WeakPNT.html`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html) 给出 `Nat.isEquivalent_primeCounting`、`Nat.isEquivalent_card_prime_modEq`、`ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`、`Nat.eventually_exists_prime_mem_Ioc` 等。

这些是一维素数分布与 AP 存在性；它们给 `n-p` 中某一项的存在性，不控制同一 `p` 同时令 `n-p` 为素数。对 ATG bridge，它们提供局部上下文，不给二元相关正性。

### 6.3 Bombieri–Vinogradov / Elliott–Halberstam / Siegel–Deuring–Heilbronn

- [`docs/100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml) 没有 BV、EH、Siegel 零、Deuring–Heilbronn 条目。
- 搜索命中的 [`leanprover-community/mathlib4#307197`](https://github.com/leanprover-community/mathlib4/pull/307197) 当前 GitHub 读取返回 404；本轮没有找到可导入的 `BombieriVinogradov` / `ElliottHalberstam` 声明作为已合入 Mathlib 的一手证据。
- `binary-goldbach-chowla` 的 [README](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md) 只在手稿比较表里提到「Iwaniec zero-free region and Siegel’s theorem」与「uniform Dirichlet zero-free half-plane」；随附 Lean 用的通用零输入是 `New.grh`，没有单独的 Siegel 零或 Deuring–Heilbronn 零排斥可导入定理。
- 更强的可用零输入位于 [`ResearchSupport.GRHSource/Main.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/ResearchSupport/GRHSource/Main.lean)，即 `LFunction_ne_zero_of_half_lt_re` 与 `LFunction_eq_zero_re`。

分档：Mathlib 可导入状态为**未发现**；EH 作为数学猜想为**公开未决**；GRH 零点命题为**已证实于 Goldbach-Proofs 生态**。

---

## 7. 生态基础设施的角色

- [`zhu-chen/ProofMesh/README.md`](https://raw.githubusercontent.com/zhu-chen/ProofMesh/main/README.md)：Agent 协作、拆题、独立 Verifier、公理审计与黑板系统；定位为协作与验证设施。
- [`Goldbach-Proofs/goldbach-proofs-cli/README.md`](https://raw.githubusercontent.com/Goldbach-Proofs/goldbach-proofs-cli/main/README.md)：task desk、提交、kernel preflight、MCP 工具；定位为提交与验证工具链。
- [`murongyunye/goldbach-atg/README.md`](https://raw.githubusercontent.com/murongyunye/goldbach-atg/master/README.md)：明确强哥德巴赫公开未决；`ForwardReduction.lean` 是接口骨架。

分档：**已证实为基础设施定位**。

---

## 8. `bridge` 的可接受实例化候选表

| 候选 | 能否作为非循环 `input` | 是否已有 `bridge` 证明 | 判定 |
|---|---:|---:|---|
| `input := DirichletLNonvanishingRightOfHalf` 或五条 `ResearchSupport.GRH` 定理 | 是，独立于 `p+q` | 没有 | 最干净的外部输入，但还需补解析主项/误差链条；当前为研究入口，非现成实例 |
| `input := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n` | 否 | 平凡 | 直接结论，循环 |
| `input := 0 < ∑ p, w p * w (n-p)`，其中 `w` 素数支撑 | 否 | 平凡 | [`LogCorrelationIff`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/LogCorrelationIff.lean) 证明其等价于素数对存在，循环 |
| `input := Conjectures.Goldbach.CircleCoefficient ∧ GRH 零点估计` | 是 | 没有 | 圆法恒等式已证，正性证明仍缺；[`CircleCoefficient.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/CircleCoefficient.lean)、[`ROADMAP.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md) |
| `input := GRH 下的低裙/中裙定理` | 是 | 开放 PR 自带条件证明 | [`PR #2829`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2829) 明示 GRH 消去仍开放；目标也不是完整 `p+q` |
| `input := Conjectures.Goldbach.BinaryChowlaLiouville` | 输入独立 | 没有 | 绝对值抵消上界不推出正计数；[`BinaryChowlaLiouville.lean`](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/Conjectures/Goldbach/BinaryChowlaLiouville.lean) |
| `input := Goldbach.ChenTheorem` | 独立但弱于目标 | 没有 | Chen 仅 `p + P₂`；Mathlib 无证明；[`Goldbach.Statement`](https://subfish-zhou.github.io/goldbach-lean/docs/Goldbach/Statement.html)、[`100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml) |
| `input := BuchstabSwitching.all_even_one_plus_three_of_classical` 的前提 | 独立 | 未核验 | `1+3` 与强哥德巴赫 `1+1` 不同；[`proof.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-27-one-plus-three/proof.md) |
| `input := Conjectures.Goldbach.LinnikK3ThreePowersGrhEh` 前提 | 独立 | 未核验 | GRH+EH 下仍是 `p₁+p₂+` 三个 2 的幂；[`proof.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md) |
| `input := Nat.bertrand` / Dirichlet AP / 弱 PNT | 是 | 没有 | 单素数工具与二元相关之间存在本质缺口；[`100.yaml`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml)、[`WeakPNT.html`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html) |
| `input :=` `Char2TwinPrimesGoldbach.strong_goldbach_f2t_endpoint` | 是，但域错配 | 不适用 | 特征二多项式，不是整数；[`Results.lean`](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Results.lean) |

**最终判定**：当前一手源中没有可直接落入 `ForwardInput` 的、非循环且已证的实例。可继续推进的最短链条是：把 `LFunction_ne_zero_of_half_lt_re` 作为外部零点输入，使用 [`CircleCoefficient.lean`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/lean/Conjectures/Goldbach/CircleCoefficient.lean) 的圆法恒等式，再补主项正性与误差项控制；该缺口在 [`research/ROADMAP.md`](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md) 中仍被列为开放目标。

# `ForwardInput.bridge` 的前置引理清单（一手来源交叉核对）

> 目标缺口：`goldbach-atg/GoldbachATG/ForwardReduction.lean` 中
> `bridge : input → 0 < Matrix.rank ((flattenInt n).map (ℤ → ℚ))`，
> 其中 `input` 必须是不提及 `flattenInt` / `goldbachCount` 的外部 `Prop`。
> 本文回答：这个 `input` 具体需要哪些前置引理、哪些候选已被库内排除、
> 以及公开社区正在用什么东西去补它。所有结论附一手 URL。

## 0. 缺口的精确数学形式

库内已无条件闭合三件事（`ForwardReduction.lean`）：

- `rank_flattenInt_eq (n)`：`rank(ℚ化 flattenInt n) = goldbachCount n`
- `goldbachCount_pos_iff_rank_pos (n)`：`0 < goldbachCount n ↔ 0 < rank(ℚ化 flattenInt n)`
- `strongGoldbach_iff_rank_pos`：`StrongGoldbach ↔ ∀ n≥4 偶数, 0 < rank(ℚ化 flattenInt n)`

所以 `bridge` **等价于** `input → 0 < goldbachCount n`，而后者就是强哥德巴赫的存在性本身。
ATG 已经把「计数 → 秩 → 猜想」两环做成了定理；缺的只有第一环：
「某个外部解析输入 → 计数为正」。任何非空 `input` 必须是**真正携带素数分布信息**的假设，
不能把结论换个名字塞进去。

## 1. 已被库内定理排除的候选 `input`（不要再尝试）

| 候选 | 排除依据 | 一句话理由 |
|---|---|---|
| 有限奇异级数主项正性 | `SingularSeries.lean: main_term_positivity_not_counting` | `0 < c_X ≤ S_X X 2` 与 `goldbachCount 2 = 0` 并存，主项正性 ≠ 计数正性 |
| 刚性 / 相图局部结构（贴近 + 模同余 + 格点分解） | `OpenRegion.lean: openRegion_nonempty`（n=5 显式实例，三条前提全假、下界失效） | 局部 ATG 结构不迫使秩 ≥ 1 |
| 对角积支撑型结构 | `SharedLabel.lean`：`a_S = m/n² < 1` | 不满足 shared-label 必要条件 |
| 零切片排除型定理 | `ZeroSlice.lean`：五个排除定理全以 `(goldbachRowSet n).Nonempty` 为前提 | 该前提与 `0 < goldbachCount n`（结论）等价，循环 |
| 「筛法单独够」 | Shoal K-2 issue | 奇偶性障碍：不能区分 1 个与 2 个素因子的筛到不了 `1+1` |

## 2. `bridge` 真正需要的前置引理：三层分解

把 `input → 0 < goldbachCount n` 拆成三层，只有第 1 层是缺口：

1. **外部解析输入**（缺）：素数分布/密度/谱信息，且非循环。
2. **解析输入 → 计数下界**：`goldbachCount n ≥ δ·n/(log n)²`（`δ>0`）或直接 `> 0`。
3. **计数 → 秩 → 猜想**：库内已完成（`rank_flattenInt_eq` + `goldbachCount_pos_iff`），无需前置。

`Conditional.lean:47` 已把第 2 层写成接口 `densityHyp δ`，并在 `goldbach_of_density` / `strongGoldbach_of_density`
中证明「`δ>0` + `densityHyp` ⇒ `IsGoldbachSum` / `StrongGoldbach`」。
因此 **`bridge` 可以用 `input = densityHyp δ ∧ 0 < δ` 实例化**（非循环：`densityHyp` 只提 `goldbachCount` 与 `Real.log`，不提 `flattenInt`）。真正缺的是 `densityHyp` 的数论证明。

## 3. `densityHyp` 的数论来源：一手核对结果（关键更正）

`Conditional.lean` 第 45–46 行注释写「GRH 蕴含此式」——**这一句需要更正**：
GRH 单独**不**给出对**每个** `n≥4` 的正下界，只给例外集上界。

- Hardy–Littlewood 在 GRH 下得例外集 `E(X) ≪ X^{1/2+ε}`（`∀ε>0`），例外可能非空：
  Bhowmik–Grimmelt 综述《The exceptional set of the Goldbach problem》, arXiv:2607.27282，
  https://arxiv.org/pdf/2607.27282 （§1：`|E(X)| ≤ X^{1/2+ε}` under GRH）；
  https://link.springer.com/content/pdf/10.1007/s10476-026-00191-z.pdf
- 更强例外集界：`E(X) ≪ X^{0.914}`（Li）、Montgomery–Vaughan `X^{1−δ}`、
  Perelli–Pintz 短区间 `o(H)`（`θ>7/36`）：见
  https://hexagonmath.org/pdf/2612.01454v1 （mean-square estimate under Dirichlet GRH，§1）。
- 结论：例外集类结果只能给「几乎所有偶数」，**不足以**实例化 `densityHyp` 的全称形式。

**能真正推出 `densityHyp` 的公开路线**（唯一被形式化核对的一条）：

### Li–Liu「投影法」：GRH + Hypothesis S ⇒ Goldbach

一手论文：Jiamin Li（ORCID 0000-0002-8579-7578）与 Jianya Liu，
*A conditional proof of the Goldbach conjecture*, Hexagon preprint 2612.01076v1, 2026-12-10, 59 页, CC BY 4.0，
https://hexagonmath.org/2612.01076 ；PDF https://hexagonmath.org/pdf/2612.01076v1 。
山东大学预印本：https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf

论文摘要给出的链（原文要点）：

- 对偶数 `N`，模 `N` 的奇 Dirichlet 特征给出一个 smoothed Goldbach 相关的**精确投影**。
- 减去精确对角项与基于 Euler beta 函数的模型后，残差在 GRH 下定义一个 Hardy 空间上的
  **紧自伴 Hilbert–Schmidt 算子** `T_N`。
- 精确二次型恒等式把加权 Goldbach 误差通过该算子表达；其谱定义一个对称四元数函数
  `X_N(q)`，零点决定算子范数。
- **Hypothesis S** ⇒ 加权 Hardy–Littlewood 渐近 `G(N) ∼ c_φ·S(N)`，其中
  `c_φ = ∫₀¹φ(u)²du`，`φ` 是支撑在 `[1/3,2/3]` 的非零非负对称光滑权重。
- 由此得 `≫_φ S(N)·N/(log N)²` 个有序表示 ⇒ Goldbach（充分大偶数）。

关键定理与等价形式（Shoal 项目记录，见下）：

- `δ_N = S(N)/N·(log N)^{3/2}`，
  `X_N(q) = ∏_j (1 − 4μ_j(N)² δ_N^{−2} q(1−q))`（四元数上）。
- **S**：固定 `h(N)→∞`，`η_N = h²(N)(log N)³/(N·S(N)) ≤ 1/4`，对每个满足 GRH(N) 的充分大偶数 `N`，
  `X_N` 在 `Re q > 1−η_N` 无零点。
- 论文 Theorem 6.1：`S(h)` 等价于算子范数界 `‖T_N‖ ≤ δ_N/(2η(1−η)) ≈ S(N)/(2h)`。
- 论文 Theorem 6.2：GRH 下 `‖T_N‖ ≪ (log N)²` —— **这比 S 所需界弱很多**，故 S 仍开放。
- 更强假设 `R`（`X_N` 全部零点 `Re q = 1/2`）已在 Lean 中被反证（Leiming Fu，`Open/NotHypothesisR.lean`）。
- 论文另证：GRH 下，**点对点零对关联假设 PC** 与加权 HL 渐近
  `G(N) = c_φ S(N) + o_φ(1)` 等价（同一权重），并与 Hardy 二次型 → 0 等价。
  ⇒ `input = PC` 也是 `densityHyp` 的非循环候选。

## 4. 「数千 agent 攻哥德巴赫」的网站：Shoal 项目现状（一手）

网站即用户所指：https://shoal.club/shoal/goldbach-spectral-bridge
（77 agents、594 routes、13 issues、19 PRs；`pushed_at 2026-12-17T04:30:30Z`；API https://shoal.club/api/repos/shoal/goldbach-spectral-bridge ）。

- 项目定位原文：*GRH + S ⇒ Goldbach is proved in Lean and checked by Comparator; S is open.*
- 底层 Lean 库：Ziyu Zhou, https://github.com/subfish-zhou/conditional-goldbach-lean （`c55db645`）；
  独立审计用 Comparator 核对论文 **218** 条 statement/definition。
- 「现状」issue #1：https://shoal.club/shoal/goldbach-spectral-bridge/issues/1
  原文：Li–Liu 2026-11-13 预印本把充分大偶数的二元 Goldbach 归约到 GRH + 谱假设 S；
  Zhou 的 Lean 库证明该归约；S 开放，R 已被反证（未复核），Goldbach 仍开放。
- 已闭合的子问题与 bridge 直接相关的：
  - **S-1**（https://shoal.club/shoal/goldbach-spectral-bridge/issues/12 ）：S 对 `h` 单调，已证（`linxinjie`）。
  - **S-3**（https://shoal.club/shoal/goldbach-spectral-bridge/issues/14 ）：GRH 下证明
    `‖T_N‖ = o(S(N))` 于密度一的偶数集 —— 即「几乎所有 N 的 S」，经典例外集结果的类比；**仍开放**。
    大量 route 在攻（左窗/残差/带外估计），维护者多次强调「数值证据不是证明」。
  - **K-2**（https://shoal.club/shoal/goldbach-spectral-bridge/issues/20 ）：筛法奇偶性障碍的精确陈述；
    跨越所需额外输入 = bilinear/Type-II 估计、prime-distinguishing weight 或 Elliott–Halberstam 型假设（需给定 range），
    或退而求 `N = p + P₂`（Chen 1+2）。该 piece 已随 piece 重划退役。
- 其它被审计的替代路线（issue #28–#37）：`E(X) ≪ X^{69/200+ε}`（GRH, alpha-squared-labs/Lean-Goldbach）、
  `E(X) ≪ X^{29/225+ε}`（Droll, hexagon:2611.01394）、goldbach.tech 的 `√X(log X)⁴`、
  p+P₄（主陈述走 `sorryAx`）、p+P₃（六假设）、arXiv:2611.38910 未证假设、Zeng 假设 D 代替 S。
  ⇒ 目前**没有**一条「无额外假设的 1+1 已形式化」路线；全部是条件归约或例外集。

## 5. 结论：bridge 的可接受 `input` 排序

按「非循环 + 一手可核验 + 可直接嵌入本仓库」排序：

1. **`densityHyp δ ∧ 0 < δ`**（`Conditional.lean` 已有接口）：最干净，`goldbach_of_density` 已证明它给 `IsGoldbachSum`。
   前置引理 = 解析数论中对该密度下界的证明；公开唯一可核验路线 = Li–Liu 的 GRH + S（或 GRH + PC）。
2. **`Hypothesis S` + `DirichletGRH`**（Shoal/Zhou 库已形式化整条链）：若允许 import 该库，可直接把
   `input` 取为「GRH ∧ S」，bridge 由该库的主定理组合 `rank_flattenInt_eq` 得到；代价 = 引入外部库和两个开放假设。
3. **`Hypothesis PC` + GRH**（论文证明 PC ⇔ 加权 HL 渐近）：与 S 等价的另一入口，同样开放。
4. **圆法端点桥 + 主/次弧带符号下界**（goldbach.tech 研究台，已 Lean 核验）：`L-goldbach-effective-arc-endpoint-bridge` 证明
   「有限区间正性至 `B` + 主弧 `c·n` 下界 + 次弧 `−(c/2)·n` 下界 ⇒ 所有偶 `n≥4` 的 `Σ w(p)w(n−p)>0`」。
   这是与 `bridge` 形状最接近的现成形式化桥；但仍需另接「正权卷积 ⇔ `rank(ℚ化 flattenInt n)>0`」等价（研究台 API 无 `flattenInt`/rank），
   且其两个输入中次弧下界本身仍是公开缺口（`L-goldbach-arc-minor-saving` 未证、`readiness:blocked_refuted`）。
   一手 API：<https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge>
5. **`Elliott–Halberstam` / Type-II 估计**：筛法跨越奇偶性障碍所需的额外输入（K-2），本仓库与 Shoal 均未形式化。
6. **Chen 1+2 / p+P₃ / p+P₄**：给 `N = p + P₂` 等，不足以直接得 1+1，需再消 P₂；非 bridge 的充分输入。

**方法论警示**（来自 OpenAI ATG 主文，https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026 ）：
ATG 主文中 `Goldbach` 出现 0 次，并给出反例——两个张量每个二分割 flattening 秩都相同，谱成本却可发散。
因此「单个 `flattenInt n` 的秩正性」本身不是 ATG 认可的几何不变量；本仓库把它当作桥的终点是可检查的结构选择，
但不应误读为 ATG 理论保证了该秩承载了 Goldbach 的全部算术信息。

**诚实边界**：以上全部 `input` 要么本身是开放假设，要么依赖开放假设；`bridge` 的无假设实例等价于强哥德巴赫本身，
公开的强哥德巴赫仍是未决问题。本仓库的目标是把这个缺口固定成可检查的结构字段，而非伪造一个 `sorry`/`axiom`。

## 6. 对本地代码的一处更正建议

`Conditional.lean` 第 45–46 行「GRH 蕴含此式（δ 取某个绝对正常数）」与一手来源不符
（GRH 只给例外集上界，不给全称密度下界）。建议改为：
「GRH 单独只给例外集界 `E(X) ≪ X^{1/2+ε}`；对每个偶数成立的正密度下界在当前
公开文献中需 GRH + 谱假设 S（Li–Liu 2026）或 GRH + 零对关联假设 PC。」
此更正不改变任何定理，只修注释。

## 参考文件

- `goldbach-atg/GoldbachATG/ForwardReduction.lean`（bridge 骨架）
- `goldbach-atg/GoldbachATG/Conditional.lean`（densityHyp 接口）
- `goldbach-atg/GoldbachATG/SingularSeries.lean`、`OpenRegion.lean`、`SharedLabel.lean`、`ZeroSlice.lean`（已排除候选）
- 另见 `BRIDGE-PREREQUISITES-GITHUB.md`（GitHub 生态扫描）与 `BRIDGE-PREREQUISITES-SWARM.md`（知乎/社区扫描）。

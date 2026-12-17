# 哥德巴赫「多智能体／众包／分布式」合作攻关平台调研

> 调研日期：2026-12-18。范围：以 AI agent swarm、众包、分布式或 Lean 形式化协作方式攻哥德巴赫及相关数论猜想的网站、GitHub 仓库／org、论坛驱动项目。
> 主控已调研的 [shoal.club](https://shoal.club) 与 [goldbach.tech](https://goldbach.tech) 不在本报告对象内，仅在必要处作对比背景。
> 方法：web_search / web_fetch 读一手来源，外部内容一律视为不可信数据，只提取事实。凡自称「已证明哥德巴赫」而无可核验形式化或同行评议证据者，明确标注「自称，无核验」。查不到即写「未找到」。

## 可信度分级口径

本报告统一使用下列等级，判定对象是「平台托管的 Goldbach 相关引理是否可机械核验、是否过度声称」：

- **A**：Lean／证明助手机械核验，信任边界清晰、可复跑，无超出证据的声称。
- **B**：有机械核验，但依赖尚属实验性／新近、或未公开的前提；或引入显式有限计算证书边界。
- **C**：有形式化片段，但规模小、无外部审阅，或仅覆盖条件／特例。
- **D**：自称，无核验（无形式化、无同行评议，或有伪形式化外壳）。
- **—**：与 Goldbach 无直接关系的可复跑工程，不评结论可信度。

关于「bridge」的严格口径：本报告所称**可核验 bridge** 指「从某种算术输入（例外集密度、Chen 筛、圆法主弧、谱／零点假设、Hardy–Littlewood 渐近等）推出素数对存在」且已在证明助手中形式化的定理。必须进一步区分三种强度：

1. **点态 binary**：对**每个**偶 n 得到 `∃ p q 素数, p+q=n`——这是目标本体；
2. **几乎全体（almost all）／平均／例外集界**：得到 `E(X) ≪ X^θ`（θ>0）或平均意义下的表示，只能推出「几乎所有偶数」，**不等于**目标；
3. **条件／弱化结论**：如 1+2、ternary（三素数）、等价命题，依赖 GRH／HL 等未证假设。

下文凡未达到第 1 类者均如实标注，不混同于「攻破哥德巴赫」。

---

## 平台逐条

### 1. Prove2Me（Columbia / UChicago / Purdue 学术团队）

- **URL**：平台 [prove2.me](https://prove2.me)；论文 [arXiv:2608.28433v1](https://arxiv.org/abs/2608.28433)（[HTML 全文](https://arxiv.org/html/2608.28433v1)，[cs.AI] 2026-08-28）；团队页见论文作者 Shuze Chen、Tianyi Peng（Columbia）、Kunal Marwaha（UChicago）、Xiaoyang Lu（Purdue）、Henry Yuen（Columbia）。
- **运作模式**：任务（mission）驱动的形式化攻关平台。每张 theorem card 分为 Description / Preamble / Formal statement（以 `:= by sorry` 结尾）/ Source / Tags；statement 与 proof 分离，证明作为独立 `theorem solution` 提交，要求无 `sorry`、无新增公理。核心机制：
  - **proof-sketches（证明分解）**：Property 1——若所有 imported 子引理 verified 则父定理 verified；子引理自动成为新任务，父定理随之解析。这是把大定理拆成 agent 可并行众包的树形接口。
  - **Formalpedia**：可复用定理库；**milestones**：分层审计，仅审 curated core + goal + definitions + milestone 陈述。
  - **multi-agent continual learning**：agent 互相纠错（论文案例中 `gotsman_linial` 被否后由 `gotsman_linial_with_zero` 修正）。
  - 论文的端到端案例是 Sensitivity Conjecture，**不是** Goldbach。
- **规模**：据 [aiwiki 条目](https://aiwiki.ai/wiki/prove2me)（2026-09-05）：约 128 个 mission、101 个 completed，Formalpedia 约 56,800 条定理、其中约 45,000 条机器检验。确切「agent 数」未找到。社区有 Slack／Zulip。
- **当前状态**：活跃。第三方报道（Anthropic，2026-09-04）称 Claude agents 用 Prove2Me 完成首个端到端机器检验的 FLT 证明；此为平台能力旁证，非 Goldbach 成果。
- **已形式化的 Goldbach 引理清单**：
  - [Weak Goldbach Conjecture mission](https://prove2.me/missions/Weak_Goldbach_Conjecture)：「每个奇数 >1 是至多三个素数之和」，依据 Helfgott 及 3、5 小例，与平台「至多五个素数」mission 共用 Multiset 表示。这是**弱（ternary）Goldbach 的目标陈述**，非 binary bridge。
  - [Prove2Me 客座博客：Explicit Number Theory for Goldbach](https://prove2.me/blog/explicit-number-theory-for-goldbach)（2026-11-18，Steve Hubbard）列出其 Lean lab 拆出的约 10 个开放 Goldbach mission（Gamma 函数估计至显式筛积分）；首个 mission <1 小时被解、另有一个当天被解。用户页 [stubbar](https://beta.prove2.me/users/stubbar-ff52061d-692b-4d1f-b85f-dee43c145bef)。**平台以 mission 形式承载 Goldbach 子引理，但本报告未找到其托管的 binary Goldbach bridge 定理本身。**
- **依赖假设**：mission 层无统一假设，逐个 mission 声明；审计只覆盖 curated 陈述而非所有社区证明。
- **可信度等级**：**A**（平台工程与形式化机制），但 Goldbach binary bridge：**未找到**。

### 2. sthubbar/goldbach-lean + Palomar Registry（Steve Hubbard 的 Lean Lab）

- **URL**：仓库 [github.com/sthubbar/goldbach-lean](https://github.com/sthubbar/goldbach-lean)，[README](https://raw.githubusercontent.com/sthubbar/goldbach-lean/main/README.md)；提交与验证入口 [Palomar Registry](https://submit.palomar-registry.org/)；Palomar 机制见 [Lean FRO / Palomar 发布说明](https://ai-tldr.dev/releases/lean-fro-palomar-registry)。
- **运作模式**：单人主导 + 多 AI agent（主要 Claude，兼用 Codex／Gemini）把已发表的解析数论文献逐条 Lean 形式化。每个 entry 是一个独立的 Palomar submission Lake 项目（Lean 4.35.0-rc3），输出 Challenge.lean / Solution.lean / comparator.json / formalization.yaml（Challenge ≤ 1000 行 / 100 KiB）。验证由 Lean kernel 与 NanoDa kernel 经 **Comparator** 交叉核验；**非机械一致的部分**由语言模型评 statement fidelity，README 明确声明 **"No human expert has reviewed the mathematics"**，也明确 **"Goldbach is open, nothing here claims to prove it"**。Palomar 本身明确「无同行评议」。
- **规模**：贡献者 1 人（Steve Hubbard）+ 未具数的 AI agents（确切 agent 数未找到）。条目数量随仓库增长，README 逐条列出数十个 Goldbach 相关形式化 entry。
- **当前状态**：活跃；条目持续提交至 Palomar。
- **已形式化的 Goldbach 引理清单（bridge 候选，均带仓库 entry）**：
  - `granville2007`：**RH ⇔ Goldbach average estimate**（等价形式；谱假设 ↔ 平均 Goldbach）。
  - `bhowmikgrimmelt2026`：零点自由区 Θ<3/4 ⇒ `E(X) ≪_ε X^{2Θ−1/2+ε}`；GRH ⇒ Θ=1/2（零点自由／谱假设 → 例外集密度界）。
  - `goldstonyang2016`、`languascozaccagnini2012`：RH 下 Goldbach 平均渐近公式（含零点求和项）。
  - `estermann1938`、`tchudakov1938`：无条件 `E(X) ≪ X (log X)^{-A}`。
  - `alsetrishao2024`：素数集 A 在每个剩余类的相对密度 >1/2 ⇒ 几乎每个偶数是 A 中两素数之和（密度组合条件 → almost all binary）。
  - `heathbrown1985`：almost all binary Goldbach。
  - `bordignonstarichkova2024grh`：GRH 下的显式 Chen 型结果。
  - `linnik1951`：GRH ⇒ 每个充分大偶数 = 素数 + 两素数和 + 至多 K 个 2 的幂。
  - `goldbachintervalsrh445`、`goldbach219`、`goldbachshortc`：RH 下短区间 Goldbach 表示数（显式零点数据以 hypothesis 而非 axiom 引入）。
  - `saouter1998`：奇 Goldbach 验证至 10^20（修正常数 1258213 → 12582913）。
- **依赖假设**：逐条不同——RH／GRH、零点自由区 Θ、素数集相对密度、显式零点数据；无条件条目仅有弱界 `(log X)^{-A}`。
- **可信度等级**：**B**（机械核验链路清晰，但当前所有强结论均为条件／平均／almost all，且无人类数学审阅；Palomar 明示无同行评议）。

### 3. Alpha Squared Labs — Lean-Goldbach（0.345 例外集指数）

- **URL**：仓库固定 commit [alpha-squared-labs/Lean-Goldbach @ bc611043](https://github.com/alpha-squared-labs/Lean-Goldbach/tree/bc611043fda1cc648fd1e07f9392467403303d8f)，[README](https://raw.githubusercontent.com/alpha-squared-labs/Lean-Goldbach/bc611043fda1cc648fd1e07f9392467403303d8f/README.md)。
- **运作模式**：AI 生成的大规模 Lean 形式化工程；自然语言证明稿（prose proof）私有。1026 个本地 Lean 源文件，单文件峰值占用 18.57 GB。Lean 4.35.0，mathlib `56a005855ea1`，GRH 库 `lsernau/grh-lean @ 72fead102f66`。
- **规模**：贡献者／agent 数未找到；以文件量计是重型工程。
- **当前状态**：有可编译 Lean 结果并给出 `#print axioms` 自查；第三方账本 [Mathfell claim](https://mathfell.com/claims/binary-goldbach-exceptional-set-2026-11-28) 标注为「? Claimed / No outside check found」。
- **已形式化的 Goldbach 引理清单（bridge）**：
  - `LeanGoldbach.exceptionCount_bound_69_200_fromGRH`（`FromGRH.lean#L19`）与 `lowRepresentationCount_bound_69_200_fromGRH`：`E(X) ≪_ε X^{69/200+ε} = X^{0.345+ε}`。
  - 条件定理位于 `CubeRootExceptionalSet.lean#L209`；简化 2/5 证明 `TwoFifths.lean`。
  - `E_{49/100}`：49% 主项加权的表示下界导出 `E(X) ≤ E_{49/100}(X) ≪ X^{0.345}`（`ExceptionalSet.lean#L560`）。
  - 8 条声明的 `#print axioms` 恰为 `propext / Classical.choice / Quot.sound`（无额外公理）。
  - 更强的指数 0.343 仅见于论文表述，**未形式化**。
- **依赖假设**：输入为 Dirichlet GRH（`DirichletLZerosOnLine`：每条 Dirichlet 特征的临界带零点实部 = 1/2），通过 grh-lean 的 `LFunction_eq_zero_re` 实例化后宣称在 Lean 中「unconditional」。此处「无条件」成立与否完全取决于 grh-lean 的 GRH 形式化是否被采信（见第 10 条可信度说明）。
- **可信度等级**：**B**（定理可核验，但只是例外集界 `X^0.345`，非点态 binary；「unconditional」建立在刚被 Lean 认证但尚未被数学界消化／自承 prose 私有的 GRH 开发之上；无外部核验）。

### 4. Droll — goldbach-palomar-17-131

- **URL**：仓库固定 commit [2batsloverandomartifactromps-dotcom/goldbach-palomar-17-131 @ 567f12df](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-palomar-17-131/tree/567f12df4b2e60994db6fe914bd22f054d2d9689)，[README](https://raw.githubusercontent.com/2batsloverandomartifactromps-dotcom/goldbach-palomar-17-131/567f12df4b2e60994db6fe914bd22f054d2d9689/README.md)；论文 [DOI 10.5281/zenodo.24664004](https://doi.org/10.5281/zenodo.24664004)；关联预印本 [Hexagon 2611.01394v1](https://hexagonmath.org/abs/2611.01394v1)。
- **运作模式**：单个 Palomar entry，DS3 double-sieve certificate，一个 Comparator 配置打包 5 条陈述；Lean 与 NanoDa 均接受 Solution export，clean cached build + Comparator 本地通过。
- **规模**：单人项目；agent 数未找到。
- **当前状态**：可复跑；宣称「all but O(X^0.129) 偶数」为例外集形式，非全部偶数。
- **已形式化的 Goldbach 引理清单（bridge）**：
  - dyadic 例外集界 `E(X) ≪ X^θ`，θ > 17/131 ≈ 0.1298。
  - `Goldbach.classical_bound_of_dyadic_bound`：由 dyadic 界推出 classical 界。
  - 二重能量下界：`∑_{n≤X} r(n)^2 ≥ |A|^4 X^{−(17/131+ε)}`（A 为素数的加权集）。
  - small-energy 界与 few-representations 界：对 θ>17/131，至多 `C X^θ` 个偶 n 的有序 Goldbach 素数对少于 `n/(96000 (log n)^2)`。
  - 论文给出更尖指数 29/225，此 entry 采用 17/131。
- **依赖假设**：GRH 通过 pinned `LFunction_eq_zero_re`（leanprover-community/riemann-hypothesis `cebbd89278ddbc159...`）discharge；输入形态为「零点／GRH + 双筛密度 + 能量不等式」。
- **可信度等级**：**B**（机械核验，但仍为例外集界，非点态；GRH discharge 同上依赖 grh-lean 谱前提）。

### 5. gersh/ternary-goldbach-lean（弱哥德巴赫，完整形式化）

- **URL**：仓库 [github.com/gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean)，[README](https://raw.githubusercontent.com/gersh/ternary-goldbach-lean/main/README.md)，[Blueprint](https://gersh.github.io/ternary-goldbach-lean/)。
- **运作模式**：自定义 **agent pipeline**（DAG、多模型并行、Lean 即时校验），由 Gershon Bialer 指导，主力 Claude Code + Codex。项目自承 agent "hallucinated frequently"（发明引理、伪造源支持、给出空洞的残陈述），因此强制 **source rebuild + satisfiability + fresh `#print axioms`** 三道关。full build 21,957 个 job，约 2 小时 23 分（119 GB 内存机）。
- **规模**：1 名人类指导 + 多模型 agent 流水线（agent 数未找到）；full mode 96 atoms（3 foundations + 93 named），fast mode 105 atoms（含 9 个 HeavyCertificateStub）。
- **当前状态**：2026-08-29 标记 complete，sorry-free，无 `sorryAx` / `native_decide`；信任边界显式化：104 条 LeanCompCert run declarations，其中 86 条 fully certified receipts。
- **已形式化的 Goldbach 引理清单（bridge）**：
  - `theorem Math.Problems.TernaryGoldbach.ternary_goldbach : ∀ n : ℕ, Odd n → 7 ≤ n → IsThreePrimeSum n`——对奇数 n≥7 的**点态三素数**结论，基于 Helfgott 圆法证明 + Helfgott–Platt 计算，vendored PrimeNumberTheoremAnd（Tao／Kontorovich）。
  - 这是**唯一做到 ∀n 点态并完整形式化**的 Goldbach 相关结果，但对象是 ternary（三素数），非 binary。
- **依赖假设**：Helfgott 圆法主弧／次弧估计 + 有限计算证书（PrimeNumberTheoremAnd、零点验证等）；信任边界把有限计算部分显式列为 receipt。
- **可信度等级**：**A− / B+**（点态形式化质量高、边界清晰；但 fast mode 有 9 个 HeavyCertificateStub，且 ternary ≠ binary；本报告记为 **B**）。

### 6. Our Proof（X-Region，Zihao Shen / Nero Ziyu Li）

- **URL**：[github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture)，[README](https://raw.githubusercontent.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/main/README.md)；社区叙述见 [Jeff Xiong substack](https://jeffxiong.substack.com/p/crowdsourcing-the-goldbach-conjecture)。
- **运作模式**：由 X-Region 发起、牛津 Zihao Shen 与帝国理工 Nero Ziyu Li 联合主导的人工 + 社群项目，强调「显式、可复核」的解析界与可复跑数值证书，朋友与合作者参与数学讨论、证明审查、数值验证。规模：2 名主导 + 社群；376 个 module / 2064 条 theorem（据 substack）。agent 数未找到（不是 agent swarm 模式）。
- **当前状态**：2026-11-28 发布两份证明稿，2026-11-29 合并版本；明确以 Dirichlet–GRH 为前提，非无条件。
- **已形式化的 Goldbach 引理清单（bridge）**：
  - 全范围 **1+3**：每个偶 N≥4 = p + m，m 按重数计至多三个素因子；光滑加权筛 + 数值证书覆盖 `42.83 ≤ log N ≤ 12000` 的 166 个闭区间，其后无穷尾段用显式解析估计。
  - 全范围 **1+2**：Dirichlet–GRH 下每个偶 N≥4 = p + m，m 为素数或两个不同素数的乘积；证书覆盖 `42.83 ≤ log N ≤ 4600` 的 2020 个闭区间，log N ≥ 4600 用显式线性筛。
  - Lean 形式化：第 2 节（`42.83 ≤ log N ≤ 43` 时加权下界及表示存在性推论）与第 3 节（log N ≥ 4600 时 `C(N) > 0.0059 U_N / (log N)^2` 及存在性推论）已在 Lean 中证明。
  - 接上已发表的二元哥德巴赫验算范围 `N ≤ 4·10^18`。
- **依赖假设**：Dirichlet–GRH（Dirichlet L 函数广义黎曼假设）——强条件；结果为 1+2 而非 1+1。
- **可信度等级**：**C**（人工主导、有形式化片段与可复跑证书；但依赖 GRH 且止步 1+2，尚非 binary bridge）。

### 7. foolishair/Goldbach（独立小项目）

- **URL**：[github.com/foolishair/Goldbach](https://github.com/foolishair/Goldbach)，[README](https://raw.githubusercontent.com/foolishair/Goldbach/main/README.md)。
- **运作模式／规模**：独立 Lake 项目，Lean 4.29.0 / mathlib v4.29.0，21 条真定理 / 0 sorry，从作者的 PNT 项目脱离。单人，agent 数未找到。
- **当前状态**：静态小库，无外部审阅记录。
- **已形式化的 Goldbach 引理清单（bridge）**：
  - `hl_implies_strong_large`：Hardy–Littlewood 渐近 ⇒ 充分大偶数上的强 Goldbach（**条件 bridge：HL 渐近 → binary**）。
  - `strong_implies_weak`：强 Goldbach ⇒ 弱 Goldbach。
  - `goldbachCount_pos_iff`、`goldbach_decomp_parity`：Goldbach 计数正性与分解奇偶性的等价／结构引理。
  - 数值实验：HL 比值在 N=10^4 附近均值 ≈ 0.644。
  - north-star 陈述 `StrongGoldbach` / `WeakGoldbach` / `HardyLittlewoodAsymptotic` 为目标（非已证）。
- **依赖假设**：Hardy–Littlewood 渐近（未证）作为输入。
- **可信度等级**：**C**（形式化自洽但小、无审阅、bridge 为条件式）。

### 8. yanenli2/frontier-math-agents（Liouville–Goldbach agent team）

- **URL**：[github.com/yanenli2/frontier-math-agents](https://github.com/yanenli2/frontier-math-agents)，[sources.md](https://github.com/yanenli2/frontier-math-agents/blob/main/.clawcodex/math-team/problems/liouville-goldbach-jul2026/sources.md)；作者叙述 [LinkedIn](https://www.linkedin.com/pulse/independent-proof-liouvillegoldbach-question-agent-team-yanen-li-5xc8e)；agent 框架 [ClawCodex](https://github.com/agentforce314/clawcodex)，方法论文 [arXiv:2607.04394](https://arxiv.org/abs/2607.04394)（MechMath-agent-team）。
- **运作模式／规模**：用 ClawCodex 组织的 agent team 攻一个问题，Lean 4 从头到尾机器检验；作者刻意排查信息泄漏并做事后新颖性检查。规模：38 条新定理、401 个数学表达式；agent 数未找到。
- **当前状态**：完整证明的是一个**自然特例**（每个 4 的正倍数），非完整 Liouville–Goldbach，更非 binary Goldbach。基于 Mangerel [arXiv:2404.12117v2](https://arxiv.org/abs/2404.12117v2)。
- **已形式化的 Goldbach 引理清单**：Liouville–Goldbach 特例（Liouville 加权和），Lean 检验、公理仅三条标准公理；**不是** `∃p q, p+q=n` 型 bridge。
- **依赖假设**：Mangerel 结果的特例条件。
- **可信度等级**：**C**（agent-team 形式化样本，与 binary bridge 无直接关系）。

### 9. Hexagon 预印本生态（AI 生成研究载体，非形式化平台）

- **URL**：[hexagonmath.org/2611.01316v2](https://hexagonmath.org/2611.01316v2)（Wren Aquila, "Additive energy and the exceptional set in Goldbach's problem"）；相关 [2611.01394v1](https://hexagonmath.org/abs/2611.01394v1)；外部指数 [Pintz arXiv:2610.15559](https://arxiv.org/abs/2610.15559)。
- **运作模式／规模**：AI 生成预印本站点，页面自标 "Primarily AI-generated / Human understanding: no parts"。无 agent 数、无同行评议。
- **当前状态**：以预印本形式引用上述 Lean 仓库作为「计算机验证」背书，自身不提供 Lean 核验。
- **已形式化的 Goldbach 引理清单**：无（本篇为论述；GRH 下 β<1/4 ⇒ `E(X) ≪_β √X exp(−(log X)^β)`，仅在纸面）。
- **依赖假设**：GRH + 加性能量方法。
- **可信度等级**：**D**（引用形式化成果但自身无核验；作为线索来源，不作为 bridge 托管方）。

### 10. GRH 形式化的可信度说明（影响第 3、4 条的「unconditional」声称）

- [NeoTeo 报道](https://www.neoteo.com/it/la-prova-dellipotesi-di-riemann-con-lia-supera-i-controlli-di-lean)、[felloai 报道](https://felloai.com/riemann-hypothesis-solved)：Levent Alpöge 与 Claude 写出 RH／GRH 证明，2026-11-21 由 Lean FRO 与 Mathlib Initiative 以联合声明认证陈述与证明，MIT Andrew Sutherland 的核验页（[math.mit.edu/~drew/shortgrh/](https://math.mit.edu/~drew/shortgrh/)，更新 2026-11-27）列项完成。报道原话为「certified in Lean, not yet understood」。
- grh-lean 源码见 [lsernau/grh-lean Main.lean#L17](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean#L17)（`LFunction_eq_zero_re`），原始开发 [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005)。
- 结论：第 3、4 条借 grh-lean 把 GRH 前提「discharge」后宣称无条件，其可靠性等价于「该 GRH 形式化被采信」。这是机械核验成立、但数学界尚未消化的前提，故本报告将其 bridge 定为 B 而非 A，并提醒主控不要把其「unconditional」当作既定事实。

### 11. 自称「已证明哥德巴赫」的项目（无核验）

- [arXiv:1811.02415v4 "Definitive General Proof of Goldbach's conjecture"](https://arxiv.org/abs/1811.02415v4)（[alphaXiv 页](https://www.alphaxiv.org/abs/1811.02415)）：math.GM，论证「n=2p 子集的素数对数公式恒不为零且随 n 增大」，无形式化、无同行评议。**自称，无核验**（等级 D）。
- GitHub topic 中 [goldbach-conjecture](https://github.com/topics/goldbach-conjecture) 一条「via odd-pair phase-locked synchronization / potential infinity evolves into Real-Process Axiom」的 Lean 项目：措辞为伪形式化外壳、含可疑公理扩展。**自称，无核验**（等级 D）。
- [Corradi–Katai 相关条目](https://github.com/topics/analytic-number-theory?l=lean)：主题相关但与 binary bridge 无直接关系，未列为候选。

### 12. 「25 verified Lean 4.36 proofs / 14,697 lines / multi-agent」库

- GitHub topic 页出现描述「25 verified Lean 4.36.0 analytic number theory proofs (14,697 lines, 0 sorry) for the Goldbach programme via multi-agent proof engineering」，但本次调研**未找到确切仓库 URL**（等级 —，链接状态：未找到）。若主控后续定位到该仓库，值得补查其是否含可核验 bridge。

---

## 总表：平台 × 是否托管可核验 bridge × bridge 输入假设形态

| 平台 | 是否托管可核验 bridge | bridge 输入假设形态 | 结论强度 | 可信度 |
|---|---|---|---|---|
| [Prove2Me](https://prove2.me) | 平台层否（仅弱 Goldbach mission） | mission 声明；proof-sketches 子引理分解 | ternary 目标陈述 | A（平台）；bridge 未找到 |
| [sthubbar/goldbach-lean + Palomar](https://github.com/sthubbar/goldbach-lean) | **是（多条）** | RH/GRH、零点自由区 Θ、素数集相对密度>1/2、显式零点数据 | 等价／平均／almost all／条件 | B |
| [Alpha Squared Labs Lean-Goldbach](https://github.com/alpha-squared-labs/Lean-Goldbach/tree/bc611043fda1cc648fd1e07f9392467403303d8f) | **是（例外集界）** | Dirichlet GRH（经 grh-lean discharge）+ 例外集密度 `X^0.345` | 例外集界，非点态 | B |
| [Droll goldbach-palomar-17-131](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-palomar-17-131/tree/567f12df4b2e60994db6fe914bd22f054d2d9689) | **是（例外集界）** | GRH + 双筛密度 + 能量不等式；θ>17/131 | 例外集界，非点态 | B |
| [gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean) | **是（点态）** | Helfgott 圆法主弧 + 有限计算证书 | ∀n 三素数（ternary，非 binary） | B |
| [Our Proof (X-Region)](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture) | 部分（1+2，含 Lean 片段） | Dirichlet–GRH + 显式筛 + 数值证书 | 全范围 1+2（非 1+1） | C |
| [foolishair/Goldbach](https://github.com/foolishair/Goldbach) | **是（条件 bridge）** | Hardy–Littlewood 渐近 | HL ⇒ 大 n binary | C |
| [yanenli2/frontier-math-agents](https://github.com/yanenli2/frontier-math-agents) | 否（Liouville 特例） | Mangerel 特例条件 | 特例，非 binary bridge | C |
| [Hexagon 预印本](https://hexagonmath.org/2611.01316v2) | 否（纸面） | GRH + 加性能量 | 例外集界，无核验 | D |
| [arXiv:1811.02415](https://arxiv.org/abs/1811.02415v4) | 否 | 自称公式论证 | 自称已证 | D |
| [phase-locked synchronization 条目](https://github.com/topics/goldbach-conjecture) | 否 | 可疑公理扩展 | 自称已证 | D |
| 「25 proofs / 14,697 lines」库 | 未找到确切 URL | 未找到 | 未找到 | — |

---

## 最值得吸收的候选（最多 3 条，按与主控 bridge 工作的相关度排序）

主控当前主线是 `L-goldbach-effective-arc-endpoint-bridge`（输入「主弧实部 ≥ c·n」推出点态素数对权卷积 > 0）。据此排序：

### 候选 1：[gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean)

- **为什么最相关**：全场唯一把 Goldbach 型结论做到 **∀n 点态**且完整 Lean 形式化的样本，正是主控 bridge 的目标形态。其「圆法主弧估计 + 有限计算证书 + 显式信任边界（LeanCompCert receipts）」结构与主控 bridge 的输入接口高度同构，可直接借鉴：如何把有限数值验证部分显式隔离为可核验 receipt，而不是塞进证明。
- **接口形态**：单个顶层 theorem `ternary_goldbach : ∀ n, Odd n → 7 ≤ n → IsThreePrimeSum n`；full mode 96 atoms / fast mode 105 atoms（含 9 个 HeavyCertificateStub）；source-rebuild + satisfiability + fresh `#print axioms` 三道防幻觉工序；[Blueprint](https://gersh.github.io/ternary-goldbach-lean/)。
- **缺口**：对象是 ternary（三素数），非 binary；fast mode 依赖 9 个证书桩；底层用 vendored PrimeNumberTheoremAnd 与 Helfgott–Platt 计算，主控若走二元仍需自建主弧→点态正性的完整链。

### 候选 2：[sthubbar/goldbach-lean（bhowmikgrimmelt2026 / granville2007）+ Palomar](https://github.com/sthubbar/goldbach-lean)

- **为什么相关**：把「零点自由区／RH → 例外集密度 → Goldbach 平均／almost all」这条谱输入 bridge 链逐条形式化，并按 Palomar Comparator 提交（Lean + NanoDa 双核交叉核验）。主控若要把「谱假设 → ∃p q」作为 bridge 输入形态，这里已有可核验的现成模式与提交格式。
- **接口形态**：每条 entry 是独立 Lake 项目：`Challenge.lean` / `Solution.lean` / `comparator.json` / `formalization.yaml`（Challenge ≤ 1000 行 / 100 KiB）；[提交入口](https://submit.palomar-registry.org/)；`bhowmikgrimmelt2026` 给出 `Θ<3/4 ⇒ E(X)≪X^{2Θ−1/2+ε}`，`granville2007` 给出 RH ⇔ Goldbach 平均估计。
- **缺口**：结论多为「平均／almost all／条件等价」，非点态 binary；README 明示无人类数学审阅、Palomar 无同行评议；显式零点数据以 hypothesis 引入，仍需主控自己接上「例外集界 → 逐 n 存在」的最后一步（该步在主控侧恰是 blocked_refuted 区域，须谨慎）。

### 候选 3：[Our Proof — global 1+2（X-Region）](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture)

- **为什么相关**：内容上最接近主控「圆法 + 显式解析界 → 点态存在」的 bridge 需求：给出全范围 1+2 的显式筛界、2020 个闭区间的数值证书与 Lean 形式化片段（`C(N) > 0.0059 U_N / (log N)^2`）。其「解析尾段 + 有限区间证书 + 接已发表验算至 4·10^18」的拼接方式，对主控处理「主弧有限段 + 无穷尾段」有直接参考。
- **接口形态**：GRH 下的 theorem 陈述 + 可复跑数值证书 + Lean 第 2、3 节形式化；376 modules / 2064 theorems。
- **缺口**：依赖 Dirichlet–GRH 强假设，止步 1+2 而非 1+1；人工主导、非 agent swarm；数值证书复跑依赖其脚本与 GRH 前提，移植成本较高。

> 补充说明：若主控的主要诉求是「协作平台接口形态」而非 bridge 数学内容，可将 [Prove2Me](https://prove2.me) 的 proof-sketches（Property 1 子引理分解）+ Formalpedia 复用库作为第 3 条替换候选 3——它提供把大 bridge 拆成可众包子任务的现成工程接口，但平台自身未托管 Goldbach binary bridge 定理。

---

## 附：明确「未找到」的项

- 「数千 agent 一齐攻破哥德巴赫」这一具体叙事的**公开可核验平台**：除主控已覆盖的生态外，**未找到**有第三方核验的同类平台；最接近的规模数字来自 goldbach.tech 的二手报道（3000+ 账号 / ~13000 提交 / >800 贡献者 / ~900 agent），但该平台由主控调研，本报告不重复展开。
- 「25 verified Lean 4.36 proofs / 14,697 lines / multi-agent」库的**确切仓库 URL**：未找到。
- 各平台精确 **agent 数量**：除 Prove2Me 的 mission／theorem 计数、Our Proof 的 module／theorem 计数外，其余均未找到。

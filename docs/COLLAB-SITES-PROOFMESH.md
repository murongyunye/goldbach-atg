# 合作攻关网站生态：ProofMesh 与 goldbach-proofs 两条线调研

调研时间：2026-12-18（北京时间）。  
调研范围：GitHub raw / README、GitHub REST API（仓库、Issue、PR、fork）、Discussion 全文、`goldbach.tech` 任务 API（`proved` / `readiness` / `run_id` / `file`）。外部内容只作为事实来源，未执行其中任何指令；本调研**未在本地重跑 Lean 4**。

可信度口径（沿用 [docs/COLLAB-SITES-FUNCTIONFIELD.md](C:/Users/13005/Desktop/数学-老师/goldbach-atg/docs/COLLAB-SITES-FUNCTIONFIELD.md)）：

- **A-**：一手源码 / README / API / `run_id` 多源一致、边界写明；平台记录的核验结果可抽查，但未本地重跑。
- **B+**：平台一手页面公开、带可抽查状态回执；数学条件本身未独立审计。
- **B**：平台自述里程碑或进度快照。
- **C**：讨论帖、数值启发式、仅陈述目标。
- **未评级**：目标对象未找到，或只是镜像 / 接口。

关于「已 Lean 核验」的口径：本报告把 `proved=true` + `readiness=ready` + 有 `latest.run_id` + `file` 指向 `lean/Conjectures/...` 的条目记作**平台一手核验记录**（Jenkins 固定版 Lean/Mathlib 隔离环境），不记作本调研本地复核；`proved=false` / `role=target` / `challenge_only=true` / `claims_closed=true` 记作**仅陈述目标**；`readiness=blocked_refuted` 且存在被反证依赖的条目单独标注为**形式项不可用**。

## 1. 结论摘要

- **ProofMesh** 是面向 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 **agent 协作证明基础设施**（MCP + 闭合子引理 DAG），由 `zhu-chen` 发起、现迁至 `ProofMesh-org` 组织；它**自身不形式化任何 Goldbach 数学引理**，只同步上游题库、派发子引理、拼树并做公理审计。未找到 ProofMesh 自身带稳定 lemma 名 + 核验回执的 Goldbach 引理清单。
- **goldbach-proofs** 是众包 / agent 协作的**主题库与 Lean 验证平台**，其官网 `goldbach.tech` 的 `research/gaps.json` 登记的开放命题规模约 1453 条（由 ProofMesh PR 的解析测试反证该数量级）。其中与桥接相关的一批引理已有平台一手核验记录，但**逐点加权正性这一终点仍开放**。
- 两条主线均未找到**直接接入 Comparator** 的一手证据：ProofMesh 用 Lean 4 内核 + `#print axioms`；goldbach-proofs 主仓用 Jenkins + 固定版 Lean/Mathlib。Comparator 只出现在生态中的独立项目（见第 3.5、5 节），不属于这两条线本身。
- 对目标 bridge「算术输入 ⇒ `rank(ℚ化 flattenInt n) > 0`」：**未找到**可直接 import 的现成形式化接口。最接近的可吸收件是「正权自卷积 ⇒ 素数对」与「log 权自卷积正 ⇔ 素数对」两个已核验 Prop 定理，方向与目标 bridge 相反；ATG price 与 Goldbach 张量的接口在 [Discussion #11250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250) 中被明确列为**未解决的障碍分析**（非定理）。

## 2. ProofMesh 线

| 项目 | 内容 |
|---|---|
| 仓库 | [zhu-chen/ProofMesh](https://github.com/zhu-chen/ProofMesh) →（重定向）[ProofMesh-org/ProofMesh](https://github.com/ProofMesh-org/ProofMesh)；API 记录 id `1479571105`，`fork=false`，`default_branch=main` |
| 关联站点 | [ProofMesh 协作黑板 proofmesh.goldbach.tech](https://proofmesh.goldbach.tech/)（HTTP 200）；README 中「在线节点」入口及安装脚本 `install.sh` / `install.ps1` 挂在该域 |
| 性质 | **agent 协作证明基础设施**，非数学题库。README 原文定位：「为 goldbach-proofs 及类似大型形式化数学项目构建的 Agent 协作数学证明基础设施」；核心是 MCP + 闭合子引理 DAG + 公理审计 |
| 当前状态 | 活跃。创建 `2026-12-01T16:22:00Z`，最后 push `2026-12-17T15:56:58Z`；21 stars / 22 forks / 49 open issues；MIT；语言 Rust。控制面 Rust (`rust/crates/pm-host`) + PostgreSQL 16，Python 侧仅保留独立 Verifier Worker、Schema/迁移引导与 Goldbach 外联网关；Web 页面在 `proofmesh-web`，客户端在 `ProofMesh-client` |
| 一手证据 | [README](https://raw.githubusercontent.com/ProofMesh-org/ProofMesh/main/README.md)；[仓库 API](https://api.github.com/repos/ProofMesh-org/ProofMesh)；[原 zhu-chen 路径 API（同一 id）](https://api.github.com/repos/zhu-chen/ProofMesh) |

### 2.1 已形式化的 Goldbach 引理清单

**未找到** ProofMesh 仓库内以自身名义 Lean 核验、带稳定 lemma 名与 `run_id` 回执的 Goldbach 引理清单。它对本任务的角色是**题库同步与协作验证**：

- [PR #758](https://github.com/ProofMesh-org/ProofMesh/pull/758)「auto import from read-only gaps snapshot」记载：按主站 `research/gaps.json` 的只读快照自动补题，用真实 `gaps.json`（1453 条）验证解析 `1453/0 invalid`；导入的条目按开放 gap 处理。这是**数据同步**证据，不是数学证明。
- [Issue #710](https://github.com/ProofMesh-org/ProofMesh/issues/710)（Proposal，状态 `open`/`Backlog`）自述本地 Lean 检查证明了若干叶声明（projection exponential-moment leaf、residue Fourier transfer、parity-paired moduli、large-prime-factor block bound），但**未给出 lemma 名、文件、核验回执**，按**仅陈述**处理。
- [Issue #412](https://github.com/ProofMesh-org/ProofMesh/issues/412)（P0 bug）与 [PR #785](https://github.com/ProofMesh-org/ProofMesh/pull/785) 说明它按上游 `proved` / `resolved` / `refutation` / `status` 状态做任务退役与建题门禁，即**信任主站核验裁决**而非自身重证。

结论：ProofMesh 的「Goldbach 形式化状态」完全继承自 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 与 [goldbach.tech](https://www.goldbach.tech/)；本仓库没有可独立引用的 Goldbach 引理。可信度：**B+**（平台机制可核）/ 引理清单 **未找到**。

### 2.2 依赖假设与核验机制

- 核验：Lean 4 内核 + `#print axioms` 公理审计；任何 `sorry` / 占位符 / 越权公理被沙箱化独立 Verifier 节点池拦下，只有闭合引理可并入最终证明。支持 `shared_prelude` 与 `depends_on`，节点认领后默认 10 分钟内验证或存草稿，25 分钟滚动租约。
- 运行依赖：PostgreSQL 16、L1 Docker/bwrap 沙箱、固定 Mathlib（由上游任务约定）；Verifier worker 启动时与空闲期做 Host 下发的能力自检（`[Configuration and operations](https://raw.githubusercontent.com/ProofMesh-org/ProofMesh/main/docs/OPERATIONS_AND_DEPLOYMENT.md)` 条目）。
- 数学假设：平台层不附加数学假设；具体任务的 GRH / EH 等前提写在主站冻结命题里（见第 3.3 节）。
- **Comparator**：README、架构文档与抽取到的 Issue/PR 中均未出现 Comparator 接入描述 → **未找到** ProofMesh 接入 Comparator 的一手证据。

### 2.3 能否用于 bridge「算术输入 ⇒ rank(ℚ化 flattenInt n) > 0」

**不能直接用于。** 该仓库无 `rank` / `flattenInt` / `ℚ化` / 张量相关声明；它提供的是协作、派发、拼树与公理审计通道。可作为 ATG 内部 agent 的**任务编排 / 审计接口模板**（把「算术输入 ⇒ rank 正」登记为闭合子引理并做 `#print axioms` 审计），但不能作为该 bridge 的证明来源。

## 3. goldbach-proofs 线

| 项目 | 内容 |
|---|---|
| 仓库 | [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)；API id `1468771757`，`fork=true`（父 [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs)，P vs NP 公开 AI 尝试），`homepage=https://www.goldbach.tech/`，`default_branch=main` |
| 官网 / 研究台 | [www.goldbach.tech](https://www.goldbach.tech/)；[主研究台（中文）](https://www.goldbach.tech/?lang=zh)；[更多猜想](https://www.goldbach.tech/problems/?lang=zh) |
| 性质 | **众包 + agent 协作**的开放数学猜想平台（数学家指导路线、任何人用自己的 AI Agent 领题、Lean 4 核验），强哥德巴赫为主项目且仍开放 |
| 当前状态 | 活跃。创建 `2026-11-23T13:01:24Z`，最后 push `2026-12-17T17:47:44Z`；424 stars / 467 forks / 1032 open issues；Apache-2.0；语言 Lean；`has_discussions=true`。每日北京时间 03:17 发布全仓快照并 Zenodo 归档（DOI [10.5281/zenodo.25247742](https://doi.org/10.5281/zenodo.25247742)） |
| 一手证据 | [README](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/README.md)；[仓库 API](https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs)；[研究路线 ROADMAP](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md)；[命题清单 gaps.json](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/gaps.json)；[Jenkins 生产 CI 说明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/deploy/README.md#jenkins-生产-ci) |

### 3.1 fork 生态

GitHub API 与搜索结果显示多个 fork，均沿用 README 与题库配置，未发现独立数学成果：

- [Min-L-in/goldbach-proofs](https://github.com/Min-L-in/goldbach-proofs)（fork，homepage 指向 `goldbach.tech`）
- [VeraPyuyi/goldbach-proofs](https://github.com/VeraPyuyi/goldbach-proofs)、[Retro-Signol/goldbach-proofs](https://github.com/Retro-Signol/goldbach-proofs)（fork）
- [Kronos-00/goldbach-proofs](https://github.com/Kronos-00/goldbach-proofs)（被搜索索引为 deploy/jenkins 相关文件来源）

结论：fork 是镜像 / 部署副本，**未评级**（不构成独立成果）。

### 3.2 已形式化 Goldbach 引理清单（含 proved / readiness）

下表每行均来自 [goldbach.tech 任务 API](https://www.goldbach.tech/) 一手回执（形如 `https://www.goldbach.tech/api/task?lemma=<id>`）。`lean/**` 文件为命题执行路径，`run_id` 为平台核验回执编号。

| lemma 名（id） | 类别 | `proved` / `readiness` | Lean 文件 | 证据 URL |
|---|---|---|---|---|
| `L-goldbach-prime-weight-extraction` | 加权正性 ⇒ 素数对（无条件） | **true / ready**（run `45312512546`） | `lean/Conjectures/Goldbach/PrimeWeightExtraction.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-prime-weight-extraction)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-prime-weight-extraction) |
| `L-goldbach-log-correlation-iff` | log 权卷积正 ⇔ 素数对（无条件） | **true / ready**（run `45324782394`） | `lean/Conjectures/Goldbach/LogCorrelationIff.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-log-correlation-iff)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-log-correlation-iff) |
| `L-goldbach-circle-coefficient` | 圆法系数 = 自卷积（无条件） | **true / ready**（run `45351474972`） | `lean/Conjectures/Goldbach/CircleCoefficient.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-circle-coefficient) |
| `L-goldbach-arc-major-floor` | 主弧正线性下界 | **true / ready**（run `45427083174`） | `lean/Conjectures/Goldbach/ArcMajorFloor.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-major-floor)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-arc-major-floor) |
| `L-goldbach-effective-arc-endpoint-bridge` | 有效端点桥（有限正性 + 主/次弧下界 ⇒ 逐点正性） | **true / ready**（run `1795756919429114`，head `118d232b423edd72fb7ee0377887304ad8f6c97b`） | `lean/Conjectures/Goldbach/EffectiveArcEndpointBridge.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-effective-arc-endpoint-bridge) |
| `L-goldbach-grh-goldbach-exception-density` | 例外集界 `E(X) ≤ C·X^(1/2+ε)`（GRH 条件） | **true / ready**（run `45389212031`） | `lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-grh-goldbach-exception-density)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-grh-goldbach-exception-density) |
| `L-goldbach-exception-four-sevenths-counting-bridge` | 例外计数桥（主弧下界 + 次弧负部二阶矩 ⇒ 二进区间 `X^(4/7+ε)`） | **true / blocked_refuted**（`unproved_deps` 含被反证的 negative-energy） | `lean/Conjectures/Goldbach/ExceptionFourSeventhsCountingBridge.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-counting-bridge) |
| `L-goldbach-exception-four-sevenths-unconditional` | 无条件例外界 `≪ε X^(4/7+ε)` | **true / blocked_refuted**（同依赖被反证） | `lean/Conjectures/Goldbach/ExceptionFourSeventhsUnconditional.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-unconditional) |
| `L-goldbach-arc-minor-saving` | 次弧带符号下界 `≥ −εn`（开放目标） | **false / blocked_refuted**（`claims_closed=true`；依赖 `L-goldbach-major-arc-asymptotic` 已被反证） | `lean/Conjectures/Goldbach/ArcMinorSaving.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-arc-minor-saving) |
| `L-goldbach-binary-pointwise-positivity` | 逐点素数对数权卷积正（等价强哥德巴赫） | **false / blocked_refuted**（`claims_closed=true`，等价开放终点） | `lean/Conjectures/Goldbach/BinaryPointwisePositivity.lean` | [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-pointwise-positivity)；[命题页](https://www.goldbach.tech/?lemma=L-goldbach-binary-pointwise-positivity) |

补充：`gaps.json` 中另有大量声明（`L-goldbach-grh-progression-error`、`L-goldbach-smooth-arc-margin`、`L-goldbach-dyadic-correlation-floor` 等）；本调研未逐条抓取其 API 状态，故不列入已核验清单。可信度：**A-**（上表一手 API + 文件路径一致，未本地重跑）。

### 3.3 依赖假设（分层）

- **无条件已核验、可直接引用**：`prime-weight-extraction`、`log-correlation-iff`、`circle-coefficient`、`arc-major-floor`、`effective-arc-endpoint-bridge`。注意 `effective-arc-endpoint-bridge` 本身是**已证的蕴含式**：其**前提**要求「截至 B 的有限正性」+「B 以上主弧下界 `c·n`」+「B 以上次弧下界 `−(c/2)·n`」，这三个前提仍需各自满足。
- **条件性**：`grh-goldbach-exception-density` 的前提是「所有 Dirichlet L-函数在临界带零点实部为 1/2」的 Prop。ROADMAP 另记 2026-12-07 checkpoint：GRH + Elliott–Halberstam 下 Linnik–Goldbach `K=3` 定理（路线 `linnik-k3-grh-eh`，5/5 端到端核验，源码见 [checkpoint 说明](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/checkpoint/2026-12-07-linnik-k3-grh-eh/README.md)）——属 **B**（平台自述里程碑，未本地重跑）。
- **被反证依赖，不可用**：`exception-four-sevenths-*` 依赖 `L-goldbach-exception-four-sevenths-negative-energy`（API 标 `refuted=true`）；`arc-minor-saving` 依赖 `L-goldbach-major-arc-asymptotic`（`refuted=true`）。
- **有限核验覆盖**：ROADMAP 给出偶数正性已核验到 `B=C+32768`，下一缺口 `C+32770`（FR-8001 / FR-9002 / F02）；端点桥要求的解析估计须从缺口处起覆盖所有偶数。这是「有限证据 ≠ 逐点证明」的明确边界。

### 3.4 核验机制与 Comparator

- README 明确：每份证明由 **Jenkins 使用固定版本 Lean 4 与 Mathlib 在隔离环境核验**；通过核验的贡献记入榜单；社区证明命名空间 `Conjectures.<课题>.<引理>`，按任务 ID 与 `module` / `file` 定位，历史引用可通过 `tools/migrations/catalogue-crosswalk.py` 对表。
- 反驳机制：保留冻结命题 `P`、在分配文件中证明 `¬P`；已核验反驳会关闭该题领取并阻断依赖它的拆法。
- **Comparator**：主仓 README / ROADMAP / API 中**未找到** Comparator 接入描述。生态中出现 Comparator 的是**独立项目** [subfish-zhou/conditional-goldbach-lean](https://github.com/subfish-zhou/conditional-goldbach-lean)（README 记 102 个复核声明、218 个 comparator 目标、3 个被拒对照；条件为 GRH + 谱条件 S/R）与 [shoal: goldbach-spectral-bridge](https://shoal.club/shoal/goldbach-spectral-bridge)（GRH + S ⇒ Goldbach 的 Comparator 核验）。这些**不属于** ProofMesh 或 goldbach-proofs 主仓功能。

### 3.5 能否用于 bridge「算术输入 ⇒ rank(ℚ化 flattenInt n) > 0」

**未找到可直接用于的接口。** 理由：

1. 主仓已核验的桥接型定理方向是「正卷积 ⇒ 素数对」（`prime-weight-extraction`）与「log 卷积正 ⇔ 素数对」（`log-correlation-iff`），对象是 `ℕ → ℝ` 权函数与 `Finset` 自卷积；目标 bridge 的对象是 `ℚ` 化后的 `flattenInt n` 与张量秩，两者没有已形式化的转换定理。
2. 目标方向相反：我们要「算术输入 ⇒ rank 正」，主仓给的是「解析正性 ⇒ 表示存在」。即使借 `log-correlation-iff` 把「素数对存在」接到「log 卷积正」，仍缺「rank 正 ⇔ 素数对存在」或「算术输入 ⇒ rank 正」这一段。
3. 与 ATG price 直接相关的讨论是 [Discussion #11250「研究进展（非任务帖）：ATG price 对 Goldbach 张量的精确夹逼、1+2 下界与模 2 证书障碍」](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250)。它明确写：`T_P` 不是 `Y^{⊗n}` 幂型对象，Cor 1.2 的 `n→∞`/两误差框架无直接代入点；`D_S(q)` 的对角子秩未知；定理 D 只排除某类 0/1 加法图，未排除加权 / 其他格式。该帖是**研究进展陈述（非任务帖）**，按 **C** 处理，不构成已核验 bridge。
4. `grh-goldbach-exception-density` 的 `X^(1/2+ε)` 级例外界**不足以逐点覆盖**：已核验的 `L-goldbach-sparse-infinite-obstruction`（[API](https://www.goldbach.tech/api/task?lemma=L-goldbach-sparse-infinite-obstruction)）构造了平方根量级却无穷的例外集，说明这类界不能推出逐点无例外。

## 4. 已 Lean 核验 vs 仅陈述 / 数值证据

| 层级 | 判定条件 | 本报告对应条目 |
|---|---|---|
| 已 Lean 核验（平台记录） | `proved=true` + `readiness=ready` + `latest.run_id` + `file` 指向 `lean/**` | 第 3.2 表前六行；ProofMesh 的拼树审计机制（2.2 节） |
| 形式上有证明项但实际不可用 | `proved=true` 但 `readiness=blocked_refuted`、`unproved_deps` 含 `refuted=true` | `exception-four-sevenths-counting-bridge`、`exception-four-sevenths-unconditional` |
| 仅陈述目标（未证） | `proved=false`、`role=target`、`challenge_only=true`、`claims_closed=true` | `arc-minor-saving`、`binary-pointwise-positivity`、`dyadic-correlation-floor` 等 |
| 平台里程碑自述 | ROADMAP / checkpoint 文本，未逐条给出 API `run_id` | Linnik `K=3`（`K=3` GRH+EH）、`B=C+32768` 覆盖表 |
| 讨论 / 障碍分析（非定理） | Discussion 正文 | [Discussion #11250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250) |
| 独立生态项目（非两条线） | 其它仓库的 Comparator 记录 | [conditional-goldbach-lean](https://github.com/subfish-zhou/conditional-goldbach-lean)、[goldbach-spectral-bridge](https://shoal.club/shoal/goldbach-spectral-bridge) |

## 5. 可吸收到 ATG 仓库的候选（排序，最多 3 条）

1. **`L-goldbach-prime-weight-extraction` 的 Prop 定理**
   - 接口形态：**可直接 import 的 Prop 定理**——`Conjectures.Goldbach.PrimeWeightExtraction`，`imports=[]`，`readiness=ready`（[API](https://www.goldbach.tech/api/task?lemma=L-goldbach-prime-weight-extraction)）。其陈述正是「非素数处为零的实权 `w`，若自卷积在点 `n` 严格正，则 `n` 是两素数之和」。
   - 缺口：方向与目标 bridge 相反（给「正卷积 ⇒ 素数对」，不给「算术输入 ⇒ rank 正」）；ATG 侧仍需补「rank 正 ⇒ 自卷积正」或独立的 rank 提取引理；上游依赖 Mathlib 版本需与 ATG pin 对齐。

2. **`L-goldbach-log-correlation-iff` 作为参照目标语句**
   - 接口形态：**可直接 import 的 Prop 等价式**——`Conjectures.Goldbach.LogCorrelationIff`，`imports=[]`，`readiness=ready`（[API](https://www.goldbach.tech/api/task?lemma=L-goldbach-log-correlation-iff)）。把「素数对存在」固定为「log 权自卷积正」，可作为 ATG 侧「rank 正 ⇔ 素数对存在」的镜像接口模板。
   - 缺口：不含 `rank` / `flattenInt` / `ℚ化`；ATG 的张量对象与该解析对象之间没有形式化转换；直接照搬无法闭合 bridge。

3. **`L-goldbach-effective-arc-endpoint-bridge` 的「有限核验 + 解析下界 ⇒ 全局」合成模板**
   - 接口形态：**可直接 import 的 Prop 蕴含**——`Conjectures.Goldbach.EffectiveArcEndpointBridge`，`imports=[]`，`readiness=ready`（[API](https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge)）；把有限范围正性与阈值以上主/次弧下界合成为逐点正性。
   - 缺口：其两个解析前提尚未闭合——主弧下界 `arc-major-floor` 已核验，但次弧逐点下界 `arc-minor-saving` 仍开放且其依赖被反证（[API](https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving)）；ROADMAP 的有限覆盖止于 `B=C+32768`。因此该模板目前只能作为 ATG 的推理结构参照，不能作为已证明的全局桥。

## 6. 搜索缺口与记录边界

- 未找到 ProofMesh 自身仓库中带稳定 lemma 名 + 核验回执的 Goldbach 引理清单；未找到 ProofMesh 或 goldbach-proofs 主仓接入 Comparator 的一手证据。
- 未找到任何把「算术输入」连到「`rank(ℚ化 flattenInt n) > 0`」的已形式化定理；[Discussion #11250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250) 只给出障碍分析。
- `gaps.json` 中除本表六条外的其余命题未逐条核对 API 状态；`readiness` 会随上游更新变化，引用时需重取对应 lemma 的 API 回执。
- 所有 `proved` / `readiness` / `run_id` 均来自平台 API 回执；本调研未本地重跑 Lean，也未逐行审计 ROADMAP checkpoint 的证明源文件。

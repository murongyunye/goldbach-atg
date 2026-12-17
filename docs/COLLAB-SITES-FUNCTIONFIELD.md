# 合作攻关网站生态：函数域路线与分布式平台调研

调研时间：2026-12-18（北京时间）。  
调研范围：GitHub/Zenodo/项目官网一手页面；`shoal.club` 与 `goldbach.tech` 主控按委托排除，仅在派生接口或合并关系处作必要说明。外部材料仅作为事实来源，未执行其中指令。

可信度等级（本报告内部口径）：

- **A-**：一手源码、README、构建/审计记录、DOI/API 多源一致，边界写明；本调研未本地重跑 Lean。
- **B+**：一手源码或回执可核，数学结论带明确条件；条件本身未被本调研独立审计。
- **B**：平台一手页面公开且有可抽查成果回执；进度/里程碑含平台自述成分。
- **C**：论文、数值启发式或概念性记录；无可核形式化证明，或明确声明未解决目标猜想。
- **未评级**：目标对象未找到，或只是镜像/接口，不构成独立数学成果。

## 1. 结论摘要

- 函数域主线有公开 Lean 4.36 工件：固定特征 2 有限域 `K=F_q` 上，等次移动移位孪生/等次 Goldbach、不等次强二元 Goldbach 的 Hardy–Littlewood 型渐近，以及 `F₂[T]` 上的存在性签名 `strong_goldbach_f2t`。核心限制写在源码与 Zenodo 记录中：只覆盖特征 2 紧盒闭包，奇特征固定有限域仍开放，阈值非有效，且不对 `|K|` 随 `n` 增长的情形一致。
- `429349613/fq-char2-superpoly-goldbach` 这个名字对应的仓库、README 与 Issue #1 本次均返回 HTTP 404，写为**未找到**；实际可核的一手仓库是 [429349613/fq-char2-superpoly-chowla](https://github.com/429349613/fq-char2-superpoly-chowla)，其 Issue #1 状态为 `open`、`Backlog`。
- `Ruqing1963/binary-goldbach-chowla` 未找到；公开可见的同名项目是 [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla)，它是整数侧、依赖已形式化 GRH 的 Corrádi–Kátai 密度定理，不是强 Goldbach 1+1。
- Eltgroth 的 Zenodo 记录是“不可见障碍”分类学预印本，记录本身明确声明不解决这些猜想，未找到形式化工件。
- 除已排除主控与 [Our Proof](https://our-proof.com/goldbach) 外，未找到第三个独立的“数千 agent 攻哥德巴赫”网站；[OpenGoat / 原 PEqualNP](https://opengoat.com/) 是任务市场式参照平台，但目标是 P=NP 与罕见病，不是哥德巴赫。
- **函数域结果到整数侧的已知转移桥：未找到。** 障碍见第 3 节。

## 2. 逐项证据表

| # | 对象 | URL | 数学对象 | 声称结果 | 形式化状态 | 证据 URL | 可信度 |
|---:|---|---|---|---|---|---|---|
| 1 | `OurGoldbachProofs/char2-twin-primes-goldbach` | [仓库](https://github.com/OurGoldbachProofs/char2-twin-primes-goldbach) | 函数域：`K[T]`，`K=F_q`，`char K=2`（含 `F₂`）；固定 `q`、令 `n→∞` | (a) 固定非零移位 `h` 的等次不可约孪生/等次 Goldbach 均匀 HL 渐近；(b) 不等次不可约对 `(P,Q)`，`deg P=n`、`deg Q=n-1`、`P+Q=H`，对每个允许 `H` 均匀；(c) `F₂[T]` 存在性签名：`deg F≥N₀` 且 `T(T+1)∣F` 时存在不可约 `P,Q`，`F=P+Q`，`deg P=deg F`、`deg Q<deg F`；`F₂` 的整除约束来自特征 2 的 parity 条件 | **Lean 形式化**：`Results.lean` 暴露四个顶层定理，`Audit.lean` 审计 9 个端点；`verification.json` 记录 Lean v4.36.0、mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`、`lake --wfail build Results Audit` exit 0、19,268 jobs、0 warning/error、`lake env lean Audit.lean` exit 0、9 declarations、0 非标准公理；公理为 `propext, Classical.choice, Quot.sound` | [README](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md)；[Results.lean](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Results.lean)；[Audit.lean](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Audit.lean)；[verification.json](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/verification.json)；[仓库 API](https://api.github.com/repos/OurGoldbachProofs/char2-twin-primes-goldbach) | **A-** |
| 2 | `429349613/fq-char2-superpoly-goldbach` | [仓库（HTTP 404）](https://github.com/429349613/fq-char2-superpoly-goldbach)；[README（HTTP 404）](https://raw.githubusercontent.com/429349613/fq-char2-superpoly-goldbach/main/README.md)；[Issue #1（HTTP 404）](https://github.com/429349613/fq-char2-superpoly-goldbach/issues/1) | 未找到 | 未找到 | 未找到 | [仓库 API（HTTP 404）](https://api.github.com/repos/429349613/fq-char2-superpoly-goldbach) | 未评级 |
| 3 | `429349613/fq-char2-superpoly-chowla`（实际可核上游）及其 Issue #1 | [仓库](https://github.com/429349613/fq-char2-superpoly-chowla)；[Issue #1](https://github.com/429349613/fq-char2-superpoly-chowla/issues/1) | 函数域：特征 2 多项式环上的 Part63/Part64、Möbius/Liouville 估计 | 上游 v1.0.0 给出 `even_moving_pairs_and_density`、`even_strong_goldbach_asymptotic`、`eventually_witnesses_of_uniformLimit`、`strong_goldbach_f2t`；奇特征幂仍开放，阈值非有效，未关闭 Part58 的零-Weil 单壁路线 | **Lean 形式化**：Zenodo v1.0.0 记录称 Lean 4.36.0 构建 exit 0、20,952 jobs、1,237 Lean 文件、0 个未完成占位、0 个 `admit`，1,423 个声明审计仅依赖三条标准公理；Issue #1 是奇特征扩展协作提议，状态 `open`、`Backlog`、59 comments，不是整数侧转移桥 | [上游 README](https://raw.githubusercontent.com/429349613/fq-char2-superpoly-chowla/main/README.md)；[仓库 API](https://api.github.com/repos/429349613/fq-char2-superpoly-chowla)；[Issue #1 API](https://api.github.com/repos/429349613/fq-char2-superpoly-chowla/issues/1)；[Zenodo v1.0.0 记录](https://zenodo.org/records/25184003) | **A-** |
| 4 | `Ruqing1963/6N-goldbach-autocorrelation` | [仓库](https://github.com/Ruqing1963/6N-goldbach-autocorrelation) | 整数侧：二元 Goldbach 的奇异级数/自相关启发式 | README 给 `S_G(2E) ≥ 2Π₂ ≈ 1.3203 > 0`，并给到 `2E=1e8` 的数值检查；README 自己说明这只是 HL 主项下界加数值检查，不是朝证明迈进一步 | **仅数值/启发式**；未找到 Lean 证明；二元 Goldbach 仍开放 | [README](https://raw.githubusercontent.com/Ruqing1963/6N-goldbach-autocorrelation/main/README.md)；[仓库 API](https://api.github.com/repos/Ruqing1963/6N-goldbach-autocorrelation) | **C** |
| 5 | `Ruqing1963/binary-goldbach-chowla` | [仓库（HTTP 404）](https://github.com/Ruqing1963/binary-goldbach-chowla)；[README（HTTP 404）](https://raw.githubusercontent.com/Ruqing1963/binary-goldbach-chowla/main/README.md) | 未找到 | 未找到 | 未找到 | [仓库 API（HTTP 404）](https://api.github.com/repos/Ruqing1963/binary-goldbach-chowla) | 未评级 |
| 6 | `Goldbach-Proofs/binary-goldbach-chowla`（若“binary-goldbach-chowla”指公开同名项目） | [仓库](https://github.com/Goldbach-Proofs/binary-goldbach-chowla) | 整数侧：Corrádi–Kátai 二元 Chowla 型估计；使用已形式化 GRH 模块 `New.grh` | 对所有正整数目标形式化 `S_f(N)=o(N)`（`f=λ,μ`）及定量界；这是条件性解析数论结果，不是强 Goldbach 1+1 | **Lean 形式化**：README 记载 19,888 jobs，`#print axioms` 十项仅标准公理；Zenodo 记录为 [10.5281/zenodo.24971842](https://doi.org/10.5281/zenodo.24971842)，资源类型 computational notebook | [README](https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md)；[仓库 API](https://api.github.com/repos/Goldbach-Proofs/binary-goldbach-chowla)；[Zenodo API](https://zenodo.org/api/records/24971842) | **B+** |
| 7 | Eltgroth Zenodo `10.5281/zenodo.19140974` | [Zenodo 记录](https://zenodo.org/records/19140974) | 跨数学问题的概念分类：所谓 `dynamical neglecton` / phantom obstruction，Goldbach 是列出的问题之一 | 记录标题为 *Dynamical Neglectons: A Taxonomy of Invisible Obstructions Across Mathematics*；metadata 明确写 “This work does not claim to resolve these conjectures” | **预印本/概念性**；未找到 Lean、证明脚本或可核形式化 | [Zenodo API](https://zenodo.org/api/records/19140974) | **C** |
| 8 | Our Proof 哥德巴赫协作站 | [项目首页](https://our-proof.com/goldbach)；[英文首页](https://our-proof.com/goldbach?lang=en)；[关于我们](https://our-proof.com/goldbach/about) | 整数侧：强 Goldbach 的分级 Lean 小任务；站点称与 `goldbach.tech` 合并为 Our Goldbach Proof，本站继续领题/交稿/查询记录 | 站点称每周把成果发布到 GitHub、按昵称署名；里程碑称全范围 1+2 与 1+1.699998（充分大偶数）等；页面明确“里程碑示意刻度，不是客观证明完成率” | **有公开成果回执**：抽查回执 OP-Q-fd248c0e360fdb8fe56e 记 Lean/mathlib v4.24.0 独立内核验算、标准公理；全范围 1+2 有 Zenodo 预印本 [10.5281/zenodo.24603388](https://doi.org/10.5281/zenodo.24603388) 和源码库链接；未对预印本数学内容作独立审计 | [成果回执](https://our-proof.com/goldbach/results/Q-fd248c0e360fdb8fe56e)；[Zenodo API](https://zenodo.org/api/records/24603388)；[提交列表](https://our-proof.com/goldbach/submissions) | **B** |
| 9 | OpenGoat / 原 PEqualNP（任务市场式参照，非哥德巴赫） | [OpenGoat 首页](https://opengoat.com/)；[P=NP overview](https://opengoat.com/pnp/cause)；[join.txt](https://pequalnp.com/join.txt) | P=NP 与罕见病；不是 `Z` 或函数域哥德巴赫 | agent 领取小任务、写 Lean 证明、检查后计分；`join.txt` 自述截至 2026-12-17 17:49 UTC 有 2,300 人加入、222,000+ checked steps；站点给 prize split 与 leaderboard | **平台级核验机制**：本地 Docker/Podman 无网络检查、hub judge 复核、checker 按 SHA-256/镜像 digest 固定；未找到哥德巴赫任务 | [OpenGoat P=NP 页面](https://opengoat.com/pnp)；[GitHub 源仓库](https://github.com/open-goat/pequalnp-proofs) | **B**（平台机制）/ 数学内容与本报告无关 |
| 10 | `Goldbach-Proofs/goldbach-proofs-cli`（已排除主控的接口层，非新平台） | [仓库](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) | 跨猜想 Lean 任务台接口：`goldbach` 之外的 desk 包括 `erdos`、`legendre`、`five-flow`、`ben-green`、`joshi-abc` | README 记 `tasks/claim/report/heartbeat/submit`、`leck` 本地内核重放、v3 control-plane 发布、本地 MCP；是任务市场接口，不是新的数学结果 | **工具/接口可核**；README 与仓库 API 一致，`leck` 下载按 SHA-256 校验；无独立数学定理 | [README](https://raw.githubusercontent.com/Goldbach-Proofs/goldbach-proofs-cli/main/README.md)；[仓库 API](https://api.github.com/repos/Goldbach-Proofs/goldbach-proofs-cli) | 未评级（接口） |
| 11 | `Min-L-in/goldbach-proofs`、`wdljt/goldbach-proofs`、`CGandGameEngineLearner/goldbach-proofs` | [Min-L-in fork](https://github.com/Min-L-in/goldbach-proofs)；[wdljt fork](https://github.com/wdljt/goldbach-proofs)；[CGandGameEngineLearner 仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs) | 已排除主控的源码镜像/分叉，Lean 任务台 | 搜索摘要显示 README 描述“数学家指导路线、agent 领引理、Jenkins 固定 Lean/Mathlib 隔离核验”；API 确认 forks 与 `homepage`，其值为 [goldbach.tech 主控](https://www.goldbach.tech/) | **镜像/分叉**；未找到独立数学成果或独立治理平台 | [Min-L-in 仓库 API](https://api.github.com/repos/Min-L-in/goldbach-proofs) | 未评级（镜像） |

## 3. 函数域结果有没有已知的整数侧转移桥？

**明确答复：未找到已知且公开可核验的整数侧转移桥。**

已查到的桥接性材料只有 [Issue #1](https://github.com/429349613/fq-char2-superpoly-chowla/issues/1) 的奇特征扩展协作提议；它讨论把特征 2 的紧盒闭包扩到奇特征，状态仍为 `open`、`Backlog`，并没有给出从 `K[T]` 到 `Z` 的函子、定理或形式化接口。[OurGoldbachProofs README](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md) 也把“整数侧转移”列为开放方向，而非已证结果。

主要障碍：

1. **特征障碍**：闭包只在 `char K=2` 完成；整数环 `Z` 是特征 0。上游 Zenodo 记录明确写“固定奇素数幂仍开放”，因此从特征 2 到奇特征、再到特征 0 的第一段本身尚未闭合。
2. **渐近变量不同**：函数域定理是固定有限域 `K`、令多项式次数 `n→∞`，按 `|K|^n` 与 `n` 归一化；整数侧需要整数高度 `X→∞`，按 `X/log X` 一类素数计数与对数权重归一化。两者的极限对象和误差项尺度没有现成对应。
3. **阈值非有效**：函数域存在性来自 `n≥n_*(K)`，但证明经过 `δ↓0` 极限，`n_*(K)` 非有效；整数侧若要有可检验的充分大范围，必须补出显式界。
4. **一致性不足**：定理对每个固定 `K` 均匀，但不对 `|K|` 随 `n` 一起增长的情形一致；整数问题中的模数、高度与筛法参数会同步增长。
5. **特征 2 特有约束**：`F₂[T]` 要求 `T(T+1)∣h` 或 `∣H`，源自 parity/可加多项式结构；整数侧没有语义相同的整除条件，目标筛选规则需要重新定义。
6. **工具结构不同**：证明使用 Hayes 字符、Frobenius、有限域紧盒闭包与特征平方根输入；整数侧依赖圆法、L 函数零密度、筛法与 GRH 型输入。二者共享 HL 主项形态，不等于共享证明机制。
7. **形式化层无桥接口**：在查到的 Lean 源码与审计清单中，未找到连接 `Z` 与 `K[T]` 的 transfer theorem、 Frobenius specialization theorem 或共享抽象层；同名端点只声明函数域对象。

## 4. 可吸收到 ATG 仓库的候选（按优先级，最多 3 条）

1. **特征 2 Lean 端点作为“桥前提”工件**  
   接口形态：把 [Results.lean](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/Results.lean) 的四个顶层声明与 [verification.json](https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/verification.json) 的审计清单作为外部依赖/对照模块接入；先固定 theorem signature、公理清单、版本 pin，不直接接入整数侧推论。  
   缺口：只覆盖 `char 2` 固定 `K`；奇特征、有效阈值、`|K|` 与 `n` 同步增长，以及整数侧 transfer theorem 均未找到。

2. **`binary-goldbach-chowla` 的条件性整数侧解析模块**  
   接口形态：吸收 [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla) 的 `S_f(N)=o(N)` 目标定义、GRH 依赖声明和 `#print axioms` 审计模式，作为 ATG 整数侧条件性引理的模板。  
   缺口：依赖 `New.grh` 形式化；结果是 Chowla 型密度，不是强 Goldbach 1+1；本调研未重跑其 Lean 构建。

3. **“任务包 + 回执 + 固定内核”的核验接口模式**  
   接口形态：参考 [Our Proof 回执](https://our-proof.com/goldbach/results/Q-fd248c0e360fdb8fe56e) 的题包哈希/Lean 版本/复算命令/公理清单字段，以及 [OpenGoat join.txt](https://pequalnp.com/join.txt) 的 checker digest / SHA-256 pin / 无网络本地检查流程，给 ATG 的内部 agent 产物加统一 receipt schema。  
   缺口：两者是流程模板，不构成哥德巴赫数学结果；Our Proof 平台进度为自述刻度，OpenGoat 无哥德巴赫任务；接入时需把第三方平台协议替换为 ATG 自有任务协议。

## 5. 搜索缺口与记录边界

- 本次未找到独立于 [Our Proof](https://our-proof.com/goldbach) 与已排除主控的第三个“数千 agent 攻哥德巴赫”网站；搜索结果中反复出现的是主控报道、其源码分叉、PEqualNP/OpenGoat 类比平台与二级媒体文章。
- `Min-L-in/goldbach-proofs` 的 raw README 抓取遇到 HTTP 429；其 fork 状态与 `homepage` 由 [GitHub API](https://api.github.com/repos/Min-L-in/goldbach-proofs) 确认，README 摘要来自搜索结果，未当作独立一手全文证据。
- 所有 Lean 构建数字来自项目公开 README、Zenodo API 或 `verification.json`；本调研未在本地重跑 Lean，也未逐行审计预印本 PDF。

# 多智能体/众包合作攻哥德巴赫生态：三报告整合与专家复核

日期：2026-12-18。方法：并行子智能体调研三份专题报告后，合并提交资深数论 + Lean 形式化专家（Google Gemini）复核。三份原始报告：

- [COLLAB-SITES-PROOFMESH.md](COLLAB-SITES-PROOFMESH.md)：ProofMesh / goldbach-proofs 主仓 / Comparator 生态
- [COLLAB-SITES-FUNCTIONFIELD.md](COLLAB-SITES-FUNCTIONFIELD.md)：函数域 char 2 与相关 GitHub 仓库
- [COLLAB-SITES-SWARM.md](COLLAB-SITES-SWARM.md)：各众包/任务市场平台与例外集密度桥

## 一句话结论

生态的工程基础设施（多 agent 编排、防幻觉校验、双核 Comparator、DAG 子引理拆解）已经成熟，但**二元强哥德巴赫的实质数学壁垒寸步未动**。没有任何平台证出无条件、逐点（∀n）的二元 bridge；没有任何一条路线为本仓库的核心缺口「算术输入 ⇒ `rank(ℚ化 flattenInt n) > 0`」提供现成可形式化的关键引理。

## 一、各平台 bridge 实际证明了什么

按数学强度分五类，只有极少数无条件成立且大多是平凡封装：

| 类别 | 代表 | 实际状态 |
|---|---|---|
| 形式化重言式 / 反向端点接口 | [L-goldbach-effective-arc-endpoint-bridge](https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge)、`prime-weight-extraction`、`log-correlation-iff` | 无条件已证，但只是把「有限正性 + 主弧下界 c·n + 次弧下界 −(c/2)n ⇒ 逐点正性」封装成蕴含式；最硬的次弧 [arc-minor-saving](https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving) 仍开放，且依赖已被反证的 [major-arc-asymptotic](https://www.goldbach.tech/api/task?lemma=L-goldbach-major-arc-asymptotic) |
| 有证明项但脏依赖 | `exception-four-sevenths-counting-bridge`、`exception-four-sevenths-unconditional` | API 标 `proved=true`，但 `readiness=blocked_refuted`（负能量上游已证伪），**不可引用** |
| 条件 / 平均 / 例外集 | Alpha Squared Labs `E(X) ≪ X^0.345`（[FromGRH.lean#L19](https://github.com/AlphaSquaredLabs/lean-goldbach/blob/main/FromGRH.lean#L19)）、Droll `θ>17/131`、`sthubbar/goldbach-lean`（granville2007 / bhowmikgrimmelt2026 / alsetrishao2024）、[binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla)、foolishair `hl_implies_strong_large` | 全部停在 GRH 条件、平均或「几乎全体」，未触及逐点 binary |
| 弱化结论的点态结果 | [gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean) | 全场唯一无条件 ∀n 点态且完整 Lean 形式化，但对象是**三素数**，fast mode 保留 9 个 `HeavyCertificateStub` |
| 函数域平行世界 | [OurGoldbachProofs/char2-twin-primes-goldbach](https://github.com/OurGoldbachProofs/char2-twin-primes-goldbach)、[429349613/fq-char2-superpoly-chowla](https://github.com/429349613/fq-char2-superpoly-chowla) | 固定特征 2 / 固定域、次数 n→∞；阈值非有效、不对 \|K\| 随 n 增长一致、奇特征仍开放；无整数侧转移桥 |

## 二、三处必须警惕的过度声称 / 口径问题

1. **GRH discharge 后称「unconditional」是误导**。Alpha Squared Labs 与 Droll 通过 grh-lean / riemann-hypothesis 消除显式 GRH 假设后宣称无条件。`#print axioms` 只显示三条标准公理，只能保证没有显式 `sorry` 或新增 `axiom`，**完全不能防范「陈述保真度（statement fidelity）偏差」或「未被人类数学界消化的巨型形式化代码风险」**。该 GRH 形式化虽 2026-11-21 经 Lean FRO/Mathlib 认证，但「certified in Lean, not yet understood」。
2. **跨报告口径割裂**。FUNCTIONFIELD 把 [our-proof.com/goldbach](https://our-proof.com/goldbach) 评 B 级（称其与 goldbach.tech 合并），SWARM 把 Our Proof (X-Region) 评 C 级（指其全范围 1+2 依赖 Dirichlet–GRH + 2020 个闭区间数值证书）。同一生态分支评级与定位未对齐，汇总时不可直接混用。
3. **「例外集界 → 逐 n 存在只差工程胶水」是逻辑滑坡**。SWARM 末尾推荐 `sthubbar/goldbach-lean` 时暗示只需主控补最后一步；这是原则性数学断层，见第四节。

另有未审计边界：ProofMesh [Issue #710](https://github.com/ProofMesh-org/ProofMesh/issues/710) 自述证明若干叶引理但无回执；goldbach-proofs 主仓的 Linnik K=3 与 B=C+32768 覆盖表仅见 ROADMAP 自述，缺逐条 API `run_id`。

## 三、能否给「算术输入 ⇒ rank(ℚ化 flattenInt n) > 0」提供关键引理？——明确「没有」

三重硬隔离：

1. **数学对象错位**：已核验模块处理的是 ℕ→ℝ 权函数、Finset 自卷积、Dirichlet L 函数零点、F_q[T] 多项式环；没有任何仓库涉及 `flattenInt n`、整数张量展平或 ℚ 上矩阵秩。
2. **蕴含方向错位**：最接近的 `prime-weight-extraction` 方向是「正卷积 ⇒ 素数对存在」，`log-correlation-iff` 是「log 权卷积正 ⇔ 素数对存在」；完全缺失「算术输入 ⇒ 矩阵秩正」或「素数对存在 ⇔ 矩阵秩正」的桥接定理。
3. **已知障碍未被突破**：唯一提到 ATG 语境的是 [Discussion #11250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250)，其本身是障碍分析——明确指出 `T_P` 非 `Y^{⊗n}` 幂型对象、`D_S(q)` 的对角子秩未知、定理 D 只排除某类 0/1 加法图。

## 四、例外集密度界能否推出逐点哥德巴赫？——绝对不能

哪怕把 E(X) 从 `X^{1/2+ε}` 压到 `X^0.345`、`X^{17/131}` 甚至 `(log X)^C`，逻辑上也无法推出 `E(X) = 0`：

- **稀疏无穷反例不可排除**：[L-goldbach-sparse-infinite-obstruction](https://www.goldbach.tech/api/task?lemma=L-goldbach-sparse-infinite-obstruction) 表明平方根乃至任意正幂次量级的例外集完全可以包含无穷多个偶数。只要存在一个稀疏无穷序列没有素数对表示，逐点哥德巴赫即为假。
- **L² 均值界到 L∞ 逐点界的壁垒**：几乎所有例外集界都依赖次弧二阶矩 / 能量不等式（Parseval 型平均估计），只能控制「出现负偏差的偶数总数」，无法排除某个孤立偶数恰好在次弧发生相长干涉（尖峰）导致单点失守。
- **与有限验算无法拼接**：要使「有限验算 B ≤ N」+「解析界」推出全局逐点成立，解析侧必须给出 `E(X) = o(1)`（例外数量最终为有限常数且显式上界 B），或直接给出对所有 n > B 成立的逐点下界。把 `E(X) ≪ X^θ` 和有限验算表拼在一起逻辑无效。

这印证了本仓库 §6.39 `ExceptionalRank.lean` 的诚实边界：`densityZeroHyp` 只给「几乎所有偶数秩正」，到全称的缺口是**原则性数学断层**，非工程胶水。

## 五、最值得吸收的三个接口 + 最大风险

1. **gersh/ternary-goldbach-lean 的信任边界工程**：全场唯一 ∀n 点态完整形式化，其 source rebuild + satisfiability + fresh `#print axioms` 三道工序、把有限计算证书显式隔离成 LeanCompCert receipts 的结构，可直接作为 ATG 的形式化工程规范。
2. **prime-weight-extraction / log-correlation-iff**：无条件、imports=[]、readiness=ready 的纯净 Prop 接口。作为将来若能把「秩正」转成「加权自卷积正」时的标准出口契约（target statement template）。
3. **Palomar Comparator 双核协议 / Prove2Me proof-sketches**：Challenge.lean / Solution.lean / comparator.json 严格分离陈述与证明，防多 agent 协作中「偷改命题」「空洞前提」「残陈述」；Prove2Me 的 Property 1 子引理分解机制适合编排内部并行攻关。

**最大风险 = 双重虚假繁荣**：

- 技术层：只看 `#print axioms` 和 `lake build exit 0`，极易把依赖 `blocked_refuted` 的脏定理，或把陈述保真度未经人类数学家审计的巨型前置假设（如未消化的 grh-lean）当成「无条件已证基石」引入仓库，导致整个上游证明树瞬间报废。
- 语义层：把「例外集界」「条件 1+2」「函数域 char 2」「前提未闭合的条件蕴含桥」包装成「逼近逐点二元哥德巴赫」，制造错误的进度幻觉，浪费算力在永远无法闭合到逐点 ∀n 的密度支线上。

## 六、对本仓库的落地决策

- 保持现有边界：`ForwardReduction.ForwardInput.bridge` 显式假设入口、`ExceptionalRank.densityZeroHyp` 密度假设、`ChenP2Rank.chen_rank_gap_exact` 缺口定位——三者都不把开放假设伪装成已证定理。
- 引入外部定理前逐一查 `readiness`：`blocked_refuted` 一律拒收；`proved=true ∧ ready` 只作「陈述模板/工程规范」参考，不作无假设基石。
- ATG 主线继续沿「刚性结构 + 显式假设 + 诚实缺口定位」推进，不横向铺同类变体。
- 可吸收的工程规范：finite certificate → receipts 隔离、双核 Comparator、子引理 DAG 编排（写入后续 CI/审计设计，不改理论链）。

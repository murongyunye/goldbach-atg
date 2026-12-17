# 哥德巴赫桥接前提来源调研（BRIDGE-PREREQUISITES-SWARM）

调研目标：在知乎/GitHub/研究台一手来源里，找出「外部算术或解析输入 ⇒ 素数对存在」的具体引理、路线和 Lean 落地，优先关注与算术张量几何（ATG）/ flattening 秩直接相关的论述，用于补缺口

```lean
ForwardInput.bridge : input → 0 < rank (ℚ化 (flattenInt n))
```

其中 `rank (ℚ化 (flattenInt n)) > 0` 在研究台语境中等价于 `goldbachCount n > 0`。本文件按「已形式化可核验 / 稿纸声称未核验 / 公开未决」分档，并标出与目标桥的形状最接近者。

---

## 0. 最关键结论

1. **最接近目标桥的一手引理已经存在并已 Lean 核验**：`L-goldbach-effective-arc-endpoint-bridge`。它把「截至 B 的有限正性 + B 以上主弧实部下界 `c·n` + B 以上次弧实部下界 `−(c/2)·n`」推出「每个偶数 n≥4 的素数对数权卷积严格为正」。这正是「外部解析输入 ⇒ 目标正性」的现成形式化骨架。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge>，文件 `lean/Conjectures/Goldbach/EffectiveArcEndpointBridge.lean`。
2. **研究台里最强的逐点次弧目标仍是开放的**：`L-goldbach-binary-pointwise-positivity`（即 `goldbachCount n > 0` 的终点）`proved:false`、`claims_closed:true`、`readiness:blocked_refuted`；`L-goldbach-arc-minor-saving`（∀ε>0，充分大偶数次弧有符号贡献 ≥ −εn）仍未证。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-pointwise-positivity>、<https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving>。
3. **主弧渐近主项路线已被内部证伪，主弧正下界仍在**：`L-goldbach-major-arc-asymptotic`（`Re(major n)=𝔖(n)n+o(n)`）`refutation.status:"verified"`；但较弱的 `L-goldbach-arc-major-floor`（∃c,N，∀偶 n≥N，c n≤Re(major n)）已证。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-major-arc-asymptotic>、<https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-major-floor>。
4. **函数域方向有真正的无条件形式化突破，但只在特征 2**：`char2-twin-primes-goldbach` 在 Lean 4.36 中形式化了 F_q[T]（q=2^a）上固定非零 h 的孪生素数/等次与不等次 Goldbach Hardy–Littlewood 渐近，并给出 `strong_goldbach_f2t` 存在性签名；依赖 Weil/Kloosterman RH、Frobenius 纤维匹配等函数域结构，阈值为定性非有效。URL：<https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md>。这条线没有给出 Z 上的转移桥。
5. **OpenAI 的《Arithmetic tensor geometry》没有讨论 Goldbach、素数对或 `flattenInt` 秩桥**；全文 grep 无 `Goldbach`，`prime` 只出现在「固定素数 2 的整除误差」语境。相反它给出一个警示：所有二分割 flattening 秩相同的两个张量仍可有发散的谱成本差，因此「某个 cut 的秩正性」本身不是 ATG 认可的不变量。URL：<https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex>。

---

## 1. 可达性与一手来源状态

- 研究台可读主入口：<https://www.movan.tech/goldbach/>（goldbach.tech/goldbach.tech 镜像/新域名）。首页自述为「数千Agent合作攀登证明强哥德巴赫猜想」，给出仓库 `https://github.com/CGandGameEngineLearner/goldbach-proofs` 与 CLI `https://github.com/Goldbach-Proofs/goldbach-proofs-cli`。
- 知乎问题页 `https://www.zhihu.com/question/2108591052059665116` 返回 HTTP 403；知乎专栏 `https://zhuanlan.zhihu.com/p/2115910517739082842`、`https://zhuanlan.zhihu.com/p/2114148611290408143`、`https://zhuanlan.zhihu.com/p/2113286601384247918` 返回 HTTP 403；`https://zhuanlan.zhihu.com/p/2113727668982133418` 连接重置。以下涉及这些页面的内容均以搜索片段/研究台转述标注，不把它们当作已读取的一手正文。
- 知乎项目页 <https://www.zhihu.com/project/detail/210995> 返回 HTTP 200 但正文为「加载中…」，搜索片段可读：项目描述明确是「集结数千个 AI Agent，并行攻关强哥德巴赫猜想」，分工由「数学研究者负责指定研究路线和拆解子命题证明任务」，每条引理由 GitHub Actions 跑 Lean 4 核验。
- 任务 API 是研究台最可靠的一手证据：`https://www.goldbach.tech/api/task?lemma=<LEmmaID>` 返回 `proved/refuted/readiness/statement/brief/source/file/imports/dependents`，可直接引用。

---

## 2. 已形式化可核验（API 显示 `proved:true` 或仓库 README 明示 Lean 构建通过）

### 2.1 `L-goldbach-effective-arc-endpoint-bridge`：目标桥的现成骨架

URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge>  
源文件：`lean/Conjectures/Goldbach/EffectiveArcEndpointBridge.lean`  
状态：`proved:true`，`resolved:true`，无 refutation，`accepted:1`。

精确陈述（API 原文压缩）：

```lean
let w k := if Nat.Prime k then Real.log (k : ℝ) else 0
let E x := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
let S n t := ∑ k ∈ range (n+1), (w k : ℂ) * E ((k : ℝ) * t)
let Q n := (Nat.log 2 (n+2))^2
let arcs n := {t | ∃ q a, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧
                     |t - a/q| ≤ (Q n)/(q*n)}
let f n t := (S n t)^2 * E (-(n : ℝ) * t)
let major n := ∫ t in [0,1], (arcs n).indicator (f n) t
let minor n := ∫ t in [0,1], (arcs n)ᶜ.indicator (f n) t

∀ B c, 4 ≤ B → 0 < c →
  (∀ n, 4 ≤ n ∧ n ≤ B ∧ Even n → 0 < ∑ p≤n, w p * w (n-p)) →
  (∀ n, B < n ∧ Even n → c*n ≤ (major n).re) →
  (∀ n, B < n ∧ Even n → -(c/2)*n ≤ (minor n).re) →
  ∀ n, 4 ≤ n ∧ Even n → 0 < ∑ p≤n, w p * w (n-p)
```

数学内容： Fourier 正交性给 `major n + minor n = ∑_p w(p)w(n-p)`；两条带符号下界相加至少 `c n / 2 > 0`；端点 `B` 由有限验证覆盖。

对 `ForwardInput.bridge` 的直接意义：
- 若把 `input` 定义为「存在 B,c，使有限正性至 B 且 B 以上两条弧下界成立」，则 `input → goldbachCount n > 0` 已形式化完成。
- API 文件里没有 `flattenInt`、`ℚ化` 或 `rank`；要把桥写成 `0 < rank (ℚ化 (flattenInt n))`，还需另接一条已核验等价：`0 < ∑ w(p)w(n-p) ↔ 0 < rank (ℚ化 (flattenInt n))`。研究台已形式化的等价链是 `PrimeWeightExtraction.lean`、`LogCorrelationIff.lean`、`CircleCoefficient.lean`（见 ROADMAP：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md>），但未见 flattening 秩版本。

### 2.2 `L-goldbach-arc-major-floor`：已证的真实主弧输入

URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-major-floor>  
文件：`lean/Conjectures/Goldbach/ArcMajorFloor.lean`。

```lean
∃ c N, 0 < c ∧ ∀ n ≥ N, Even n → c*(n : ℝ) ≤ (major n).re
```

 brief 指明来自有理中心模型、局部乘积下界和积分误差预算，对 n 一致；source 为 <https://arxiv.org/abs/2607.27282>。这是被排除的「有限奇异级数主项正性」的可证替代：不给 `𝔖(n)n+o(n)`，只给统一线性正下界。

### 2.3 `L-goldbach-adaptive-minor-negative-tail`：逐目标可选弧宽，留 4/7 例外集

URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-adaptive-minor-negative-tail>  
文件：`lean/Conjectures/Goldbach/AdaptiveMinorNegativeTail.lean`。

已证陈述给出：对 X 足够大，存在例外集 `D`，`|D| ≤ C X^(4/7)`，对每个偶 `n∈[X,2X]\D` 存在每个既约分数的弧宽缩放 `r(q,a)∈[1/2,2]`，使

```lean
-(3/4) * n ≤ T n r
```

其中 `T` 是补弧带符号积分实部。与同一 profile 的主弧下界合并，可得表示量 ≥ `n/4`。这补上「多数目标」而非「每个目标」；其 `dependents` 含 `L-goldbach-binary-pointwise-positivity`，说明从 4/7 例外集到逐点仍缺关键一步。

### 2.4 `L-goldbach-exception-four-sevenths-counting-bridge`：形式化桥，但前提已被证伪

URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-counting-bridge>（等价镜像 <https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-counting-bridge>）  
文件：`lean/Conjectures/Goldbach/ExceptionFourSeventhsCountingBridge.lean`。

已证蕴含：

```lean
(∃ c N, 0<c ∧ ∀ n≥N, Even n → c*n ≤ (major n).re) →
(∀ ε>0, ∃ C N, ∀ X≥N,
  ∑_{n∈[X,2X], Even n} (max 0 (-minor n))^2 ≤ C*X^(18/7+ε)) →
∀ ε>0, ∃ C N, ∀ X≥N,
  |{n∈[X,2X] : bad n}| ≤ C*X^(4/7+ε)
```

机制：每个例外 `bad n` 的全积分为 0，负次弧贡献至少 `c n`；平方预算除以 `c² n²` 得例外计数指数 `4/7+ε`。但依赖的 `L-goldbach-exception-four-sevenths-negative-energy` 已被 `refuted:true` 且有 10 条 refuted cuts；该桥应标为「形式化蕴含已核验，前提未成立」。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-negative-energy>。

### 2.5 `L-goldbach-binary-chowla-liouville` / `moebius`：强抵消已证，存在性未推出

URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-chowla-liouville>  
文件：`lean/Conjectures/Goldbach/BinaryChowlaLiouville.lean`。

已证：∀ε∈(0,1)，充分大偶 H，

```lean
|∑_{0<n<H} λ(n) λ(H-n)| ≤ C_ε * H / (log H)^(1-ε)
```

Möbius 版同样已证。源仓库 <https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md> 给出 Lean 4 构建 19,888 jobs，`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`；依赖随附的 Dirichlet GRH 定理 `New.grh`，原「无零点半平面」前提已被删去。关键判断：这些是 Liouville/Möbius 二元相关抵消，API 明确 `dependents` 指向仍未证的 `L-goldbach-binary-pointwise-positivity`；它们不是 `ΛΛ` 正性，也不给素数对存在。

### 2.6 `L-goldbach-type2-fixed-target-reciprocal-error` 与 BMOR ψ 输入

- `L-goldbach-type2-fixed-target-reciprocal-error`：已证 ∀n≥64，deep (2,2) minor 积分近似为大素数对加权逆元和减宽弧，误差 ≤ `K n^(125/128)`；文件 `lean/Conjectures/Goldbach/Type2FixedTargetReciprocalError.lean`。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-type2-fixed-target-reciprocal-error>。剩余 `o(n)` 对每个固定目标仍是公开缺口。
- `L-goldbach-fixed-ap-bmor-psi`：已证 ∀3≤q≤105, (a,q)=1, n≥8e9，

  ```lean
  |∑_{k≤n, k≡a mod q} Λ(k) − n/φ(q)| ≤ n/(840 log n)
  ```

  源 <https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf>，文件 `lean/Conjectures/Goldbach/FixedApBmorPsi.lean`。URL：<https://www.goldbach.tech/api/task?lemma=L-goldbach-fixed-ap-bmor-psi>。它们是可 plugged 的解析输入，但 API 未把它们接成逐点存在性。

### 2.7 特征 2 函数域 Goldbach：无条件 Lean，带 Frobenius 输入

URL：<https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md>

仓库为 `429349613/fq-char2-superpoly-chowla` v1.0.0（Lean 验证提交 `a304790`）的最小传递抽取。对每个固定特征二有限域 `K=F_q (q=2^a≥2)`，无条件 Lean 4.36 形式化：
- 容许非零移位 h 上孪生素数/等次 Goldbach Hardy–Littlewood 渐近；
- 不等次强二元 Goldbach 渐近：计首一不可约对 `deg P=n, deg Q=n−1, P+Q=H`；
- F_2[T] 的存在性签名 `strong_goldbach_f2t`。

证明部件：Gevrey-G² 半边领圈、分层 L²、倒数能量角区、Kloosterman/Weil RH、特征二 Frobenius 核纤维匹配、Stickelberger–Pellet–Berlekamp、2-adic Witt 向量模 8W、联合 Bessel 方差、四路偶阶 Brun 细缝。`Results.lean`/`Audit.lean`：19,268 tasks，0 error/warning/sorry/admit，axiom 仅三标准公理。阈值 `n_*(K)` 定性非有效；固定奇 q 与 |K| 随 n 变化仍开放。这是「外部 Frobenius 结构 ⇒ 存在性」的完整样本，但没有给出 Z 侧 Frobenius 替代物。

### 2.8 GRH 下的条件结果（已合并但未解决 1+1）

- 1+3 条件稿：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-27-one-plus-three/proof.md>。核心组合捏紧：

  ```text
  switchingBalance(N,z,y) = S(A_N,z)
    − 1/2 Σ_{z≤q<y} S(A_{N,q},z)
    − 1/2 Σ |A_{N,q²}|
    ≤ #{p prime : Ω(N−p) ≤ 3}
  ```

  若 `Ω(N−p)≥4`，则 q² 项各扣 1/2 或至少两个不同 q∈[z,y) 整除。覆盖 4≤N<4e18 引用计算验证；4e18–2e23 21 段、2e23–1e84 40 段、1e84–1e600 66 段、N≥1e600 统一射线。Ray 段主下界 0.046903008529996，误差上界 0.000077046424811，净 0.046825962105185。Lean 顶层 `BuchstabSwitching.all_even_one_plus_three_of_classical` 归约到 GRH、CertifiedConstants 与 6 条经典文献前提。
- GRH + E(4e18)=0 的 1+1 例外/短区间稿：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-28-one-plus-one-grh/proof.md>。1A：`E(X)≤16√X(log X)^3`；1B：RH + E(4e18)=0 ⇒ `[X, X+8(log X)^2]` 含偶 Goldbach 数；3：每个充分大偶 N = p1+p2+Σ_{j=1}^s 2^{k_j}, 0≤s≤18；二进制桥梁 `[40, N_br(18)]`（N_br≈1.208925e24）由已知表 + 2 的幂劈分，Lean `binary_goldbach_bridge_18` 无条件证完。`lake build OnePlusOne` 7412 jobs，32 声明仅三标准公理。
- GRH+EH 下 Linnik–Goldbach K=3：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md>。`r_3(N,l(N)) ≥ (3/100) N l(N)^3`，N=p1+p2+2^{ν1}+2^{ν2}+2^{ν3}；5/5 任务合并 main（81 文件/42,789 行）。仍是 p+2+2+2，不是 p+p。

---

## 3. 稿纸声称未核验

以下条目有完整 Markdown 稿纸或部分 Lean 合并，但没有解决目标终点；按来源自述归档为「稿纸/条件性主张」：

| 条目 | 声称输入 | 声称输出 | 未闭合处 | URL |
|---|---|---|---|---|
| 1+3 GRH 稿 | GRH + 经典 Buchstab/筛法常数 | 每个偶 N≥4 = p + m, Ω(m)≤3 | 顶层仍以 GRH/文献前提为假设；独立复核请求仍在 | <https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-27-one-plus-three/proof.md> |
| 1+1 短区间 GRH 稿 | RH + E(4e18)=0 | 每 `[X,X+8 log²X]` 含 Goldbach 偶 | 依赖未证初段与 RH；非固定目标无条件 1+1 | <https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-28-one-plus-one-grh/proof.md> |
| K=3 GRH+EH 稿 | GRH + EH | p+p+2^a+2^b+2^c | 修复集大小 3，不是 0 | <https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md> |
| MiniMax M4 Fleet 报道 | 2000 并发 agent、七日 500B token、6 万分、523 题 | 阶段性成果为 Corrádi–Kátai；路线为圆法主/次弧与筛法 | 知乎页 403，仅搜索片段；未给出完整 Goldbach Lean 证明 | <https://zhuanlan.zhihu.com/p/2114148611290408143> |

Corrádi–Kátai 细节（搜索片段 + 研究台转述，知乎原文 403）：@千早爱音 / @xilin3 / @socralee / @mapmaths / New.grh 相关；`binary-goldbach-chowla` README 明确 GRH 替换了原无零点半平面前提，偶数 Liouville 由 @socralee，偶数 Möbius 由 @xilin3，全整数 Möbius 由 @saundersashley201，次弧行列式组装由 @mapmaths。URL：<https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md>。

---

## 4. 公开未决 / 已被证伪的输入

| ID | 状态 | 内容 | 一手 URL |
|---|---|---|---|
| `L-goldbach-binary-pointwise-positivity` | `proved:false`, `claims_closed:true`, `readiness:blocked_refuted` | 目标本身：∀偶 n≥4，素数对数权卷积 >0 | <https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-pointwise-positivity> |
| `L-goldbach-arc-minor-saving` | `proved:false`, `challenge_only`, `readiness:blocked_refuted` | ∀ε>0 充分大偶 n：−ε n ≤ Re(minor n) | <https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving> |
| `L-goldbach-major-arc-asymptotic` | `refutation.status:"verified"` | `Re(major n)=𝔖(n)n+o(n)` 被证伪；只有较弱 major floor 存活 | <https://www.goldbach.tech/api/task?lemma=L-goldbach-major-arc-asymptotic> |
| `L-goldbach-exception-four-sevenths-negative-energy` | `proved:false`, `refuted:true` | `Σ (max 0 (−minor n))² ≤ C X^(18/7+ε)` 被证伪 | <https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-negative-energy> |
| `Frontier deep fourth moment` | 已被红队反驳退出派发 | 绝对四次矩路线有反例；ROADMAP 列 `frontier-deep-fourth-moment-refutation` | <https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md> |

独立攻击档案 `Kuberwastaken/goldbach/ATTACK.md`（社区综合，非研究台正式引理）把核心缺口命名为 L1–L4：

- L1（signed minor-arc estimate）：`|∫_m S(α)^2 e(−Nα) dα| = o(N)`，其中 `S(α)=Σ_{n≤N} Λ(n)e(nα)`，平凡界 `N log N`；整个二元问题差一个 `log^{1+ε}` 的抵消。
- L2（fixed-shift Chowla / ΛΛ 相关）：固定偶 h 的 `Σ λ(n)λ(n+h)=o(x)` 或 Λ 版下界；log 平均版是 Tao 定理，去平均与 λ→Λ 正是 parity 阻塞。
- L3（additive point 的双线性估计）：`Σ_{mk≤N,m∼M} α_m β_k Λ(N−mk)` 加上 Friedlander–Iwaniec 条件 (b) 型 μ 相关估计；当前自动形态技术仅在 well-factorable 权重与上界形式推进。
- L4（Heath-Brown 恒等式固定移位补全）：所有非 z-rough 块已知，死亡点是 z-rough balanced blocks。
- L5（phase non-conspiracy）：Hardy–Littlewood Conjecture-A 误差 `O(N^{1/2+ε})` 是随机相位预测；弱于 L1 的表达尚未知。

URL：<https://raw.githubusercontent.com/Kuberwastaken/goldbach/main/ATTACK.md>。该档案同时指出「主项正性、绝对值次弧、零密度/转移假设」三类输入已有执行器（Liouville re-weighting、Parseval floor、zero-density-slack），与本次被排除的弱假设一致。

Siegel 零面：ATTACK.md §2.1 引 Pintz 显式公式，指出偶特征 Siegel 零会把 q 倍数上的 Goldbach 计数推到正好 `2×` 主项，奇特征 Siegel 零会让 leading coefficient 精确为 0；任何完整证明需清除这些零或给出在其窗口内存活的计数下界。此条为社区综合，未作为 Lean 引理落地。

---

## 5. 与「算术张量几何 / flattening 秩」直接相关的证据

一手来源：<https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex>（README：<https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md>，GitHub 树：<https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026>）。

全文 grep 结果：`Goldbach` 0 次；`prime` 3 次，均为「fixed prime」/整除误差语境；`Riemann`、`abc`、`Schanuel` 在该 ATG 主文中 0 次。`README` 只列 LaTeX 源与 PDF 构建命令，目录未见 Lean 文件；GitHub API 目录列举因限流返回 403，HTML 树与 README 一致。

直接相关的定理/定义：

1. **Theorem 1.1 / Planar spectral functionals and the two-error bound**（`thm:geometric-cost`）：存在相容复谱泛函 `H`，使对任意非空点集 `I` 与对角 wire `D_I(d)`，

   ```tex
   H(D_I(d)) = Δ(I) log₂ d
   ```

   其中 `Δ(I)` 是点集凸包半周长；二进制 wire 的 `Δ` 等于两点距离。对分解 `Y=Z+G+L`，`Z∈2^{-b}ℤ`、`G∈2^qℤ`、小 Frobenius 误差 `L`，有

   ```tex
   (1−α−β)(𝒫(Y)−𝒫(Z)) ≤ (α+β) diam(S) log D_Y + Δ(S) log 3
   ```

   `α=log(1+3‖L‖_F/‖Y‖_F)`，`β=b/(b+q)`。
2. **Theorem「Rank under a norm error and a divisible error」**（`thm:robust-cut-rank`）：对 product of shared indices `Y=Z+G+E`，`Z∈2^{-b}ℤ`、`G∈2^qℤ`、`‖E‖_F≤ε‖Y‖_F`，任一 cut 上 `Y` 的 flattening 秩为 `r`，则 `Z` 的 flattening 秩 `R` 满足

   ```tex
   R ≥ (1−ε²) r · [q − log₂(1+ε/√(1−ε²))] / (q+b)
   ```

   这是目前找到的唯一同时处理「ℚ 分母 + 2^q 整除误差 + 小范数误差」的 flattening 秩稳定性定理，形状上最接近 `ℚ化 (flattenInt n)` 的秩控制。
3. **Gaussian 集成**：把二分割 flattening 秩的 log 对所有阈值做 Gaussian 平均，得到

   ```tex
   w(Y) = Σ_ν Δ(I_ν) log₂ d_ν
   ```

   即加权线长而非单一 cut rank 才是几何不变量。
4. **反例警示**：在单位等边三角形上取

   ```tex
   Y = D_{x,w,y}(d)
   U = Σ_{j=2}^d (e₁⊗e_j⊗e_j + e_j⊗e₁⊗e_j + e_j⊗e_j⊗e₁)
   ```

   两者每个非平凡 cut 的 flattening 秩都是 d（d≥3 时 U 是小 Coppersmith–Winograd 张量），但

   ```tex
   𝒫(U) ≤ log₂(d−1) + (3/2) log₂ 3,   w(Y) = (3/2) log₂ d
   ```

   间距随 d 发散。结论：用单个 `flattenInt n` 的秩正性当作外部输入，会丢掉 ATG 明确指出的相位/共享结构信息；搜索中没有一手来源把这种秩与 Goldbach 计数相连。

相关预印本 README：<https://raw.githubusercontent.com/openai/math/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/README.md>，应用方向为 periods/transcendence/Hodge filtration，全文未见 Goldbach 指向。

---

## 6. 对 `ForwardInput.bridge` 的可行补全排序

| 优先级 | input 定义 | 结论链 | 状态 | 证据 |
|---|---|---|---|---|
| A（最可执行） | `∃ B c, finitePos≤B ∧ ∀n>B even, c n ≤ Re(major n) ∧ −(c/2)n ≤ Re(minor n)` | Fourier 正交性 + 端点覆盖 ⇒ `∀n even ≥4, 0 < Σ w(p)w(n−p)` | 桥已 Lean 核验；需把该目标与 `rank(ℚ化(flattenInt n))` 接等价 | <https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge> |
| B | `∃ r profile, major floor for r ∧ tail floor T n r ≥ −(3/4)n` | 得 `[X,2X]` 中除 `X^(4/7)` 个例外外表示量 ≥ n/4 | 已核验，但逐点缺口仍在 | <https://www.goldbach.tech/api/task?lemma=L-goldbach-adaptive-minor-negative-tail> |
| C | L1 signed minor-arc estimate `|∫_m S²e(−Nα)|=o(N)` | 配主弧 floor ⇒ 逐点 Goldbach 渐近 | 公开未决；社区综合命名为 L1 | <https://raw.githubusercontent.com/Kuberwastaken/goldbach/main/ATTACK.md> |
| D | 函数域 Frobenius 独立性输入 | F_q[T] 上无条件 Hardy–Littlewood 与存在性 | 特征 2 已 Lean；Z 侧转移未给出 | <https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md> |
| E | `0 < rank (ℚ化 (flattenInt n))` 作为 input | 同义改写结论 | 属被排除的零切片型假设；未找到一手来源支持 | 本次全部搜索无命中 |

---

## 7. 一手 URL 清单

- 研究台首页：<https://www.movan.tech/goldbach/>
- ROADMAP：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/ROADMAP.md>
- Endpoint bridge：<https://www.goldbach.tech/api/task?lemma=L-goldbach-effective-arc-endpoint-bridge>
- Major floor：<https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-major-floor>
- Major asymptotic（证伪）：<https://www.goldbach.tech/api/task?lemma=L-goldbach-major-arc-asymptotic>
- Minor saving：<https://www.goldbach.tech/api/task?lemma=L-goldbach-arc-minor-saving>
- Binary pointwise positivity：<https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-pointwise-positivity>
- Adaptive minor tail：<https://www.goldbach.tech/api/task?lemma=L-goldbach-adaptive-minor-negative-tail>
- Four-sevenths counting bridge：<https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-counting-bridge>
- Four-sevenths negative energy（证伪）：<https://www.goldbach.tech/api/task?lemma=L-goldbach-exception-four-sevenths-negative-energy>
- Binary Chowla Liouville：<https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-chowla-liouville>
- Type-2 reciprocal error：<https://www.goldbach.tech/api/task?lemma=L-goldbach-type2-fixed-target-reciprocal-error>
- BMOR ψ：<https://www.goldbach.tech/api/task?lemma=L-goldbach-fixed-ap-bmor-psi>
- char2-twin-primes-goldbach：<https://raw.githubusercontent.com/OurGoldbachProofs/char2-twin-primes-goldbach/main/README.md>
- binary-goldbach-chowla：<https://raw.githubusercontent.com/Goldbach-Proofs/binary-goldbach-chowla/main/README.md>
- 1+3 GRH 稿：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-27-one-plus-three/proof.md>
- 1+1 条件稿：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-11-28-one-plus-one-grh/proof.md>
- K=3 稿：<https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/checkpoint/2026-12-07-linnik-k3-grh-eh/proof.md>
- ATTACK.md：<https://raw.githubusercontent.com/Kuberwastaken/goldbach/main/ATTACK.md>
- OpenAI ATG 主文：<https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex>
- OpenAI ATG README：<https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md>
- Adelic comparison README：<https://raw.githubusercontent.com/openai/math/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/README.md>
- 知乎项目页：<https://www.zhihu.com/project/detail/210995>
- 知乎问题页（403）：<https://www.zhihu.com/question/2108591052059665116>
- char2 报告（403）：<https://zhuanlan.zhihu.com/p/2115910517739082842>
- MiniMax 报道（403）：<https://zhuanlan.zhihu.com/p/2114148611290408143>
- 2500 引理报道（403）：<https://zhuanlan.zhihu.com/p/2113286601384247918>
- Corrádi–Kátai 报道（连接重置）：<https://zhuanlan.zhihu.com/p/2113727668982133418>

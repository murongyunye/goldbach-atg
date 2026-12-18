# ATG 与强哥德巴赫：逐点秩下界核查

核查日期：2026-12-19（北京时间）。范围：论文原文、GitHub 讨论与[上游快照 0c57535](https://github.com/fuck-tecent/goldbach-atg/commit/0c57535ec20bf9ecd4d74e85d580ff6d507cee8a)；源码静态核对，未重编译 Lean。

**结论：这些材料没有给出对每个充分大偶数的非循环正秩下界。** 最新的“无条件”指特定构造受阻，不是强哥德巴赫获证。

## 三处关键量词

1. **有条件的矩阵界。** [OpenAI 原稿](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)与 [Pengbin Feng 讲解稿 v1 §4.3](https://arxiv.org/html/2612.21913v1#S4.SS3)须区分。Feng 沿用其文献 [43] 定理 2.1 的双重行列式估计：先有正维分解 `I_r = Z + G + L`，`Z` 落在 `2^(-b)ℤ`、`G` 落在 `2^qℤ`，整数 `b≥0, q≥1`，且 `‖L‖F ≤ ε√r, 0≤ε<1`。令 `s=rank(Z+G)`、`R=rank Z`。则 `s≥(1−ε²)r`；当 `R≤s` 时，非零 s 阶子式绝对值至少 `2^(qs−(q+b)R)`。这是给定分解后的界，没有构造每个 N 的分解。
2. **全局满秩不传给指定切片。** [讨论 #11250，结果 A、C](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11250)：把和坐标按 `λ(e_s)=1/s` 收缩得到满秩 Cauchy 矩阵；按 `λ(e_s)=1[s=N]` 收缩才是目标。后者每行、每列至多一个 1，故秩恰为有序表示数。独立示例：`P={2,3,5}` 的 Cauchy 矩阵满秩 3，但 `N=6` 切片仅秩 1。取 `P={2,3,7}` 则 `N=8` 切片为零而全局收缩仍满秩；这是任意支撑集的反例，不是哥德巴赫反例。
3. **无条件的是排除结果。** [MA14.1 §5](https://github.com/fuck-tecent/goldbach-atg/blob/0c57535ec20bf9ecd4d74e85d580ff6d507cee8a/ATG.md#L4685-L4706) 与 [MA14.2 复审](https://github.com/fuck-tecent/goldbach-atg/blob/0c57535ec20bf9ecd4d74e85d580ff6d507cee8a/ATG.md#L4792-L4869)：当前 assembler 加全共轭最大值（house）时 `P≤H`，排除了该候选所需的严格增益。直接构造的 house 版本还依赖行和 `m_q=Σ_p M_qp` 不恒为零；即使非零，仍缺所选嵌入处的定量下界。全共轭最大值大不等于指定处大。[总表](https://github.com/fuck-tecent/goldbach-atg/blob/0c57535ec20bf9ecd4d74e85d580ff6d507cee8a/ATG.json#L20-L22)仍把 Goldbach 专用联合构造列为开放。

## 从反射筛到指定 ATG 切片

[吴杰的双重筛](https://arxiv.org/abs/0709.3764)计入至多两个素因子的补数，不直接给目标素数切片的秩。[Huang–Li](https://arxiv.org/abs/2005.03811)要求普通与莫比乌斯扭曲的分布假设，水平之和大于 1；这里没有采用这些假设。

依据本地 `goldbach-work/research/rough-reflected-primes.md` 的有限计数思路，在 [RoughWindowRank](../GoldbachATG/RoughWindowRank.lean) 中直接取 `n < 3p < 2n` 的对称主子块。保留素数 p 且补数 m=n−p>1 的最小素因子满足 `minFac(m)^5 > n`，记候选数 M。素数配对在该窗口内自动通过筛，故目标块的非零行恰是这些候选中补数为素数的行。若 L 是补数的 Liouville 和，T₃ 是恰有三个素因子（计重）的补数数目，则 `2 rank = M − L − 2T₃`。这是局部块，不是全矩阵。缺口是独立证明每个充分大偶数上 `L + 2T₃ < M`，不是再次假设正秩。

## 可移植的检查：先验零切片预算

由 [Feng §4.3 的格点条件](https://arxiv.org/html/2612.21913v1#S4.SS3)直接推得：若 `Z=0`，每个对角元 `L_ii=1−2^q k_i` 是奇整数，故 `‖L‖F²≥r`。因此仅为证明正秩，真正需要审查的是：**不预设素数对存在，怎样逐 N 证明误差严格小于 r（平方范数），并确保无表示时 Z 必为零？** 若 r 本身取表示数并要求 r 正，或先挑一个非零坐标再构造单位块，正性已写进前提。

另有可直接复核的接口反例：[MA10 源码第 563–672 行](https://github.com/fuck-tecent/goldbach-atg/blob/0c57535ec20bf9ecd4d74e85d580ff6d507cee8a/ma10_bridge.lean#L563-L672)给出 `rawTypeII = unitTypeII + nonUnitTypeII`，且 `N=12` 时单位部分为零、原和为 `−(log 2)²`。这推翻了把单位限制直接删掉的恒等式；它并不排除另证非单位余项渐近可控。

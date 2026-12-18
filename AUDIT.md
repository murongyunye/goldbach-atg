# 公理审计（AUDIT）

## 结论

**772 条审计声明（根模块 `GoldbachATG.lean` + 80 个子模块，共 81 个 `.lean` 文件），数值验证单列，零 `sorry`。**

```
[propext, Classical.choice, Quot.sound]
```

其中 9 条**数值验证声明**额外使用 `native_decide`：其专用公理
`GoldbachATG.goldbach_verified_upto_*.native_decide.ax_1_1` 是 Lean 对 oracle
计算的显式声明——结果是可复现的机器检验记录，**不属于理论证明链**，
与全部结构性定理分离。逐条为：

- 根模块 `GoldbachATG.lean`：`goldbach_verified_upto_2002`、`goldbach_up_to_2002`（4..2002 偶数）、`goldbachCount_twenty`（`goldbachCount 20 = 4`）；
- `BoundedCheck.lean`：`goldbach_verified_upto_20002`、`goldbach_up_to_20002`、`goldbach_even_up_to_20002`（4..20002 偶数）；
- `BoundedCheck20000.lean`：`goldbach_verified_upto_40002`、`goldbach_up_to_40002`、`goldbach_even_up_to_40002`（4..40002 偶数）。

理论证明链（其余 763 条声明）严格标准三公理。

## 可复现审计

任何人可在本仓库根目录一键复核（PowerShell 7，需先完成 `lake build GoldbachATG`）：

```pwsh
$env:DOTNET_EnableDiagnostics = "0"
.\scripts\audit.ps1
```

脚本行为：

1. 扫描根模块 `GoldbachATG.lean` 与 `GoldbachATG/` 全部模块，提取顶层 `theorem / lemma / def / instance / abbrev` 声明（`private` 声明跨模块不可见，跳过）；
2. 逐模块生成 `#print axioms` 审计文件并编译（个别模块存在同名声明，合并 import 会环境冲突，故逐模块审计）；
3. 解析输出（公理列表可能跨行），逐条核对公理 ∈ `{propext, Classical.choice, Quot.sound}`；
4. `native_decide` 声明单独归类列出；发现 `sorryAx`、未知公理或**审计覆盖不足**即 FAIL。

## 历史审计记录

| 日期 | 声明数 | 模块数 | 结果 |
|---|---|---|---|
| 2026-12-17 | 340 | 35 | PASS（发布初版全量复核；Convolution 四处小数值 `native_decide` 已改 `decide`） |
| 2026-12-17 | 391 | 38 | PASS（+CauchyPrice/SharedLabel/SingularSeries；BoundedCheck20000 六条数值声明归类） |
| 2026-12-17 | 391 | 38 | PASS（工具链升级 Lean 4.37.0-rc2 → 4.37.0 正式版 `8ace68f`；mathlib 全量重建 6640 jobs，审计脚本改自动探测 `.toolchain` 下最新正式版，避免硬编码路径失效） |
| 2026-12-17 | 435 | 39 子模块 + 根模块 | PASS（+MirrorDecomp；审计脚本纳入根模块 `GoldbachATG.lean`，native_decide 数值声明 9 条单独归类；理论证明链 426 条仅标准三公理） |
| 2026-12-17 | 442 | 40 子模块 + 根模块 | PASS（+ForwardReduction 前向归约骨架 7 条声明；native_decide 数值声明仍 9 条单独归类；理论证明链 433 条仅标准三公理） |
| 2026-12-17 | 448 | 41 子模块 + 根模块 | PASS（+WeightedBridge 加权桥 6 条声明：加权对数卷积正性 ⇒ 展平秩正性 + ForwardInput 实例 + 弧界压缩；native_decide 仍 9 条；理论证明链 439 条仅标准三公理） |
| 2026-12-17 | 455 | 42 子模块 + 根模块 | PASS（+ExceptionalSet 例外集接口 7 条声明：GRH 真正能承担的例外集上界 X^θ、非例外 ⇔ 展平秩正（无条件）、例外集全空 ⇔ 强哥德巴赫；native_decide 仍 9 条；理论证明链 446 条仅标准三公理） |
| 2026-12-17 | 464 | 43 子模块 + 根模块 | PASS（+GRHPlusSBridge GRH+S 条件桥 9 条声明：外部解析输入包 AnalyticDensityInput、StrongGoldbach/ForwardInput/格点秩下界拼接；native_decide 仍 9 条；理论证明链 455 条仅标准三公理） |
| 2026-12-17 | 494 | 46 子模块 + 根模块 | PASS（+三模块 30 条声明：OpenRegionUnbounded 开放区反例一般化 4 条、TightBudgetLink 真实秩取等+前向链接 15 条、LiuNormCondition Hypothesis S 算子范数条件具体化 7 条 + 结构/辅助；native_decide 仍 9 条；理论证明链 485 条仅标准三公理） |
| 2026-12-17 | 514 | 48 子模块 + 根模块 | PASS（+两模块 20 条声明：ExceptionalRank 密度版秩 ≥1 6 条、ChenP2Rank P₂ 展平秩与缺口精确定位 14 条；native_decide 仍 9 条；理论证明链 505 条仅标准三公理） |
| 2026-12-18 | 525 | 51 子模块 + 根模块 | PASS（+三模块 11 条声明：OuterTensorSlice 外积行列归属 1 条、SupportWeightShift 支撑权秩阈值平移 1 条、SignMatrixBarrier 符号矩阵单调障碍 9 条；Discussion #11360 gist 独立重证；native_decide 仍 9 条；理论证明链 516 条仅标准三公理） |
| 2026-12-18 | 536 | 52 子模块 + 根模块 | PASS（+SignDetection 可判定符号检测准则 11 条声明：沿纯因子轨道逐点和公式、white 轨道行相消判据、区分 ⟺ 非单调见证、`signSum` 可计算区分器与全实数可达性；承接 SignMatrixBarrier 把 price 障碍推进为可判定条件；native_decide 仍 9 条；理论证明链 527 条仅标准三公理） |
| 2026-12-18 | 544 | 53 子模块 + 根模块 | PASS（+RowScaleCriterion 秩盲性维度推广 8 条声明：`BoardRes` 矩阵化 = 左乘对角纯行因子，`rank_row_scale_eq`/`rank_row_scale_le` 证秩在符号缩放轨道恒定（适用于真实展平）、white/stripe 任意维度同秩、一般棋盘加权和相消判据；native_decide 仍 9 条；理论证明链 535 条仅标准三公理） |
| 2026-12-18 | 549 | 54 子模块 + 根模块 | PASS（+FlattenRowSign 秩盲性特化到真实展平 5 条声明：`flattenQ`（ℚ 化展平）、`rank_flatten_row_scale_eq`（任意非零行因子作用于展平后秩仍 = `goldbachCount n`）、`primeSignFlip`（素数行取 −1、其余 +1）与 `rank_prime_sign_flip_eq`（符号取反但秩与计数不变）——「秩看不到带符号结构」的具体展平实例；native_decide 仍 9 条；理论证明链 540 条仅标准三公理） |
| 2026-12-18 | 572 | 55 子模块 + 根模块 | PASS（+GlobalChenRank 全局 1+2 拼接与 1+a 谱系 23 条声明：`GlobalChenTheorem`（无阈值全局 1+2）、`global_of_eventual_and_finite` 拼接内核、`globalChen_of_*`/`chen_of_globalChen`、`strongGoldbach_of_eventual_and_finite`、`rank_chenFlatten_pos_of_globalChen`、`globalChen_gap_at`；`IsOnePlusAlphaSum k d n` 统一 1+2/1+1.9/1+1.75/1+1.894，`onePlusAlpha_witness_branch`、`onePlusAlpha_gap_exact`（缺口不随 a 收窄）、`onePlusOnePoint75_gap_exact`；外部结果作显式 Prop 假设，native_decide 仍 9 条；理论证明链 563 条仅标准三公理） |
| 2026-12-18 | 584 | 56 子模块 + 根模块 | PASS（+FrobeniusProjection Feng §4.3 投影分解恒等式 12 条声明：`frobenius_projection_decomposition`（`∑∑(1−B)²=(r−B.rank)+∑∑(P−B)²`，r−rank 个自由参数逼近单位矩阵的最优残差下界）、逐行勾股 `row_pythagorean_identity`、正交补能量 `orthogonal_complement_energy`（首项 = r − rank B）、`rowVec`/`matrixRowSpace`/`rowSpaceOrthogonalProjection` 行空间投影设施；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 575 条仅标准三公理） |
| 2026-12-18 | 591 | 57 子模块 + 根模块 | PASS（+ProjectionDetUpper Feng §4.3 step 3 投影路径 det 上界 7 条声明：`rowSpaceOrthogonalProjection_frobenius_sq`（`‖P‖²_F = rank B`）、能量到残差步 `proj_det_upper_of_frobenius`（`‖1−B‖²_F≤ε²r ∧ 0≤ε≤1 ⇒ ‖P−B‖²_F≤ε²·rank B`，复用 FrobeniusProjection 分解 + `(1−ε²)(r−s)≥0`）、Frobenius 三角 `frobenius_sq_le_of_proj_residual`（`‖B‖²_F≤(1+ε)²s`）、子块单调 `submatrix_frobenius_sq_le`、主 det 平方界 `proj_det_sq_le_of_frobenius`（`det²≤(1+ε)^(2s)`）与开方版 `proj_abs_det_le_of_frobenius`（`|det|≤(1+ε)^s`，达 Feng step 3 所需强度）、互补区间反向事实 `frobenius_energy_le_of_proj_residual_of_one_le`；走 Frobenius/AM–GM 路径复用 `det_sq_le_pow_sum_sq_div_card`，纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 582 条仅标准三公理） |
| 2026-12-18 | 594 | 58 子模块 + 根模块 | PASS（+NonzeroErrorTight 闭合「开放前沿 2」3 条声明：`nonzero_error_tight_instance` 在 n=4 处构造 `Ki ≠ 0`、`R=0 < goldbachCount 4=1` 的显式格点实例，取 T={2} 把唯一 Goldbach 行从格点侧转到误差侧，`Zi=genZi 4 T=0`（实秩 0）、`Ki=genKi 4 T`（实秩 1，非零点 (2,2)=1）、`A=genA 4 T=flattenInt` 实化（贴近误差 0），由误差预算夹出 `goldbachCount 4=1`，从而 `rank Zi + rank Ki = goldbachCount 4` 成立——把此前仅为猜想的紧性 `R+K=r` 在 Ki≠0 情形变成可机检定理；`nonzero_error_row4`、`nonzero_error_t4` 为实例设施；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 585 条仅标准三公理） |
| 2026-12-18 | 613 | 59 子模块 + 根模块 | PASS（+ThreeSiteBoundary ATG 三站点适用边界 19 条声明：`flatten_ab`/`flatten_ac`/`flatten_bc` 三种 site-vs-rest 展平、`tensorY`（偶校验 4 支撑点）与 `tensorU`（+`(0,0,1)` 共 5 点）、`priceProxy`（支撑基数离散价格代理）、`rank_eq_two_of_det_ne_zero`（二阶非奇异子式 ⇒ rank=2，用 `rank_le_card_height`+`rank_of_det_ne_zero`+`rank_submatrix_le_of_finite_width`）、六个 flattening 秩精确 =2、`tensorY_price_proxy=4`/`tensorU_price_proxy=5`（kernel `decide`，无 native_decide）、主定理 `flatten_rank_blind_to_price`（三 flattening 秩相等但价格代理 4<5）——形式化 Feng §4.4 警示：≥3 站点时 flattening 秩检验漏掉 price 差；本地哥德巴赫 2 站点不受影响；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 604 条仅标准三公理） |
| 2026-12-18 | 619 | 60 子模块 + 根模块 | PASS（+TightGeneralN 一般 n 紧实例 6 条声明：承接 NonzeroErrorTight 从 n=4 推广到任意偶数，正性前提 `hg : 0 < goldbachCount n` 下全切分取 `T = goldbachRowSet n`，`tight_rank_genKi_rowSet` 把 Goldbach 行识别为镜像置换矩阵（`mulVec` 满射 ⇒ 满秩，rank = `goldbachCount n`）、`tight_genZi_rowSet_zero` 全切分相消、主定理 `tight_instance_of_goldbachCount_pos` 给 `Ki≠0 ∧ R=0<goldbachCount n ∧ rank(Ziℝ)+rank(Kiℝ)=goldbachCount n ∧ ‖A−flatten‖²<1`；正性是显式前提而非证明的定理；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 610 条仅标准三公理） |
| 2026-12-18 | 624 | 61 子模块 + 根模块 | PASS（+FengConstant 从能量预算导出 Feng §4.3 精确常数 5 条声明：`sum_sq_add_le_sqrt`（有限和平方 C–S 三角）、`one_matrix_frobenius_sq`（`‖1‖²_F=s`）、`frobenius_sq_le_of_error_budget`（`‖1−B‖²_F≤ε²s ⇒ ‖B‖²_F≤(1+ε)²s`，Cauchy–Schwarz/Minkowski 把 KernelBound 误差预算转成 RankBound 能量天花板）、`logb_frobenius_gain`（`log₂((1+ε)²s/s)/2=log₂(1+ε)`）、主定理 `goldbachCount_feng_exact` 把 `RefineBound` 抽象增益 `q−log₂(C/s)/2` 特化为 Feng 精确 `q−log₂(1+ε)`——调用方只给标量界 `log₂(1+ε)≤q`，`C=(1+ε)²(n+1)` 及其正性由能量预算推出；继承 RankBound 可逆/格点/指数前提（诚实边界）；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 615 条仅标准三公理） |
| 2026-12-18 | 628 | 62 子模块 + 根模块 | PASS（+SubspaceDet 子空间行列式步 4 条声明：闭合 `RefineBound` 记录的「B 奇异时把 det 下界限制到 rank B 维子空间」缺口——`exists_rank_submatrix_det_ne_zero`（通用域：任意秩 d 矩阵存在 d×d 行/列分别注入的非奇异子矩阵；principal minor 对一般矩阵为假，两次 `exists_linearIndependent'` 选行/列基）、`submatrix_frobenius_le`（注入子矩阵能量单调）、核心 `rank_lower_bound_of_subspace`（非奇异子矩阵继承 dyadic 格点分解 + 格点秩 ≤ R + Frobenius ≤ C ⇒ `2qd ≤ 2(q+b)R + d·log₂(C/d)`）、`rank_lower_bound_of_singular_grid`（自动取 d=B.rank，B 不必可逆）；**去掉 hexpo**：整除下界原始形式 `2^{(q+b)(d−R)}≤2^{bd}|det|` 取 log 后 2bd 自动抵消，比 RankBound 原版更强；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 619 条仅标准三公理） |
| 2026-12-18 | 630 | 63 子模块 + 根模块 | PASS（+SingularFeng Feng §4.3 完整精化比 2 条声明：把 SubspaceDet 的奇异行列式下界、KernelBound 的能量核空间步 `(1−ε²)(n+1)≤rank B`、FengConstant 的 Frobenius 上界 `C=(1+ε)²(n+1)`、RefineBound 的 log 重排/精化比拼接为 `(1−ε²)·goldbachCount n·(q−log₂(C/rank B)/2)/(q+b) ≤ R`，**同时去掉 hdet（B 可逆）与 hexpo**；`goldbachCount_feng_singular_full_rank` 在 `rank B=n+1` 时退化到 Feng 精确 `q−log₂(1+ε)`，前提严格弱于 FengConstant（不需 det≠0、不需 hexpo）；诚实边界：仍需能量预算、`rank B>0`、`R≤rank B`、`q+b>0`、增益非负，非无条件证明；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 621 条仅标准三公理） |
| 2026-12-18 | 632 | 64 子模块 + 根模块 | PASS（+FengRankPos 去掉 SingularFeng 的 `rank B>0` 前提 2 条声明：`rank_pos_of_energy_budget_lt_one` 从能量预算 `‖1−B‖²_F≤ε²(n+1)` 与 `0≤ε<1` 经 KernelBound 核空间步自动推出 `0<rank B`（核步下界 `(1−ε²)(n+1)>0` 传递正性）；主定理 `goldbachCount_feng_singular_no_hd` 完全去掉 `hd` 前提——`ε<1` 时由 §1 推 rank B>0 后接 SingularFeng，`ε≥1` 时 `(1−ε²)≤0` 使左端非正而 `R≥0` 平凡成立；调用方只需能量预算、`R≤rank B`、`q+b>0`、增益非负，仍是条件精化非无条件正性证明；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 623 条仅标准三公理） |
| 2026-12-18 | 639 | 65 子模块 + 根模块 | PASS（+HadamardDetBound 经典 Hadamard 行列式不等式 7 条声明：行向量族视为欧氏空间向量，`euc_norm_sq_eq_sum_sq`（‖x‖²=坐标平方和）、`euc_inner_basis_left/right`（内积=坐标）、`det_euc_std_basis`（标准正交基下行向量族 det=矩阵 det）、`abs_det_orthonormal_change`（两正交基变换 det 绝对值=1，正交矩阵 M·Mᵀ=1 取 det）、`abs_det_le_prod_row_norm`（Gram-Schmidt 正交规范基 det 恒等式 + det 基变换 + Cauchy-Schwarz ⇒ |det A|≤∏‖行ᵢ‖）、主定理 `abs_det_sq_le_prod_row_sum_sq`（det²≤∏∑Aᵢⱼ²，严强于 DetUpper 的 AM–GM 版）；诚实边界：det 上界工具链加强，不触碰 ForwardInput.bridge、不提供正性；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 630 条仅标准三公理） |
| 2026-12-18 | 643 | 66 子模块 + 根模块 | PASS（+HadamardEnergy 两条 det 工具链关系 4 条声明：把 §6.55 Hadamard 逐行界与 §6.48 DetUpper AM–GM 全局界链接，形式化此前只是文档声称的「严格更强」——`prod_row_sum_sq_le_pow_sum_sq_div_card`（逐行平方和之积 ≤ (总能量/n)^n，把 AM–GM 作用到行能量族，等号当且仅当各行能量相等）、`det_sq_le_amgm_via_hadamard`（det²≤∏行能量≤(总能量/n)^n，给出 AM–GM det 界的第二证明）、`det_sq_le_prod_of_row_energy`（逐行预算 cᵢ ⇒ det²≤∏cᵢ）、`prod_row_energy_le_pow_of_sum_le`（逐行预算和≤C ⇒ ∏cᵢ≤(C/n)^n，n=0 时两边为 1）；诚实边界：det 工具链内部关系定理，不触碰 ForwardInput.bridge、不提供正性；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 634 条仅标准三公理） |
| 2026-12-19 | 667 | 69 子模块 + 根模块 | PASS（+KroneckerBlock Step 1 多指标 Kronecker 推广 4 条声明：`kronecker_frobenius_sq`（Kronecker 元素平方和乘法性，一般有限类型纯求和恒等）、`kron_submatrix_constRow_eq_one`（两 diagMat 张量积常值子块 = `I_{d₁·d₂}`）、`kron_submatrix_constRow_rank`（子块秩 = `d₁·d₂`）、`kron_frobenius_sq_eq_prod`（‖diagMat⊗diagMat‖²_F = `d₁·d₂` = 子块秩）；双指标、纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 633 条仅标准三公理） |
| 2026-12-19 | 663 | 68 子模块 + 根模块 | PASS（+TensorBlockIso 任务书 B Step 1 单位块结构 6 条声明：`constRow_injective`（常值行注入单射，仅 Classical.choice）、`diagMat_submatrix_constRow_eq_one`（删全零行列后 `diagMat` 常值子块 = `I_d`，不同块互不重叠由 `δ_{jk}`）、`diagMat_submatrix_constRow_rank`（子块秩 = `d = r`）、`diagMat_entry_sq_eq_self` + `diagMat_frobenius_sq`（`‖diagMat‖_F² = d`，恰 `d` 个 1，Step 2 归一化系数）、`diagMat_subblock_of_decomposition`（`diagMat=Z+G+E ⇒ Z₀+G₀=I_d−E₀`，受扰动子块提取）；把 Part B Step 1 从 PARTIAL 提到 DONE（单指标形态），纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 654 条仅标准三公理） |
| 2026-12-18 | 657 | 67 子模块 + 根模块 | PASS（+UnitRestriction 从参考仓 MA10 借鉴的单位限制接口 14 条声明：`unitRestrictedSum` / `nonUnitSum` 定义（互斥谓词划分求和）、`raw_eq_unit_add_nonUnit`（原始和=单位限制和+非单位和，恒真）、`unitRestrictedSum_eq_zero`、`raw_eq_unit_iff_nonUnit_eq_zero`；`N=12` 逐点反例 `typeIIPairsPure 1 12={(2,2)}`、`reflectedUnit`（N−mn 与 N 互素，附 Decidable）、`not_reflectedUnit_12`（¬Coprime 8 12，零公理），得 `unitRestrictedSum_twelve_zero`、`rawSum_twelve_one`、`raw_ne_unitRestricted_twelve`、`nonUnitSum_twelve_ne_zero`。对应任务书 A2：本仓 WeightedBridge 走 goldbachLogCorr 路径，无 splitDot/rawTypeII 概念，参考仓具体隐患在本仓不存在，本模块只固化接口约束、不触碰 ForwardInput.bridge、不提供正性；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 648 条仅标准三公理） |
| 2026-12-19 | 679 | 70 子模块 + 根模块 | PASS（+DensityBoundary 密度假设去条件化边界 × 渐近密度衔接 12 条声明：渐近侧 `densityHypEventually`（∃N₀ 使 max N₀ 4 ≤ n 时密度下界成立）、`densityHyp_of_eventually_and_finite`（渐近 + [4,N₀) 有限验证 ⇒ 全称 densityHyp）、`densityHyp_iff_eventually_and_finite`、`strongGoldbach_of_eventualDensity`；边界侧 `densityZeroHyp_of_densityHyp`（正密度 ⇒ 密度零）、`countDensityHyp`/`predDensityZero`/`oneExceptionCount`（单点反例 c4=0）、`oneExceptionCount_predDensityZero`、`oneExceptionCount_not_countDensityHyp`、主定理 `densityZero_not_sufficient_for_density`（密度零 ⇏ 逐点密度）。闭合 goal 点名的两个增量；不证 GRH、只给拼接骨架 + 严格性反例，纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 645 条仅标准三公理） |
| 2026-12-19 | 691 | 71 子模块 + 根模块 | PASS（+ShortIntervalWitness 短窗口表示存在的有限充分条件 12 条声明（任务书第四章方向 (i)）：`isGoldbachSum_of_mem_localPrimeRows`（局部素数行直接编码表示）、`rank_goldbachBlock_pos_iff`（局部秩正 ⇔ 局部素数行非空）、核心 `isGoldbachSum_of_rank_goldbachBlock_pos`（ATG 局部秩正 ⇒ 表示存在）；局部无序版 `localUnorderedIndexSet`/`localUnorderedCount`/`localUnorderedCount_pos_iff`/`isGoldbachSum_of_mem_localUnorderedIndexSet`/`isGoldbachSum_of_localUnorderedCount_pos`、有序无序非空等价 `localPrimeRows_nonempty_iff_unordered`（镜像封闭性）。诚实边界：只做存在到存在的重言式接口补全，局部秩正本身就要先有表示，不构成对猜想的推进，不触碰 ForwardInput.bridge；纯 Mathlib 零外部假设，native_decide 仍 9 条；理论证明链 657 条仅标准三公理） |
| 2026-12-19 | 707 | 73 子模块 + 根模块 | PASS（+SieveResidue 小素数 2/3/5 筛法剩余类 11 条（任务书方向 (ii)）：素数模小素数分类、`reducedResidueThirty` 八大缩剩余类与 `residue_thirty_coprime_iff_mem`、`prime_gt_five_residue_thirty`、`goldbachCount_eq_sum_residue_mod30`、n≡0 mod30∧n>30 时指标全落缩剩余类；+ConvexSpanRank 一维离散凸包跨度控制展平秩 5 条（任务书方向 (iii)）：`convexSpan`/`card_le_span_add_one`/`goldbachCount_le_span_add_one`/`flatten_rank_le_span_add_one`/`convexSpan_mono`，`S.card ≤ diameter+1` 特化 Goldbach 指数集。均纯 Mathlib 零外部假设、零 sorry、仅标准三公理，native_decide 仍 9 条；理论证明链 673 条） |
| 2026-12-19 | 718 | 74 子模块 + 根模块 | PASS（+AsymptoticAnalyticBridge 渐近解析输入到 ATG 条件链的拼接内核 11 条（goal 点名增量，补 DensityBoundary 与 GRHPlusSBridge 的接口缺口）：`AnalyticEventuallyInput`（外部 bridge 只需给渐近下界 `densityHypEventually δ`）、`LiLiuEventuallyInput`/`PairCorrelationEventuallyInput` 路线别名、`EventuallyFiniteVerifier`（阈值以下 `[4,N₀)` 有限验证器）、拼接内核 `analyticInput_of_eventually`（渐近输入 + 有限验证 ⇒ 全称 `AnalyticDensityInput`，接回 GRHPlusSBridge 全套条件主定理）、`densityHypEventually_of_analytic`、渐近版 `strongGoldbach_of_analyticEventually`/`isGoldbachSum_of_analyticEventually`/`goldbachCount_pos_of_analyticEventually`/`forwardInput_of_analyticEventually`、ATG 刚性拼接 `gridRank_ge_of_analyticEventually_close/modCongr`。不证 GRH/S 或任何数论下界，只把外部输入负担从「全称」降到「渐近 + 有限验证」并拼回 ATG 链；native_decide 仍 9 条；理论证明链 709 条仅标准三公理） |
| 2026-12-19 | 718 | 74 子模块 + 根模块 | 偶数域修复：四个模块 39 条公开声明逐项复核。CI 另跑 `tests/DensityParity.lean`，测试不计入库声明数。 |
| 2026-12-19 | 772 | 80 子模块 + 根模块 | 新增六模块 54 条声明均仅标准三公理，原 9 条数值核验单列。 |

## 方法说明

- `#print axioms` 是 Lean 4 内核级命令，反映声明实际使用的公理，与源码文本无关——
  即使证明脚本写作失误混入 `sorry`，审计也会显示 `sorryAx` 而被拦截。
- 每个模块合入前的例行审计流程与逐模块记录见
  [`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md)。

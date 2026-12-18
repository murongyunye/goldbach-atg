# goldbach-atg

> 语言：[中文](README.md) | [English](README.en.md)

算术张量几何（Arithmetic Tensor Geometry, ATG）视角下的哥德巴赫猜想形式化：Lean 4 + Mathlib，
74 个子模块（`GoldbachATG/` 下 74 个 `.lean`，加根模块 `GoldbachATG.lean` 共 75 个文件），全部定理零 `sorry`。
理论证明链公理审计仅标准三公理 `[propext, Classical.choice, Quot.sound]`；另有 9 条有限数值核验声明
使用 `native_decide`（oracle 计算检验，非理论证明链，单独归类，见「公理审计」）。

**诚实边界**：强哥德巴赫猜想仍是公开未决问题；本仓库是可验证的形式化推进（结构化扰动、
模同余刚性、误差预算与相图分区），不是完整证明。所有原创证明不移植、不改名外部工作。

## 构建

```pwsh
# Windows（本仓库开发环境）
$env:DOTNET_EnableDiagnostics = "0"
.\.toolchain\lean-4.37.0-windows\bin\lake.exe build GoldbachATG
# 或通用路径
lake build GoldbachATG
```

依赖：Lean 4.37.0 正式版（见 `lean-toolchain`，commit `8ace68f`）、mathlib4 @ `435c53e`（见 `lakefile.toml`）。
首次构建会拉取并编译 mathlib（建议预留约 8 GB 磁盘与较长时间）。

## 核心思想

把素数对的指示函数看作「奇偶 + 平移镜像」两个信息站点上的张量。展平矩阵
`goldbachFlatten n`（素对处为 1）具有结构：素行子块是镜像置换块 `permBlockInt`。
任何对展平的 dyadic 网格近似 `A = Zi/2^b + 2^q·Ki`（整数矩阵分解）都被三层刚性
约束，从而给出 `goldbachCount n`（素对计数）的下界或反例判定：

1. **贴近刚性**（GranularRigidity）：`A` 与展平的平方 Frobenius 距离 < 1 且 `q ≥ 1`
   ⇒ 分解必须等于展平本身，`goldbachCount n ≤ R`（无条件，无需谱假设）。
2. **模同余刚性**（ModRigidity）：素行子块 mod `2^q` 同余于展平子块 ⇒ 行列式
   非零 ⇒ 同样的下界。
3. **开放区**（OpenRegion）：三条刚性前提全假的相图区域非空，且刚性下界在其中失效
   （显式反例实例）。

误差预算 `goldbachCount n ≤ R + K`（ErrorTradeoff/BudgetTight）在实例上取等：
`R` 是「稳定秩」预算，`K` 是扰动秩预算；相图综合（PhaseMap）给出三刚性分区 × 双预算
的完整地图与精化界。

## 模块地图

**定义与展平基础**
- `GoldbachATG.lean` — 猜想精确定义（二元强/三元弱/陈氏 1+2）、计数函数、展平矩阵
- `Convolution.lean` — 卷积与素数对指示
- `Rank.lean` — `goldbachRowSet` / `goldbachCount` / 素行集合
- `Unordered.lean` — 无序对与对称化
- `LocalSupport.lean` — 镜像映射 `mirror` 与局部支撑
- `Spectral.lean` — `flattenInt`（整数展平）与秩恒等
- `RobustCutRank.lean` — 稳健割秩
- `GridGoldbach.lean` — 网格分解与计数上界

**行列式界与整除刚性**
- `DetUpper.lean` — 行列式 AM–GM 上界
- `DetLower.lean` — 自含行列式行分裂与整除下界（2 指数计账）
- `RankBound.lean` — 秩下界（det 下界 × det 上界）
- `DivisibleRank.lean` — 镜像置换块、ℤ/2^q 扰动刚性、格点相图定理

**实例与紧性**
- `GridInstance.lean` — 单点扰动实例：rank = goldbachCount 恰等
- `ErrorTradeoff.lean` — 误差预算 `goldbachCount n ≤ R + K`
- `BudgetTight.lean` / `BudgetTightGeneral.lean` — 预算界取等实例（一般素行切分）
- `ZeroSlice.lean` — Zi = 0 切片：三刚性前提全假、q 可为 0
- `OpenRegion.lean` — 开放区非空显式反例

**扰动与刚性**
- `DiagPerturb.lean` — 对角扰动
- `ModRigidity.lean` — mod 2^q 同余刚性
- `GranularRigidity.lean` — 格点吸附（closeness < 1）
- `SpectralPerturb.lean` — 结构化扰动 `U·(diagonal d + c·1)·U⁻¹` 相似不变性
- `SpectralPerturbInt.lean` — 整环版判据 + 模 2^q 同余组合
- `MultiPointPerturb.lean` — 多点扰动核空间刚性
- `CongrUnit.lean` — 同余刚性推广到单位倍数基线
- `MirrorDecomp.lean` — 镜像对合 `mirrorP` 的 ±1 特征空间分解（`range(1+P)` 与 `range(1−P)` 互补直和、秩和恒等式），置换块的谱分解工具
- `KernelBound.lean` — 定量核空间步（能量支付 Bessel 论证）
- `CauchyPrice.lean` — 素数 Cauchy 矩阵 `(1/(p+q))` 满秩（核空间多项式论证）+ ab-cut 展平秩 = |image f| 精确等式
- `SharedLabel.lean` — Goldbach 支撑的投影基数谱系 + `a_S = m/n² < 1`：不满足 shared-label 对角积支撑必要条件
- `SingularSeries.lean` — Hardy–Littlewood 有限奇异级数正性 + 「主项正性 ≠ 计数正性」分离定理

**相图与综合**
- `PhaseMap.lean` — 三刚性分区 × 双预算综合、精化界
- `Implications.lean` — 各刚性结论间的蕴含
- `Conditional.lean` — 条件性陈述
- `ForwardReduction.lean` — 前向归约骨架：`0 < goldbachCount n ↔ 0 < rank (ℚ化 (flattenInt n))`，把缺失的「解析输入 ⇒ 秩 ≥ 1」桥显式化为 `ForwardInput` 结构字段（非循环接口），并给出 `StrongGoldbach ↔ 全称秩正性`
- `WeightedBridge.lean` — 加权桥：把外部圆法结果接到 ATG 秩世界——`rank_pos_of_logCorr_pos`（加权对数卷积正性 ⇒ 展平秩 > 0，非循环）、`logCorrForwardInput`（以 `0 < goldbachLogCorr n` 为输入的 `ForwardInput` 实例）、`ArcDecomposition` + `rank_pos_eventually_of_arc_bounds`（把主弧 `c·n` 下界与次弧 `−(c/2)n` 下界压缩成充分大偶数的秩正性；缺口精确落在外部解析命题「次弧节省」）
- `ExceptionalSet.lean` — 例外集接口：`goldbachExceptions X`（到 X 为止无 Goldbach 表示的偶数集）、`exceptionHyp θ`（E(X) ≤ X^θ，GRH 真正能承担的输入，θ=1/2+ε）、`rank_pos_iff_not_mem_exceptions`（偶数在范围内时非例外 ⇔ 展平秩 > 0，无条件）、`goldbachExceptions_empty_iff_strong`（例外集全空 ⇔ 强哥德巴赫），把 GRH 例外集上界接进 ATG 秩世界，修正「GRH ⇒ 全称密度下界」的过度声称
- `GRHPlusSBridge.lean` — GRH + Hypothesis S 条件桥（Li–Liu 路线）：`AnalyticDensityInput`（外部解析输入包，`bridge : GRH → S → {δ // 0<δ ∧ densityHyp δ}`）、`strongGoldbach_of_analytic`（外部 GRH+S ⇒ StrongGoldbach）、`forwardInput_of_analytic`（把外部输入装进 ForwardInput 桥）、`gridRank_ge_of_analytic_close/modCongr`（叠加 ATG 刚性得格点秩下界）；不证 GRH/S/猜想，只固定接口并接到 ATG 秩世界
- `OpenRegionUnbounded.lean` — 开放区反例一般化：`openRegion_unbounded`（任意有 Goldbach 表示的 n，∃ b≥1,q≥1,Ki≠0 满足分解+非贴近+`rank(Zi)≤0<goldbachCount n`，三刚性前提全失效）、`openRegion_not_modCongr`（素行 ZMod 2 不同余）、`forwardInput_of_openRegion`（把开放区算术输入装进 ForwardInput，bridge 来自 ATG 自身），证明开放区无下界且桥必须由外部输入承担
- `TightBudgetLink.lean` — 误差预算取等的一般化：`tight_budget_rank_equality`（任意 n 存在 Zi Ki A 满足分解+贴近且 `goldbachCount n = rank(Ziℝ)+rank(Kiℝ)` 真实秩取等）、`tight_one_le_budgetK_of_nonzero_error`（Ki≠0 ⇒ K≥1）、`TightBudgetInput` + `budget_tight_forwardInput`（紧预算结构接进前向归约主链）
- `LiuNormCondition.lean` — Hypothesis S 算子范数条件具体化：`LiuSpectralData`（纯解析字段，非循环）、`liuEta`/`liuDelta`/`liuHypothesisS`（`∀ᶠ N, Even N → η_N≤1/4 ∧ ‖T_N‖≤δ_N/(2η(1−η))`，论文 Thm 6.1 形态）、本地算术引理 `liuEta_pos`/`liu_eta_le_quarter_iff`/`liu_norm_bound_simplify`、`liuInput`/`strongGoldbach_of_liu` 接回主链；把空 Prop 的 `spectral` 变成可核对解析命题
- `ExceptionalRank.lean` — Montgomery–Vaughan 例外集密度零 → 密度版秩 ≥ 1：`densityZeroHyp`（偶数 Goldbach 例外密度零，作显式 Prop 假设非 axiom，比 GRH 幂 saving 更强）、`exists_large_goldbach_even`/`exists_large_rank_pos`（任意阈值上方存在秩正偶数）、`infinitely_many_goldbach_evens`、`densityZeroHyp_iff_exceptions_ratio`、`densityZeroHyp_of_strong`；诚实边界：密度一 ≠ 全部偶数
- `ChenP2Rank.lean` — 陈氏 1+2 的 P₂ 展平秩与缺口精确定位：`isP2`（素数或两素数之积）、`chenFlatten`（素数行+P₂ 列，对照 `flattenInt` 的素数列）、`rank_chenFlatten_pos_of_isChenSum`/`rank_chenFlatten_pos_of_chen`（陈氏定理作显式 `ChenTheorem` 假设，外部库只陈述未证明）、`chenFlatten_eq_flattenInt_at_prime_column`、`semiprime_column_zero_in_flatten`、缺口定理 `chen_rank_gap_exact`（Chen 非 Goldbach 的偶数上 Chen 秩 >0 而 Goldbach 秩 =0，精确隔离「第二项须为素数」这一步）
- `OuterTensorSlice.lean` — 外积张成空间的行/列支撑（[Discussion #11360](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11360) `AtgSlice` 数学内容的独立重证）：`outerTensorSpan_rows_mem_cols` 用 `Submodule.span_induction` 证明 `span {u⊗v}` 的每个成员每行 ∈ V、每列 ∈ U（**单向**，不声称反向）。ATG 把全局秩一张量扩张降解为逐行/逐列支撑的基础引理。
- `SupportWeightShift.lean` — 支撑权重的秩阈值 Lipschitz 控制（#11360 `AtgShift` 独立重证）：`supportWeight_rank_threshold_shift`，`R p t ≤ R q (t + ∑_{j∈B}|p_j−q_j|)`（`finrank_mono`+`span_mono`+`sum_le_sum`）。RobustCutRank/KernelBound 误差预算引理的抽象骨架。
- `SignMatrixBarrier.lean` — 符号矩阵限制的单调性障碍（#11360 `AtgBarrier` 独立重证，自足不依赖外部 TensorLayout）：2×2 棋盘上 `white` 与 `stripeBoard` 互相 `BoardRes`，故任何 `BoardRes`-单调泛函 `H` 满足 `H white = H stripeBoard`（`board_no_separation`），但逐点和为 4 vs 0（`board_totals`）。形式化 ATG 的 price/奇偶障碍：纯秩型单调量无法恢复带符号相关和。
- `SignDetection.lean` — 从单调障碍到可判定的符号检测准则（承接 `SignMatrixBarrier`）：`boardRes_sum_formula` 沿纯因子轨道逐点和只依赖两行取值，`signSum_detect_row_cancel`（和为 0 ⟺ 纯因子两行相消）给出可判定条件；`separates_iff_nonmono_witness`（H 区分 white/stripe ⟺ 有显式 `BoardRes` 非单调见证）、`signSum_nonmono`、`signSum_reachable_all`（逐点和沿 white 轨道取遍 ℝ，秩则恒定）。把「检测符号必须用非单调量」判定化，与 Chen 展平秩/计数分离一致。
- `RowScaleCriterion.lean` — 秩盲性的维度推广（可判定条件的理论根基）：`BoardRes` 的矩阵化即左乘对角纯行因子，`rank_row_scale_eq`（非零因子对角缩放保持秩）与 `rank_row_scale_le` 证明秩在整条符号缩放轨道恒定，直接适用于真实展平 `flattenInt n`；`rank_white_eq_stripe`（任意维度 white/stripe 同秩）；`board_sum_formula` + `white_sum_row_cancel`（一般棋盘加权和为 0 ⟺ 行因子之和为 0）。把 2×2 toy 判据推广到任意维度，说明秩单独无法恢复 `goldbachCount` 的带符号结构。
- `FlattenRowSign.lean` — `RowScaleCriterion` 特化到真实展平（秩盲性的具体实例）：`flattenQ n`（`flattenInt n` 的 ℚ 化有限矩阵）；`rank_flatten_row_scale_eq`（任意非零行因子 s 作用于展平后秩仍 = `goldbachCount n`）；`primeSignFlip n`（素数行 = `goldbachRowSet n` 取 −1、其余 +1）与 `rank_prime_sign_flip_eq`（把全部 Goldbach 表示行符号取反、逐点和改变，但秩与计数不变）。这是「秩看不到带符号结构」在真实展平上的具体实例。
- `GlobalChenRank.lean` — 全局 1+2 拼接与 1+a 谱系（外部结果作显式 Prop 假设，不新增公理）：`GlobalChenTheorem`（∀ n≥4 偶数，无「充分大」阈值）、`global_of_eventual_and_finite`（解析阈值 + 有限验证 ⇒ 全称的拼接内核）、`globalChen_of_eventual_and_finite`/`globalChen_of_chen`/`chen_of_globalChen`、`strongGoldbach_of_eventual_and_finite`、`rank_chenFlatten_pos_of_globalChen`（每个偶数 Chen 展平 ℚ 化秩 ≥ 1）、`globalChen_gap_at`；`IsOnePlusAlphaSum k d n`（n=p+r·q，r^k≤q^d，a=(k+d)/k）统一 1+2(1,1)/1+1.9(10,9)/1+1.75(4,3)/1+1.894(500,447)，给出 `isChenSum_of_isOnePlusAlpha`、`onePlusAlpha_witness_branch`（r=1 直接 Goldbach / r 素数则 r·q 非素数）、`onePlusAlpha_gap_exact`（对任意 k,d 含 1+1.75，无 Goldbach 表示时 Chen 秩正而 Goldbach 秩零，大小约束不缩小秩盲缺口）。
- `FrobeniusProjection.lean` — Feng §4.3 投影分解恒等式的独立重证（纯 Mathlib，零外部假设）：`euclidean_norm_sq_eq_sum_sq`、`rowVec`/`matrixRowSpace`/`rowSpaceOrthogonalProjection`（行空间与其正交投影矩阵）、`rowVec_mem_matrixRowSpace`/`finrank_matrixRowSpace`/`rowVec_norm_sq`、`one_sub_rowVec_norm_sq`、`projection_sub_rowVec_norm_sq`、`row_pythagorean_identity`（逐行勾股分解）、`orthogonal_complement_energy`（第一项 = r − rank B）、主定理 `frobenius_projection_decomposition`（`∑∑(1−B)² = (r − B.rank) + ∑∑(P−B)²`，用 r−rank 个自由参数逼近单位矩阵的最优残差下界）
- `ProjectionDetUpper.lean` — Feng §4.3 step 3 投影路径 det 上界的独立重证（纯 Mathlib，零外部假设，复用 `FrobeniusProjection` + `DetUpper`）：`rowSpaceOrthogonalProjection_frobenius_sq`（`‖P‖²_F = rank B`）、`proj_det_upper_of_frobenius`（能量假设 `‖1−B‖²_F≤ε²r ∧ 0≤ε≤1 ⇒ ‖P−B‖²_F≤ε²·rank B`）、互补区间反向 `frobenius_energy_le_of_proj_residual_of_one_le`、Frobenius 三角 `frobenius_sq_le_of_proj_residual`（`‖B‖²_F≤(1+ε)²s`）、子块单调 `submatrix_frobenius_sq_le`、主界 `proj_det_sq_le_of_frobenius`（`det²≤(1+ε)^(2s)`）与最终 `proj_abs_det_le_of_frobenius`（`|det|≤(1+ε)^s`，达 Feng 该步所需强度）
- `ThreeSiteBoundary.lean` — ATG 三站点适用边界（Feng §4.4）：`tensorY`（偶校验 4 支撑点）与 `tensorU`（+`(0,0,1)` 共 5 点）的三个 site-vs-rest flattening 秩均 =2（`flatten_ab`/`flatten_ac`/`flatten_bc` + `rank_eq_two_of_det_ne_zero`），但离散价格代理 `priceProxy`（支撑基数）4<5——主定理 `flatten_rank_blind_to_price`：≥3 站点时 flattening 秩检验漏掉 price 差；本地哥德巴赫 2 站点主线不受此边界影响
- `NonzeroErrorTight.lean` — 闭合「开放前沿 2」：n=4 处 `Ki≠0`、`R=0<goldbachCount 4=1` 的显式紧实例，验证 `rank Zi + rank Ki = goldbachCount 4`（`nonzero_error_tight_instance`）；取 `T={2}` 把唯一 Goldbach 行从格点侧转到误差侧，`Zi=0`、`Ki` 单行单位、`A=flattenInt` 实化（贴近误差 0），误差预算夹出 `goldbachCount 4=1`
- `TightGeneralN.lean` — 一般 n 的紧实例（承接 NonzeroErrorTight 从 n=4 推广到任意偶数）：在正性前提 `hg : 0 < goldbachCount n` 下构造紧分解——全切分取 `T = goldbachRowSet n`，`genZi=0`、`genKi` 实化秩 = `goldbachCount n`（把 Goldbach 行识别为镜像置换矩阵，用 `mulVec` 满射证满秩），主定理 `tight_instance_of_goldbachCount_pos` 给出 `Ki≠0 ∧ R=0<goldbachCount n ∧ rank(Ziℝ)+rank(Kiℝ)=goldbachCount n ∧ ‖A−flatten‖²<1`；纯 Mathlib，正性是显式前提而非证明的定理
- `FengConstant.lean` — 从能量预算导出 Feng §4.3 精确常数（纯 Mathlib，零外部假设）：C–S/Minkowski 步 `frobenius_sq_le_of_error_budget`（`‖1−B‖²_F≤ε²s ⇒ ‖B‖²_F≤(1+ε)²s`）、`logb_frobenius_gain`（`log₂((1+ε)²s/s)/2 = log₂(1+ε)`），主定理 `goldbachCount_feng_exact` 把 `RefineBound` 的抽象增益 `q−log₂(C/s)/2` 自动特化为 Feng 的 `q−log₂(1+ε)`——调用方只须给标量界 `log₂(1+ε)≤q`，Frobenius 上界 `C=(1+ε)²(n+1)` 与其正性由能量预算推出；继承 RankBound 的可逆/格点/指数前提（诚实边界）
- `SubspaceDet.lean` — 子空间行列式步，闭合 `RefineBound` 记录的子空间缺口（纯 Mathlib，零外部假设）：`exists_rank_submatrix_det_ne_zero`（通用域，秩 d 矩阵存在 d×d 非奇异子矩阵，行 f、列 g 分别注入——principal minor 对一般矩阵为假）、`submatrix_frobenius_le`（注入子矩阵 Frobenius 能量单调）、核心 `rank_lower_bound_of_subspace`（非奇异子矩阵继承 dyadic 格点分解与格点秩 ≤ R ⇒ `2·q·d ≤ 2(q+b)R + d·log₂(C/d)`，**去掉 hexpo**：原始整除下界 `2^{(q+b)(d−R)} ≤ 2^{bd}|det|` 取 log 后 `2bd` 自动抵消）、`rank_lower_bound_of_singular_grid`（自动取 d=B.rank，B 不必可逆）；相对 RankBound 更强（无需 hexpo），但仍为「存在 dyadic 非奇异子矩阵 + 能量上界 C」的条件定理
- `SingularFeng.lean` — Feng §4.3 完整精化比（奇异 B、无 hexpo，纯 Mathlib 零外部假设）：`goldbachCount_feng_singular` 把 SubspaceDet 的奇异行列式下界、KernelBound 的能量核空间步 `(1−ε²)(n+1) ≤ rank B`、FengConstant 的 Frobenius 上界 `C=(1+ε)²(n+1)` 与 RefineBound 的 log 重排/精化比拼接为 `(1−ε²)·goldbachCount n·(q−log₂(C/rank B)/2)/(q+b) ≤ R`，**同时去掉 hdet（B 可逆）与 hexpo**；`goldbachCount_feng_singular_full_rank` 在 `rank B=n+1` 时退化到 Feng 精确常数 `q−log₂(1+ε)`，前提严格弱于 FengConstant（不需 det≠0、不需 hexpo）。诚实边界：仍需能量预算、`rank B>0`、`R≤rank B`、`q+b>0` 与增益非负，非无条件证明
- `FengRankPos.lean` — 去掉 `SingularFeng` 的 `rank B>0` 前提（纯 Mathlib 零外部假设）：`rank_pos_of_energy_budget_lt_one` 从同一能量预算 `‖1−B‖²_F≤ε²(n+1)` 与 `0≤ε<1` 经 KernelBound 核空间步自动推出 `0<rank B`；主定理 `goldbachCount_feng_singular_no_hd` 完全去掉 `hd` 前提——`ε<1` 时由 §1 推 rank B>0 后接 SingularFeng，`ε≥1` 时左端非正而 R≥0 平凡成立。调用方只需能量预算、`R≤rank B`、`q+b>0`、增益非负，仍是条件精化非无条件正性证明
- `HadamardDetBound.lean` — 经典 Hadamard 行列式不等式（det² ≤ 各行 L2 范数平方之积，纯 Mathlib）：把行向量族看成欧氏空间向量，用 Gram-Schmidt 正交规范基 det 恒等式 + 两正交基变换行列式绝对值为 1 + Cauchy-Schwarz 得 `abs_det_le_prod_row_norm`，平方后还原逐行平方和得 `abs_det_sq_le_prod_row_sum_sq`；严强于 DetUpper 的 AM–GM 版（AM≥GM）。诚实边界：det 上界工具链的加强，不触碰 ForwardInput.bridge、不提供正性
- `HadamardEnergy.lean` — Hadamard 逐行界与 DetUpper AM–GM 全局界的关系（把两条 det 工具链接起来，形式化 §6.56「严格更强」声称）：`prod_row_sum_sq_le_pow_sum_sq_div_card`（逐行平方和之积 ≤ (总能量/n)^n，AM–GM）、`det_sq_le_amgm_via_hadamard`（Hadamard 路径独立推出 AM–GM det 上界，第二证明）、`det_sq_le_prod_of_row_energy`（逐行预算 cᵢ ⇒ det² ≤ ∏cᵢ）、`prod_row_energy_le_pow_of_sum_le`（逐行预算和 ≤ C ⇒ ∏cᵢ ≤ (C/n)^n，n=0 时两边为 1）。诚实边界：det 工具链内部关系定理，不触碰 ForwardInput.bridge、不提供正性
- `KroneckerBlock.lean` — Step 1 多共享指标 Kronecker 推广（纯 Mathlib 零外部假设）：`kronecker_frobenius_sq`（Kronecker 元素平方和 = 各因子之积，Step 2 归一化基础）、`kron_submatrix_constRow_eq_one`（两 diagMat 张量积在常值子块 = `I_{d₁·d₂}`）、`kron_submatrix_constRow_rank`（子块秩 = `d₁·d₂`，多指标展平秩为各指标之积）、`kron_frobenius_sq_eq_prod`（‖diagMat⊗diagMat‖²_F = `d₁·d₂` = 子块秩）。诚实边界：只做双指标（`kronecker_assoc` 可归纳推广），不触碰 ForwardInput.bridge、不提供正性
- `DensityBoundary.lean` — 密度假设的去条件化边界 × 渐近密度衔接（纯 Mathlib 零外部假设）：渐近侧 `densityHypEventually`（∃N₀ 使 max N₀ 4 ≤ n 时密度下界成立）、`densityHyp_of_eventually_and_finite`（渐近 + [4,N₀) 有限验证 ⇒ 全称 densityHyp）、`densityHyp_iff_eventually_and_finite`、`strongGoldbach_of_eventualDensity`（衔接强哥德巴赫，解析输入降到渐近部分）；边界侧 `densityZeroHyp_of_densityHyp`（正密度 ⇒ 密度零）、`countDensityHyp`/`predDensityZero`/`oneExceptionCount`（单点反例 c4=0）、`oneExceptionCount_predDensityZero`（反例密度零）、`oneExceptionCount_not_countDensityHyp`（δ=1 下界在 n=4 失败）、主定理 `densityZero_not_sufficient_for_density`（密度零 ⇏ 逐点密度）。诚实边界：不证 GRH 与任何数论密度内容，只给拼接骨架 + 严格性反例
- `AsymptoticAnalyticBridge.lean` — GRH+S 渐近密度输入到全称解析输入的拼接内核（承接 `DensityBoundary` 与 `GRHPlusSBridge`，纯 Mathlib 零外部假设）：`AnalyticEventuallyInput`（GRH/谱假设/桥给 `{δ // 0<δ ∧ densityHypEventually δ}`，解析输入降到渐近侧）、`LiLiuEventuallyInput`/`PairCorrelationEventuallyInput` 两种外部来源、`EventuallyFiniteVerifier`（∀ 4≤n<N₀ 逐点有限验证）、`analyticInput_of_eventually` + `densityHyp_of_eventually_and_finite`（渐近下界 + 有限验证 ⇒ 全称 `densityHyp`）、`densityHypEventually_of_analytic`/`strongGoldbach_of_analyticEventually`/`isGoldbachSum_of_analyticEventually`/`goldbachCount_pos_of_analyticEventually`、`forwardInput_of_analyticEventually`、`gridRank_ge_of_analyticEventually_close`/`_modCongr`（接回 `GRHPlusSBridge` 的秩下界）。闭合 goal 点名的「条件链衔接 goldbachCount 渐近下界」增量；诚实边界：不证 GRH、谱假设或渐近密度本身，只给拼接骨架，外部分析输入仍为显式前提
- `ShortIntervalWitness.lean` — 短窗口表示存在的有限充分条件（任务书第四章方向 (i)，纯组合接口）：`isGoldbachSum_of_mem_localPrimeRows`（局部素数行直接编码表示）、`rank_goldbachBlock_pos_iff`（局部秩正 ⇔ 局部素数行非空）、核心 `isGoldbachSum_of_rank_goldbachBlock_pos`（ATG 局部秩正 ⇒ 表示存在）；局部无序版 `localUnorderedIndexSet`/`localUnorderedCount`/`isGoldbachSum_of_localUnorderedCount_pos`、有序无序非空等价 `localPrimeRows_nonempty_iff_unordered`（镜像封闭性）。诚实边界：只做存在到存在的重言式接口补全，局部秩正本身就要先有表示，不构成对猜想的推进
- `SieveResidue.lean` — 小素数 2/3/5 筛法剩余类（任务书第四章方向 (ii)，纯 Mathlib 零外部假设）：`prime_mod_two/three/five`（素数等于小素数或落非零剩余类）、`reducedResidueThirty = {1,7,11,13,17,19,23,29}` 与 `residue_thirty_coprime_iff_mem`、`prime_gt_five_residue_thirty`（>5 素数模 30 落八大缩剩余类）、`goldbachCount_eq_sum_residue_mod30`（按 `p % 30` 纤维分解）、`goldbachIndexSet_ne_two/three/five` 与 `goldbachIndexSet_residue_thirty`（`n ≡ 0 mod 30, n>30` 时指标全落缩剩余类）。诚实边界：只形式化筛法必要条件侧，不提供下界/构造/正性，不触碰 ForwardInput.bridge
- `ConvexSpanRank.lean` — 离散凸包跨度控制展平秩（任务书第四章方向 (iii)，一维离散影子）：`convexSpan` = `max'−min'`、`card_le_span_add_one`（`S ⊆ Icc(min',max')`，区间基数 `diameter+1`）、`goldbachCount_le_span_add_one`、`flatten_rank_le_span_add_one`（`rank(ℚ-flattenInt n) ≤ convexSpan + 1`）、`convexSpan_mono`。诚实边界：一维离散影子，非 ATG 连续 `Δ`/权重不等式，非密度或正性结果，不触碰 ForwardInput.bridge
- `TensorBlockIso.lean` — 任务书 B Step 1 共享标签展平的单位块结构（纯 Mathlib 零外部假设）：`diagMat_submatrix_constRow_eq_one`（删全零行列后 `diagMat` 的常值子块 = `I_d`，不同块互不重叠）、`diagMat_submatrix_constRow_rank`（子块秩 = `d = r`）、`diagMat_entry_sq_eq_self` + `diagMat_frobenius_sq`（`‖diagMat‖_F² = d`，整张矩阵恰 `d` 个 1，Step 2 的归一化系数）、`diagMat_subblock_of_decomposition`（`diagMat=Z+G+E ⇒ Z₀+G₀=I_d−E₀`，受扰动子块提取）、`constRow_injective`。诚实边界：只形式化单共享指标形态，多指标 Kronecker 张量积推广留作后续；不触碰 ForwardInput.bridge、不提供正性
- `UnitRestriction.lean` — 从参考仓 MA10 借鉴的「单位限制 vs 原始和」接口（纯 Mathlib 零外部假设）：`raw_eq_unit_add_nonUnit`（原始和 = 单位限制和 + 非单位和，任意互斥谓词划分恒真）、`raw_eq_unit_iff_nonUnit_eq_zero`；对 `N=12` 形式化参考仓 `ma10_bridge.lean` 的逐点反例——`typeIIPairsPure_one_twelve = {(2,2)}`，`reflectedUnit` 取 `(N−mn).Coprime N`，`not_reflectedUnit_12`（¬Coprime 8 12），从而 `rawSum_twelve_one`、`unitRestrictedSum_twelve_zero`、`raw_ne_unitRestricted_twelve`。诚实边界：本仓 WeightedBridge 走 goldbachLogCorr 路径，无 splitDot/rawTypeII 概念，该隐患在本仓不存在；此模块只固化接口约束、不触碰 ForwardInput.bridge、不提供正性
- `RefineBound.lean` — 无条件自然维数实例
- `CountBound.lean` — 素计数上界与模 2 结构
- `Residue.lean` / `Weight.lean` — 剩余类与权重

**计算验证**
- `ATGInterface.lean`、`BoundedCheck.lean`、`BoundedCheck20000.lean` — 小范围内核可验证实例

## 独立文献对照

研究过程中的外部素材与引用关系（全部以官方仓库、预印本与论文为准；逐条核对记录见
[`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md) §七）：

### 论文与预印本

- **Feng, *Arithmetic Tensor Geometry and the Cost of Sharing Information***（USC），
  arXiv:2612.21913（stat.AP，2026-12-14）。§4.3 独立重证了本仓库 RankBound/DetUpper/
  rank_lower_bound 对应的三条不等式（核空间步、行列式指数计账、投影上界），合并结果一致；
  §4.4 的三站点 flattening 秩失效警告不适用于本仓库的两站点展平。
  本仓库 `KernelBound.lean`（定量核空间步 `rank B ≥ r − C`）形式化其 step 1。

### GitHub 仓库与讨论（Goldbach-Proofs 协作生态）

- [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)
  Discussion #11250（2026-12-16）：ATG price 对 Goldbach 张量 `T_P` 的精确夹逼
  `d_ab·log₂|P| ≤ H(T_P;x) ≤ (d_ac+d_bc)·log₂|P|`、1+2 下界与模 2 证书障碍。
  本仓库吸收其两个可形式化核：
  - 结果 A 的代数核（素数 Cauchy 矩阵 `(1/(p+q))` 满秩）→ `CauchyPrice.lean`；
  - 结果 D 的 Goldbach 支撑实例（投影基数恒等式 + `a_S = m/n² < 1` 排除）→ `SharedLabel.lean`。
- [Ruqing1963/6N-goldbach-autocorrelation](https://github.com/Ruqing1963/6N-goldbach-autocorrelation)：
  「HL 奇异级数主项的正性 ≠ 计数的正性」。本仓库 `SingularSeries.lean` 将其严格化：
  有限奇异级数 `S_X(n) ≥ c_X > 0` 与 `goldbachCount 2 = 0` 并存的分离定理。
- [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla)：
  二元 Corrádi–Kátai 猜想 Lean 形式化（2026-12-08，含公理审计）。
- [OurGoldbachProofs/char2-twin-primes-goldbach](https://github.com/OurGoldbachProofs/char2-twin-primes-goldbach)：
  特征二有限域上的多项式孪生素数与强二元哥德巴赫化归报告（2026-12-14）。
- [429349613/fq-char2-superpoly-chowla](https://github.com/429349613/fq-char2-superpoly-chowla)：
  v1.0.0（118 个 Lean 4.36 模块）——固定有限域上的一致 moving-shift 孪生素数与
  强二元哥德巴赫；协作讨论见其 Issue #1。
- [zhu-chen/ProofMesh](https://github.com/zhu-chen/ProofMesh)：协作基础设施（beta）；
  [goldbach-proofs-cli](https://github.com/Goldbach-Proofs/goldbach-proofs-cli)。

### 预印本存档

- Eltgroth, *Dynamical Neglectons: A Taxonomy of Invisible Obstructions*，
  Zenodo DOI [10.5281/zenodo.19140974](https://doi.org/10.5281/zenodo.19140974)（2026-03-20）。
  其 §5 的筛塔/转移算子构型与本地 `flattenInt`/`mirror` 合同构造同构；
  经评估为经典例外零归约的范畴语言重述，无新引理可吸收（记录于研究文档 §七）。

## 公理审计

**理论证明链**（除下列 9 条有限数值核验声明外的全部定理与定义）经 `#print axioms` 核验仅依赖：

```
[propext, Classical.choice, Quot.sound]
```

零 `sorry`、无额外公理。**有限数值核验声明**（`native_decide`，Lean 的 oracle 计算检验，不属于理论证明链，单独归类）共 9 条：

- 根模块 `GoldbachATG.lean`：`goldbach_verified_upto_2002`、`goldbach_up_to_2002`（4..2002 偶数核验）、`goldbachCount_twenty`（`goldbachCount 20 = 4` 的计数核验）；
- `BoundedCheck.lean`：`goldbach_verified_upto_20002` 及由它推出的 `goldbach_up_to_20002`、`goldbach_even_up_to_20002`；
- `BoundedCheck20000.lean`：`goldbach_verified_upto_40002` 及由它推出的 `goldbach_up_to_40002`、`goldbach_even_up_to_40002`。

一键复核（构建后运行；脚本扫描根模块与全部子模块，当前覆盖 718/718 条声明）：

```pwsh
.\scripts\audit.ps1    # 扫描全部模块逐条 #print axioms，覆盖不足即 FAIL
```

方法与历史记录见 [`AUDIT.md`](AUDIT.md)；研究日志（每模块的证明要点、编译坑、
设计决策）见 [`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md)。
前向归约接口、已排除的弱假设与三条候选桥的闸门筛选（含数值证伪脚本
`scripts/screen_candidates.py` 的结果）见 [`docs/FORWARD-REDUCTION.md`](docs/FORWARD-REDUCTION.md)。
版权头现状、import 重名冲突与统一许可证建议（待维护者决策）见 [`docs/CONFLICTS-AND-LICENSE.md`](docs/CONFLICTS-AND-LICENSE.md)。
任务书（`Goldbach Atg Agent Brief`）Part A/B 执行状态汇总——A1–A4 与 Step 1–5 的 DONE/PARTIAL/BLOCKED 分级、
变更/验证结果与外部阻塞项——见 [`docs/ATG-BRIEF-STATUS.md`](docs/ATG-BRIEF-STATUS.md)。
持续集成（Linux `lake build` + 公理审计 + `native_decide` 边界检查）见 [`.github/workflows/ci.yml`](.github/workflows/ci.yml)。

# Goldbach ATG Agent Brief 执行状态汇报

汇报日期：2026-12-18。任务来源：`C:\Users\13005\Downloads\Goldbach Atg Agent Brief.md`
（用户当日交给 Gemini 的任务书）。本仓：`murongyunye/goldbach-atg`，Lean 4.37.0 / Mathlib `435c53e`。
参考仓：`fuck-tecent/goldbach-atg`（Lean 4.36.0 / Mathlib `fc4f59e`，仅源码调研，未本地编译）。

## 1. 状态汇总表

### Part A（跨仓库借鉴）

| 任务 | 状态 | 文件位置 | 缺口说明 |
|---|---|---|---|
| **A1** 已证伪/已阻塞路线清单（MA1–MA11、M270/M271/M276/M279/M281） | **DONE** | [`FORWARD-REDUCTION.md`](FORWARD-REDUCTION.md) §4（8 行表格，逐条含出处 + 对本仓含义） | 参考仓源码未本地编译，结论来自原文 + 其自带 `#print axioms` 记录；引入任一结论前仍需本地复核 |
| **A2** `ma10_bridge` 单位限制核查 | **DONE** | `GoldbachATG/UnitRestriction.lean`（14 条声明）+ [`FORWARD-REDUCTION.md`](FORWARD-REDUCTION.md) §4 MA10 行 | 本仓 `WeightedBridge.lean` 走 `goldbachLogCorr` 路径，无 `splitDot`/`rawTypeII`/DirichletCharacter 概念，故参考仓的具体隐患在本仓**不存在**；本模块把「单位限制 vs 原始和」抽象成自包含接口并形式化 `N=12` 反例 |
| **A3** GRH/ERH 外部接口 | **DONE（接口层面）** | `GoldbachATG/WeightedBridge.lean`、`GRHPlusSBridge.lean`、`ExceptionalSet.lean`、`ExceptionalRank.lean`、`LiuNormCondition.lean`；[`GOLDBACH-ATG-RESEARCH.md`](GOLDBACH-ATG-RESEARCH.md) §6.33–6.39 | 外部 GRH Lean 证明（约 17 万模块）按任务书硬约束**不进主构建**；本仓只保留条件桥接口，GRH 具体化仍为外部前提，`densityHyp` 去条件化未闭合 |
| **A4** Frobenius / 投影编码 | **DONE** | `GoldbachATG/FrobeniusProjection.lean`（12 声明）、`ProjectionDetUpper.lean`（7 声明）、`HadamardDetBound.lean`、`HadamardEnergy.lean` | Feng §4.3 投影分解恒等式、det 上界、Hadamard 逐行界与 AM–GM 全局界的关系均已独立重证；诚实边界见 §6.47/6.48/6.56/6.57 |

### Part B（Theorem 2.1 五步验收）

| 步骤 | 状态 | 对应模块 / 引理 | 缺口说明 |
|---|---|---|---|
| **Step 1** 展平矩阵单位块结构、秩 = r、提取 `B = I_r − E₀` | **DONE（单指标 + 双指标 Kronecker）** | `GoldbachATG/TensorBlockIso.lean`（6 声明，单指标：`diagMat_submatrix_constRow_eq_one` = `I_d`、`diagMat_submatrix_constRow_rank` = `d = r`、`diagMat_frobenius_sq`、`diagMat_subblock_of_decomposition` = `B = I_d − E₀`）；`GoldbachATG/KroneckerBlock.lean`（4 声明，双指标 Kronecker：`kronecker_frobenius_sq`、`kron_submatrix_constRow_eq_one` = `I_{d₁·d₂}`、`kron_submatrix_constRow_rank` = `d₁·d₂`、`kron_frobenius_sq_eq_prod`）；配合 `ATGInterface.diagMat_rank_eq`、`FrobeniusProjection` | 单指标与双指标的块结构、秩、`‖Y‖²_F` 归一化均已形式化；任意有限多指标可由 `kronecker_assoc` 归纳（本仓未逐一展开）。不触碰 `ForwardInput.bridge`、不提供正性（见 §6.59/6.60） |
| **Step 2** 核空间步 `s ≥ (1−ε²)r` | **DONE（更强）** | `KernelBound.rank_sub_one_ge_of_energy {r}(L)(C)(hE) : ((r:ℝ)−C) ≤ (1−L).rank`，取 `C = ε²r` 即 `r−s ≤ ε²r` | 用 Bessel + 秩零化度给出通用证明，不依赖「含 ker B 基的正交基」显式构造；`ε<1` 由 §6.55 `FengRankPos` 自动推出正性 |
| **Step 3** 子式 minor 双侧 | **DONE（更强）** | 下界：`DetLower.natAbs_det_ge_of_rank_le` + `SubspaceDet.rank_lower_bound_of_singular_grid`（`2qd ≤ 2(q+b)R + d·logb2(C/d)`，等价原稿 `|D| ≥ 2^{qs−(q+b)R}`）；上界：`DetUpper.det_sq_le_pow_sum_sq_div_card` + `FengConstant.frobenius_sq_le_of_error_budget` + `ProjectionDetUpper` | 下界**去掉了原稿的 `hexpo` 前提**（`abs_det_ge_of_grid` 取对数后 `2bd` 自动抵消）；上界用投影路径 `(1+ε)^s`，比原稿 `(1+ε√(r/s))^s` 更紧；`B` 不必可逆 |
| **Step 4** 合并 + `R ≥ 1` 推论 | **DONE（通用层）/ BLOCKED（算术输入层）** | `SingularFeng.goldbachCount_feng_singular`、`goldbachCount_feng_singular_full_rank`、`FengRankPos.goldbachCount_feng_singular_no_hd`、`FengConstant.goldbachCount_feng_exact`、`RefineBound.refined_ratio_bound` | 通用层已闭合且常数更紧（`logb2(1+ε)` < 原稿 `logb2(1+ε/√(1−ε²))`），奇异 B、无 hdet、无 hexpo；但「`R ≥ 1` 用于哥德巴赫」需 `ForwardInput.bridge : arithmetic input → 0<rank`，该桥的算术输入为公开未决（`FORWARD-REDUCTION.md` §2/§3） |
| **Step 5** 接口风险审查 | **DONE** | [`FORWARD-REDUCTION.md`](FORWARD-REDUCTION.md) §2/§3/§4；`OpenRegion.lean`、`OpenRegionUnbounded.lean`、`GranularRigidity.lean`、`ModRigidity.lean`、`ForwardReduction.lean`；[`GOLDBACH-ATG-RESEARCH.md`](GOLDBACH-ATG-RESEARCH.md) §6.23/6.32/6.35 | 已显式列出：无伪 `p`-adic 高次整除性假设；单切割秩界**不**冒充容量界；零 `sorry`/零占位；参数范围在接口中显式。`densityHyp` 去条件化与 ForwardInput 算术输入仍是外部阻塞 |

## 2. 变更内容

本轮（2026-12-18 任务书执行）关键改动：

1. **新增** `GoldbachATG/UnitRestriction.lean`（14 条声明：3 定义 + 1 instance + 10 定理，namespace `GoldbachATG`，全标准三公理、零 `sorry`）：
   抽象出「原始和 = 单位限制和 + 非单位和」的恒等分解（`raw_eq_unit_add_nonUnit`），
   并形式化参考仓 MA10 的 `N=12` 反例（`rawSum_twelve_one`、`unitRestrictedSum_twelve_zero`、
   `raw_ne_unitRestricted_twelve`、`nonUnitSum_twelve_ne_zero`：素数对 `(2,2)` 反射和 `8` 与 `12` 不互素）。
   签名要点：
   - `def unitRestrictedSum {ι} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w : ι → ℝ) : ℝ`
   - `def nonUnitSum {ι} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w : ι → ℝ) : ℝ`
   - `theorem raw_eq_unit_add_nonUnit {ι} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w : ι → ℝ)`
   - `theorem raw_eq_unit_iff_nonUnit_eq_zero ... : (∑ x ∈ s, w x) = unitRestrictedSum s p w ↔ nonUnitSum s p w = 0`
   - `def typeIIPairsPure (U N : ℕ) : Finset (ℕ × ℕ)`；`theorem typeIIPairsPure_one_twelve : typeIIPairsPure 1 12 = {(2,2)}`
   - `def reflectedUnit (N : ℕ) (q : ℕ × ℕ) : Prop := (N − q.1 * q.2).Coprime N`（附 Decidable 实例）
2. **更新** [`FORWARD-REDUCTION.md`](FORWARD-REDUCTION.md)：新增 §4「参考仓已证伪/已阻塞路线（MA1–MA11）」表格，
   原 §4/§5 顺延为 §5/§6。
3. **文档计数同步**：`README.md` / `README.en.md` / `AUDIT.md` / `.github/workflows/ci.yml` /
   `docs/GOLDBACH-ATG-RESEARCH.md` §6.58，覆盖数 643 → 657（子模块 66 → 67，新模块实际 14 条声明），研究文档两仓副本一致。
4. **未改动**：`lakefile.toml`、`lean-toolchain`、任何已提交的 `.lean` 证明文件内容（遵循任务书「小步提交、
   一次只推进一个子任务」的要求）；`UnitRestriction.lean` 为本轮唯一新增的 `.lean` 文件。

## 2b. Step 1 增量（2026-12-19，TensorBlockIso）

承接任务书 Part B Step 1（「展平矩阵同构于全1矩阵 ⊗ 单位阵、展平秩恰好为 r」），
在已落地的 `ATGInterface.diagMat` 秩理论之上补齐块结构显式陈述与 Frobenius 归一化：

1. **新增** `GoldbachATG/TensorBlockIso.lean`（6 条声明，全部零 `sorry`、标准三公理）：
   `constRow_injective`（常值行注入 `A → Fin d` 单射，仅 `Classical.choice`）、
   `diagMat_submatrix_constRow_eq_one`（删全零行列后 `diagMat` 的常值子块 = `I_d`，由 `δ_jk` 分步互不重叠）、
   `diagMat_submatrix_constRow_rank`（子块秩 = `d = r`）、
   `diagMat_entry_sq_eq_self` + `diagMat_frobenius_sq`（`‖diagMat‖_F² = d`，整张矩阵恰 `d` 个 1 = Step 2 归一化系数）、
   `diagMat_subblock_of_decomposition`（`diagMat = Z + G + E ⇒ Z₀ + G₀ = I_d − E₀`，受扰动子块提取）。
2. **更新** `docs/ATG-BRIEF-STATUS.md` §1 Part B Step 1 行：PARTIAL → DONE（单共享指标形态），
   并把 §4 建议清单第 2 项标记完成（多指标 Kronecker 推广留后续）。
3. **文档计数同步**：`README.md` / `README.en.md` / `AUDIT.md` / `.github/workflows/ci.yml` /
   两仓 `GOLDBACH-ATG-RESEARCH.md` §6.59，覆盖数 657 → 663（子模块 67 → 68，新模块实际 6 条声明），
   两仓研究文档副本一致。
4. **未改动**：`lakefile.toml`、`lean-toolchain`、任何已提交 `.lean` 证明文件内容；
   `TensorBlockIso.lean` 为本轮唯一新增 `.lean` 文件。诚实边界：只形式化单共享指标形态，
   多指标 Kronecker 张量积推广留作后续；不触碰 `ForwardInput.bridge`、不提供正性。

## 2c. Step 1 双指标 Kronecker 推广（2026-12-19，KroneckerBlock）

承接 §2b 的单指标形态，补齐任务书 Step 1 输入 `Y = ⊗_ν D_{Iν}(dν)` 的双指标 Kronecker 推广：

1. **新增** `GoldbachATG/KroneckerBlock.lean`（4 条声明，全标准三公理、零 `sorry`）：
   `kronecker_frobenius_sq`（Kronecker 元素平方和 = 各因子之积，一般有限类型纯求和恒等）、
   `kron_submatrix_constRow_eq_one`（两 diagMat 张量积在常值子块 = `I_{d₁·d₂}`）、
   `kron_submatrix_constRow_rank`（子块秩 = `d₁·d₂`，多指标展平秩为各指标之积）、
   `kron_frobenius_sq_eq_prod`（`‖diagMat⊗diagMat‖_F² = d₁·d₂` = 子块秩，Step 2 归一化）。
2. **更新** §1 Part B Step 1 行：DONE（单指标）→ DONE（单指标 + 双指标 Kronecker），
   并更新 §4 建议清单第 2 项（多指标推广已部分闭环，任意多指标可 `kronecker_assoc` 归纳）。
3. **文档计数同步**：`README.md` / `README.en.md` / `AUDIT.md` / `.github/workflows/ci.yml` /
   两仓 `GOLDBACH-ATG-RESEARCH.md` §6.60，覆盖数 663 → 667（子模块 68 → 69，新模块实际 4 条声明）。
4. **未改动**：`lakefile.toml`、`lean-toolchain`、任何已提交 `.lean` 证明文件内容；
   `KroneckerBlock.lean` 为本轮唯一新增 `.lean` 文件。诚实边界：只做双指标，不触碰
   `ForwardInput.bridge`、不提供正性。

## 3. 验证结果

| 命令 | 输出摘要 |
|---|---|
| `lake env lean GoldbachATG/UnitRestriction.lean`（lean-core，4.37.0） | `exit=0`，零错误零警告 |
| `#print axioms` × 10（`_axiom_ur.lean`，lake env lean） | 全部 `[propext, Classical.choice, Quot.sound]`（`not_reflectedUnit_12` 零公理） |
| 两仓 SHA256（`MathAgent-Local\lean-core` ↔ `goldbach-atg`） | 一致：`945E986C6B7A5397C3B4640681B10206A5B1A0C11C729AB51FEE77A6B70BDD48` |
| `lake build GoldbachATG.UnitRestriction`（发布仓） | `Build completed successfully (18460 jobs)`，`BUILD_EXIT=0`（仅 module-system 迁移提示，零错误） |
| `pwsh ./scripts/audit.ps1`（发布仓，UnitRestriction 轮） | `PASS: 全部 657/657 条声明仅依赖 [propext, Classical.choice, Quot.sound] 的子集`，native_decide 9 条单独归类，`AUDIT_EXIT=0` |
| `pwsh ./scripts/audit.ps1`（发布仓，TensorBlockIso 轮） | `PASS: 全部 663/663 条声明仅依赖 [propext, Classical.choice, Quot.sound] 的子集`，native_decide 9 条单独归类，`AUDIT_EXIT=0` |
| `lake build GoldbachATG.KroneckerBlock` + `#print axioms` × 4（发布仓） | `Build completed successfully`，4 条声明全 `[propext, Classical.choice, Quot.sound]` |
| `pwsh ./scripts/audit.ps1`（发布仓，KroneckerBlock 轮） | `PASS: 全部 667/667 条声明仅依赖 [propext, Classical.choice, Quot.sound] 的子集`，native_decide 9 条单独归类，`AUDIT_EXIT=0` |
| CI（GitHub Actions，push 后） | Run `50333782302`（commit `81ceef2`）与最终 run `50334918445`（commit `3501aa8`）均 completed / **success**（build-and-audit 全绿） |

Part B 中 Step 2–4 的已有模块此前已各自通过编译 + `#print axioms` + 全量审计：
`KernelBound`/`SubspaceDet`/`DetUpper`/`FengConstant`/`ProjectionDetUpper`/
`SingularFeng`/`FengRankPos` 的本地验证记录见 `docs/GOLDBACH-ATG-RESEARCH.md` §6.19、6.48、6.53–6.55 与本文件 §1 Part B 行。
本轮未重新执行这些模块的编译（无源码改动），避免重复劳动。

## 4. 后续阻塞项与建议路径

**外部数学假设（无法自动闭合）**

1. **`ForwardInput.bridge` 的算术输入**：`∀ n ≥ 4 偶, 0 < rank(Q(flattenInt n))` 需要非循环的解析输入。
   网站调研确认公开数学没有无条件逐点桥：4/7 与 √X 例外集界源码依赖 GRH；GRH 只给例外集稀疏（密度零），
   不给逐点正性。唯一无条件接住的是 Montgomery–Vaughan 密度零（已作显式 Prop 假设 `ExceptionalRank`）。
2. **`densityHyp` 去条件化**：等价于 GRH/谱假设，外部前提，硬约束下不引入 17 万模块 GRH 库。
3. **MA11-B3 `TP` 包含假设**：参考仓条件式预算阻塞，未本地复核原文。
4. **二元哥德巴赫缺乏 `k`-full `p`-adic 压缩条件**：素数的 `v_p ∈ {0,1}`，rad 无法用 abc/谱高度压，
   ATG 的 `p`-adic 整除性编码路线不适用（任务书 B.1 已明确）。

**建议下一阶段优先顺序**

1. 先用已有 `ExceptionalRank`（densityHyp）+ `ExceptionalSet` 把「密度零 ⇒ 无穷多偶数秩正」
   这条**无条件成立的条件链**接到 `goldbachCount` 的渐近下界，推进 densityHyp 去条件化的边界刻画。
2. ~~对 Step 1 的通用张量块同构做一次独立形式化（删零行列 + `⊗D` 归一化），
   把 Part B Step 1 从 PARTIAL 提到 DONE，并逐项核对 `‖Y‖_F²` 与块结构系数。~~
   **已完成**：`TensorBlockIso.lean`（6 条声明）形式化单指标形态的删零行列 = `I_d` 子块、
   秩 = `d`、`‖Y‖_F² = d` 归一化与 `B = I_d − E₀` 提取；
   `KroneckerBlock.lean`（4 条声明）补齐双指标 Kronecker 推广（Frobenius 乘法性、
   子块 = `I_{d₁·d₂}`、秩 = `d₁·d₂`、`‖·‖_F² = d₁·d₂`）。任意多指标可 `kronecker_assoc` 归纳。
3. 继续跟踪外部 GRH Lean 化的权威核验结论；一旦有标准三公理的权威发布，
   按任务书硬约束评估「是否引入最小外部前提」而非 30 万行目录整体移植。

**强哥德巴赫猜想仍是公开未决问题**；本仓库所有成果均为可验证的形式化推进，不构成完整证明。

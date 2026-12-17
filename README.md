# goldbach-atg

算术张量几何（Arithmetic Tensor Geometry, ATG）视角下的哥德巴赫猜想形式化：Lean 4 + Mathlib，
35 个模块，全部定理零 `sorry`，公理审计仅标准三公理 `[propext, Classical.choice, Quot.sound]`。

**诚实边界**：强哥德巴赫猜想仍是公开未决问题；本仓库是可验证的形式化推进（结构化扰动、
模同余刚性、误差预算与相图分区），不是完整证明。所有原创证明不移植、不改名外部工作。

## 构建

```pwsh
# Windows（本仓库开发环境）
$env:DOTNET_EnableDiagnostics = "0"
.\.toolchain\lean-4.37.0-rc2-windows\bin\lake.exe build GoldbachATG
# 或通用路径
lake build GoldbachATG
```

依赖：Lean 4.37.0-rc2（见 `lean-toolchain`）、mathlib4 @ `0c200c9b`（见 `lakefile.toml`）。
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
- `KernelBound.lean` — 定量核空间步（能量支付 Bessel 论证）

**相图与综合**
- `PhaseMap.lean` — 三刚性分区 × 双预算综合、精化界
- `Implications.lean` — 各刚性结论间的蕴含
- `Conditional.lean` — 条件性陈述
- `RefineBound.lean` — 无条件自然维数实例
- `CountBound.lean` — 素计数上界与模 2 结构
- `Residue.lean` / `Weight.lean` — 剩余类与权重

**计算验证**
- `ATGInterface.lean`、`BoundedCheck.lean`、`BoundedCheck20000.lean` — 小范围内核可验证实例

## 独立文献对照

Feng《Arithmetic Tensor Geometry and the Cost of Sharing Information》
（arXiv:2612.21913）§4.3 独立重证了本仓库 RankBound/DetUpper/rank_lower_bound 对应的
三条不等式（核空间步、行列式指数计账、投影上界），合并结果与本仓库一致。
详见 `docs/GOLDBACH-ATG-RESEARCH.md` §七。

## 公理审计

全部主定理经 `#print axioms` 核验仅依赖：

```
[propext, Classical.choice, Quot.sound]
```

无 `sorry`、无 `native_decide`、无额外公理。研究日志（每模块的证明要点、编译坑、
设计决策）见 [`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md)。

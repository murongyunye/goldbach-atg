# 版权头、许可证与 import 冲突审计（T-01 落盘，待人类决策项标注）

本文件把审计交接单 `[T-01]` 的扫描结果固化进仓库，便于外部复核。
**本轮没有修改任何既有 `.lean` 文件的版权头，也没有添加 `LICENSE` 文件**——这些属于人类决策项（见 §3）。

## 1. 版权头现状（全部 `.lean` 文件扫描，2026-12-17）

| 版权头形态 | 模块 |
|---|---|
| `Copyright (c) 2026 MathAgent. All rights reserved.` + `Released under Apache 2.0 license as described in the file LICENSE.` | BudgetTight, BudgetTightGeneral, CongrUnit, DetUpper, DiagPerturb, DivisibleRank, ErrorTradeoff, GranularRigidity, GridGoldbach, GridInstance, MirrorDecomp, ModRigidity, MultiPointPerturb, OpenRegion, PhaseMap, ZeroSlice, ForwardReduction |
| `Copyright (c) 2026 GoldbachATG. All rights reserved.` + Apache 2.0 行 | DetLower |
| `Copyright (c) 2026 GoldbachATG. All rights reserved.`（无 Apache 行） | RankBound |
| `Copyright (c) 2026 YG. All rights reserved.`（无 Apache 行） | CauchyPrice, Conditional, KernelBound, RefineBound |
| `Copyright (c) 2026 GoldbachATG project. All rights reserved.`（无 Apache 行） | SpectralPerturb, SpectralPerturbInt |
| 无版权头 | 根 `GoldbachATG.lean`、ATGInterface, BoundedCheck, BoundedCheck20000, Convolution, CountBound, Implications, LocalSupport, Rank, Residue, RobustCutRank, SharedLabel, SingularSeries, Spectral, Unordered, Weight |

仓库根目录**没有 `LICENSE` 文件**（GitHub API `license: null`）；README 宣称 Apache 2.0，
但 `YG All rights reserved` 等「保留所有权利」表述与 Apache 2.0 授予的再分发/修改权相冲突。
GitHub About 描述仍为旧文案
`Arithmetic Tensor Geometry approach to Goldbach's conjecture - 35 Lean 4 modules, zero sorry, standard axioms only`
（模块数 35 已过时；`standard axioms only` 未区分 9 条 `native_decide` 数值声明）——本地无 GitHub API 令牌，需人类在网页或 `gh repo edit` 更新。

## 2. import / 重名冲突（实测）

| 符号 | 出现模块 | 合并 import 实测结果 |
|---|---|---|
| `mem_goldbachIndexSet` | `CountBound`, `Unordered` | 冲突：`environment already contains 'GoldbachATG.mem_goldbachIndexSet' from Unordered` |
| `isGoldbachSum_of_prime_sub_two` | `BoundedCheck`, `Convolution` | 冲突：`environment already contains 'GoldbachATG.isGoldbachSum_of_prime_sub_two' from BoundedCheck` |
| `goldbachIndexSet_card_eq_goldbachCount` | `CountBound`, `Unordered` | 同 `mem_goldbachIndexSet`（同一对模块） |
| `goldbachCount_five` | `BudgetTight`, `OpenRegion` | 实测同时 import 无冲突（低风险） |

处理原则（沿用审计单）：**不一次性重构 38 个模块**；新模块只 import 规范基座。
`ForwardReduction.lean` 只 `import GoldbachATG.DivisibleRank`，无冲突。
自含拷贝（只 import Mathlib）的既有模块：`DetLower`, `DetUpper`, `KernelBound`, `SpectralPerturb`。
`scripts/audit.ps1` 因上述同名符号而逐模块编译 `#print axioms`，当前覆盖 442/442。

## 3. 建议的统一许可证方案（待人类批准后执行）

1. **根 `LICENSE`**：添加 Apache License 2.0 全文（仓库内 17 个文件已声明 Apache 2.0，是多数口径）。
2. **版权头统一**：每个 `.lean` 文件首行改为 SPDX 双行：
   ```
   Copyright (c) 2026 <版权人>
   SPDX-License-Identifier: Apache-2.0
   ```
   版权人建议统一为仓库所有者 `murongyunye`（或 `YG`）；若要保留 `MathAgent` / `GoldbachATG project`
   作为贡献者署名，可写 `Copyright (c) 2026 murongyunye and contributors`。
   把 `All rights reserved.` 替换为 Apache 2.0 行（`Released under Apache 2.0 license as described in the file LICENSE.`）。
3. **无版权头的 16 个文件**补上同样两行。
4. **GitHub About** 更新为例如：
   `Arithmetic Tensor Geometry approach to Goldbach's conjecture — 40 Lean 4 submodules + root, zero sorry; theory chain on standard 3 axioms, 9 native_decide bounded checks isolated`
5. 可选：`.github/workflows/ci.yml`（Linux `lake build` + `pwsh scripts/audit.ps1` + `native_decide` 边界检查）——本仓库已加入，首次云端运行需观察。

> 以上 1–4 涉及版权归属与许可选择，未自动执行。

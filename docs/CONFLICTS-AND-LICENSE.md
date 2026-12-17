# 版权头、许可证与 import 冲突审计（T-01 落盘）

本文件记录审计交接单 `[T-01]` 的扫描结果与处置。2026-12-17 维护者确认统一方案后，
**已执行**：根 `LICENSE`（Apache License 2.0 全文，取自 https://www.apache.org/licenses/LICENSE-2.0.txt）
与全部 41 个 `.lean` 文件的 SPDX 版权头均已落地（见 §1）。

## 1. 版权头现状（已统一）

全部 41 个文件（根 `GoldbachATG.lean` + 40 个子模块）首部均为：

```lean
/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
```

或版权行并入模块文档注释块开头（如 `BudgetTight.lean`：版权两行后空行接 `# Goldbach …`）。
扫描核对：`Copyright (c) 2026 murongyunye and contributors` 41 处、
`SPDX-License-Identifier: Apache-2.0` 41 处、`All rights reserved` 0 处。

统一前的旧形态（仅存档）：17 个文件 `MathAgent`、1 个 `GoldbachATG` + Apache 行、
3 个 `GoldbachATG` 无 Apache 行、4 个 `YG All rights reserved`、2 个 `GoldbachATG project`、
16 个无版权头；仓库根无 `LICENSE`，README 宣称 Apache 2.0。

## 2. import / 重名冲突（实测，未重构）

| 符号 | 出现模块 | 合并 import 实测结果 |
|---|---|---|
| `mem_goldbachIndexSet` | `CountBound`, `Unordered` | 冲突：`environment already contains 'GoldbachATG.mem_goldbachIndexSet' from Unordered` |
| `isGoldbachSum_of_prime_sub_two` | `BoundedCheck`, `Convolution` | 冲突：`environment already contains 'GoldbachATG.isGoldbachSum_of_prime_sub_two' from BoundedCheck` |
| `goldbachIndexSet_card_eq_goldbachCount` | `CountBound`, `Unordered` | 同 `mem_goldbachIndexSet`（同一对模块） |
| `goldbachCount_five` | `BudgetTight`, `OpenRegion` | 实测同时 import 无冲突（低风险） |

处理原则（沿用审计单）：**不一次性重构 41 个模块**；新模块只 import 规范基座。
`ForwardReduction.lean` 只 `import GoldbachATG.DivisibleRank`，无冲突。
自含拷贝（只 import Mathlib）的既有模块：`DetLower`, `DetUpper`, `KernelBound`, `SpectralPerturb`。
`scripts/audit.ps1` 因上述同名符号而逐模块编译 `#print axioms`，当前覆盖 442/442。

## 3. 已执行与待人类操作

已执行（2026-12-17）：
1. 根 `LICENSE` = Apache License 2.0 全文（`goldbach-atg` 与 `lean-core` 各一份）。
2. 41 个 `.lean` 版权头统一为 `Copyright (c) 2026 murongyunye and contributors` +
   `SPDX-License-Identifier: Apache-2.0`，删除 `All rights reserved.` 与各旧署名。
3. `docs/FORWARD-REDUCTION.md` 补 ZeroSlice 循环性条目；`.github/workflows/ci.yml` 加入。

仍待维护者（需 GitHub 令牌或网页操作）：
- 更新 GitHub About 描述为
  `Arithmetic Tensor Geometry approach to Goldbach's conjecture — 40 Lean 4 submodules + root, zero sorry; theory chain on standard 3 axioms, 9 native_decide bounded checks isolated`
  （`gh repo edit murongyunye/goldbach-atg --description "…"` 或网页 Settings）。
- 观察 CI 首次云端运行日志；若 `lake exe cache get` 因 mathlib 该 commit 无缓存而失败，再调轻量步骤。

# 前向归约与候选桥筛选（ForwardReduction）

本文件记录 2026-12-17 对「ATG 形式化库方向缺口」的处置：`GoldbachATG/ForwardReduction.lean`
的接口设计、已排除的弱假设、三条候选桥的三道闸门（非循环性 / 奇偶性诱饵 / 数值证伪）筛选结果。
强哥德巴赫猜想仍是公开未决问题；这里没有证明它，只把缺口钉成一个可检查的 Lean 字段。

## 1. 方向缺口与归约骨架

库内已有的是「计数 → 秩」：

* `rank_flattenInt_eq (n) : Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) = goldbachCount n`（`DivisibleRank.lean`）；
* `GranularRigidity` / `ModRigidity` / `ErrorTradeoff` / `PhaseMap` 给出 `goldbachCount n ≤ R` 或 `≤ R + K`。

这些都不产生 `goldbachCount n ≥ 1`。`ForwardReduction.lean` 给出逆向读法（全部已证，零 `sorry`）：

| 声明 | 内容 |
|---|---|
| `goldbachCount_pos_iff_rank_pos` | `0 < goldbachCount n ↔ 0 < rank (ℚ化 (flattenInt n))` |
| `goldbachCount_pos_of_rank_pos` | `0 < rank → 0 < goldbachCount n` |
| `isGoldbachSum_of_rank_pos` | `0 < rank → IsGoldbachSum n` |
| `goldbachCount_pos_of_imp_rank_pos` | 对任意 `H : Prop`：`H → (H → 0 < rank) → 0 < goldbachCount n` |
| `ForwardInput n`（`structure : Type`） | 字段 `input : Prop`、`hinput : input`、`bridge : input → 0 < rank (ℚ化 (flattenInt n))` |
| `goldbachCount_pos_of_forwardInput` / `isGoldbachSum_of_forwardInput` | `ForwardInput n → 0 < goldbachCount n` / `→ IsGoldbachSum n` |
| `strongGoldbach_iff_rank_pos` | `StrongGoldbach ↔ ∀ n, 4 ≤ n → Even n → 0 < rank (ℚ化 (flattenInt n))` |

**唯一未证的是 `ForwardInput.bridge`**（算术/解析输入 ⇒ 展平秩 ≥ 1）。它是一个显式结构字段，
不是 `sorry`；任何未来的解析输入 `H` 只要给出 `H → 0 < rank` 即可代入
`goldbachCount_pos_of_imp_rank_pos`。

**循环性警告**：因为 `rank = goldbachCount` 是精确等式，任何**只涉及 `flattenInt` 自身**的
充分条件（某子块行列式非零、某行/列非零、Frobenius 能量 ≥ 1、模 p 非零……）都与结论等价，
属于循环重述。可接受的 `input` 必须来自矩阵之外的素数分布/解析信息。

## 2. 已被库内定理排除的弱假设

| 弱假设 | 排除它的定理 | 说明 |
|---|---|---|
| 三条刚性前提（贴近 / 模 2^q 同余 / 格点分解）足以迫使秩 ≥ 1 | `OpenRegion.lean`（开放区非空 + 刚性下界失效的显式实例） | 三前提全假的相图区域非空，纯局部结构给不出下界 |
| Goldbach 支撑是对角积（shared-label）型支撑 | `SharedLabel.lean`：`goldbach_support_not_sharedLabel_prod`，`a_S = m/n² < 1` | 投影基数恒等式强制 `a_S < 1`，必要条件不可满足 |
| 有限奇异级数主项正性 ⇒ 计数正性 | `SingularSeries.lean`：`main_term_positivity_not_counting`（`goldbachCount 2 = 0 ∧ 0 < c_X ≤ S_X(2)`） | 主项正性与零计数并存 |
| 「零切片」可被局部同余/贴近/格点假设直接排除（无需计数正性） | `ZeroSlice.lean`：`zero_slice_close_absurd`、`zero_slice_not_modCongr`、`zero_slice_zi_permBlock_not_congr`、`zero_slice_pure_grid_close_absurd`、`zero_slice_partition_gap` | 五条排除定理均以 `hp : (goldbachRowSet n).Nonempty` 为前提（等价于 `0 < goldbachCount n`，即结论本身）；`zero_slice_rank_zero` 只给「秩 ≤ 0 ⇒ Zi = 0」的平凡方向。排除零切片所需的最小额外条件就是 `0 < rank (ℚ化 (flattenInt n))` 本身 |

因此 `bridge` 必须携带**能突破奇偶性障碍的全局/解析信息**；当前库没有其已证实例。

## 3. 候选桥闸门表

三道闸门（按任务书）：① 非循环性：`H(n)` 不得直接编码「存在 Goldbach 表示」或「秩 ≥ 1」；
② 奇偶性诱饵：把素数换成奇偶性盲的集合（如 `Ω(m)` 偶的 Liouville 集合）后论证是否仍然成立，
若仍成立且结论为假则淘汰；③ 数值证伪优先：先用 Python 检验定量不等式/衰减斜率，数值即假则淘汰。

| candidate | target_milestone | non_circular | parity_decoy | python_check | status |
|---|---|---|---|---|---|
| C1 逐项主项/误差分离（`M_n(i)=S(n)/(ln i·ln(n−i)) > 1/2` 且逐项误差 `< 1/2` ⇒ 该项为 1） | M1 几乎所有偶数 | PASS | FAIL | FAIL | DROP |
| C2 三元 3-site 张量展平（`r_3(n)>0 ↔ rank(ab\|c 展平) ≥ 1`） | M2 弱哥德巴赫 | PASS | PASS | 仅一致性（`r_3(n)>0` 在 `[7,20001]` 全成立） | DROP（本轮） |
| C3 Chen 型 1+2（`c_12(n)>0`，双线性/筛法误差吸收） | M3 Chen 1+2 | PASS | PASS | 仅一致性（`c_12(n)>0` 在 `[4,20001]` 全成立） | DROP（本轮） |

### C1 为何淘汰（数值 + 奇偶）

* **数值证伪**：脚本 `scripts/screen_candidates.py` 在偶数 `n ≤ 200000` 上计算
  `max_{odd i≥3} S(n)/(ln i·ln(n−i))`。结果：最大值 2.1879（n=6）；**最后一个能超过 1/2 的偶数是
  n = 4620**；样本 `n=1000 → 0.23207`、`n=10000 → 0.17399`、`n=100000 → 0.13918`。
  由于 `S(n) ≲ log log n` 而 `ln 3·ln n` 增长更快，逐项主项 `→ 0`：对一切 `n > 4620`（测试范围内），
  「主项 > 1/2 且误差 < 1/2」的逐项判据不能认证任何一对素数。渐近上更是对所有充分大 n 失效。
* **奇偶性诱饵**：逐项估计只用到筛法型的大小信息（素数计数上界/同余分布），对
  「素因子个数为偶数的集合」这类奇偶盲集合同样成立，而该判据对后者并不给出「存在表示」的结论
  （密度约 1/2 的集合逐项主项更大但仍是筛法不可分辨的诱饵）——论证不能区分素数与其奇偶盲替身，
  按闸门 2 淘汰。
* 失败的项：逐项主项 `S(n)/(ln 3·ln n)` 的 `1/ln n` 衰减；圆法必须走**平均/全局**（弧积分）而非逐项。

### C2 / C3 为何本轮不形式化

* 二者的秩判据只是 `r(n) > 0 ↔ rank ≥ 1` 的等价重述（与 `rank_flattenInt_eq` 同型），
  本身不是新的下界；真正给出正性的是圆法（Vinogradov）或 Chen 的加权筛 + 双线性估计，
  那是数千页级的解析数论，且 ATG 目前没有把它变成更短证明的机制。
* 数值上仅验证了结论在有限范围成立（一致性检查），没有可被证伪的 ATG 特有定量不等式——
  候选桥陈述尚未成形，强行写进 Lean 只会是又一个 `H := 结论` 的循环接口。

## 4. 参考仓已证伪 / 已阻塞路线（MA1–MA11，2026-12-18 调研）

来源：参考仓 `fuck-tecent/goldbach-atg` 的 `ATG.md`（经 GitHub raw 读取原文，逐条核对，
非任务书转述）。该仓工具链为 Lean 4.36.0 / Mathlib `fc4f59e`，本仓为 4.37.0 / `435c53e`；
**参考仓源码本身未在本地编译**，以下结论仅为原文声明 + 其自带 `#print axioms` 记录，
引入任何结论前仍须本地复核。记录目的是避免重复投入已证伪或已证等价的路线。

| 编号 | 出处 | 结论（原文要点） | 对本仓的含义 |
|---|---|---|---|
| **M270** | `ATG.md` §2；`LocalEstimates/EmbeddingRates/Rates.lean:135 rate_abs_log` | `actual_incidence_gain_budget_conflict`：`e·N ≤ r log p ≤ log|A| ≤ δ·N` 且 `δ<e` 不可能——预算不能放在携带 `p^r` 整除性的**同一个非零整数**的阿基米德对数大小上 | 不要设计「同一整数同时供整除性增益和对数预算」的编码；`ErrorTradeoff` 的格点/能量预算必须留在独立量上 |
| **M271** | `ATG.md` §2 | `not_fixedTypeIIHeightGain`：逐点增益命题在 `N=24` 假（`|rawTypeII 24| = 2(log 2)² ≈ 0.9609 > 3/4`，而 `fixedTypeIIHeight 24 ≈ 0.6533 < 3/4`） | 逐点型高度增益不能作为通用桥输入；与 §3 中 C1 的逐项主项判据被数值证伪同类 |
| **M276** | `ATG.md` §2 | `rawTypeIILittleO_iff_nonempty_bombieriInterface`：`gain + bridge + budget` **等价**于未决的 Type-II 估计本身——是重述，不是新路线 | 任何声称「增益 + 桥 + 预算 ⇒ `rawTypeII=o(N)`」的三件套都要先检查是否只是 Type-II 的换名 |
| **M279 / M281** | `ATG.md` §2 | 整数非消失见证的行列式是 `2^e`、`e=mn+1=Θ(N)`，log-size 为 `Θ(N)`；`BombieriTypeIIGain N C ⟺ ‖C.signedValue‖ ≤ C.independentDegree`，`independentDegree ≈ N^{4/5}`，是比 `o(N)` 更强的幂节省 | 不要把该类增益当作 `o(N)` 的弱输入使用；量级不匹配 |
| **MA1 §4** | `ATG.md` §4 | `a=b` 退化：`splitDot f j a a = C(n,j)·splitDot f 0 a a`，所有导数正比于函数值，`PairVanishes f θ a a` 坍缩为 `F(a)=0`；单腿编码没有重数空间 | 任何 ATG 双线性桥必须是真正 `a≠b` 的双线性形式；单腿展平不可用 |
| **MA9** | `ATG.md` §3、§5 | 规定的「两相等特征坐标」支撑使整条 `PairVanishes` 结构因子化为一个二次多项式，消失阶封顶在 **2**；Branch A 框架估计严格弱于同一正交条件直接给出的三角不等式，Branch B 对所有 `n≥3, ε<1` 预算不可行 | 不要把重数消失 `θ·n` 当作该支撑下的增益来源；封顶 2 时框架不产生任何超出直接三角不等式的东西 |
| **MA10** | `ATG.md` §3；`ma10_bridge.lean` | 精确桥右端是**单位限制**和 `T×(N)`；MA1 §5 用原始和 `rawTypeII(N)` 的字面替代在 `N=12` 被核证伪（`R_12 = -(log 2)² ≠ 0`，`T×(12)=0`）。本仓已把该约束抽象为 `GoldbachATG/UnitRestriction.lean`：原始和 = 单位限制和 + 非单位余项，字面替代 ⇔ 余项为零，`N=12` 反例（14 条声明，标准三公理） | 未来若把圆法特征桥接入 `ForwardInput`，算术右端只能是 `T×`，不能是 `rawTypeII`；见 `UnitRestriction.lean` |
| **MA11 / MA11.1** | `ATG.md` §7 起 | 初始「一致性义务为假」的宽泛宣称已**撤回**；保留的是核证的压缩下界引理与 `budget_absurd` 预算不等式，MA11.1 给出修正后的两引理拆分与残存的条件式预算阻塞。`MA11-B3` 的 `TP`-包含仍为显式前提（此条为参考仓声明，未本地复核原文） | 不要把 MA11 当作「不存在可用拷贝数」的已证结论；残存阻塞是有条件的 |

MA1–MA11 全线的共同边界：这些障碍都在**圆法 / 特征求和**框架内，与本仓 ATG 展平秩主线的
`ForwardInput.bridge`（算术/解析输入 ⇒ 秩 ≥ 1）互补而非重合。本仓不引入 DirichletCharacter /
vonMangoldt / GRH-30 万行子目录；可借鉴的是「哪些编码被证伪、桥右端必须单位限制、重数支撑封顶」
这类接口约束，已分别落到 §3 闸门表与本小节。

## 5. 复现

```pwsh
# 构建与审计（在仓库根目录）
$env:DOTNET_EnableDiagnostics = "0"
.\.toolchain\lean-4.37.0-windows\bin\lake.exe build GoldbachATG.ForwardReduction
.\scripts\audit.ps1
# 候选数值筛选（任意 Python 3.10+）
python scripts\screen_candidates.py --limit 200000 --ternary-limit 20001
```

数值输出摘要（2026-12-17）：

```
== C1 ==  range even n in [4, 200000]
max over range: 2.1879 at n = 6
largest n with some entry >= 1/2: 4620
  n=     10: max entry main term=0.82348
  n=    100: max entry main term=0.35028
  n=   1000: max entry main term=0.23207
  n=  10000: max entry main term=0.17399
  n= 100000: max entry main term=0.13918
== C2 ==  checked 9998 odd n in [7, 20001]; minimum r_3(n) = 3 at n = 7; all positive: True
== C3 ==  even n in [4, 20001]; minimum c_12(n) = 1 at n = 4; all positive: True
```

## 6. 结论与下一步

**单一最高杠杆瓶颈**：从算术/解析输入到 `rank (ℚ化 (flattenInt n)) ≥ 1` 的桥不存在；
纯矩阵内部判据全部循环，局部同余/刚性/奇异级数正性已被 `OpenRegion`/`SharedLabel`/`SingularSeries` 排除，
逐项主项判据被数值证伪（`n > 4620` 即失效）。

**下一步**：以 M2（三元）为试验台，先把「副弧/主弧分解 ⇒ `rank ≥ 1`」写成一个显式定量假设
（如 `|E|` 的 `L²` 界严格小于主项响应），在 Lean 中只证「定量假设 ⇒ 秩 ≥ 1 ⇒ `IsTernaryGoldbachSum n`」
的条件归约，再检验 ATG 表述是否比 Vinogradov 圆法多出任何可证内容；若不能，如实记录为负面结论。

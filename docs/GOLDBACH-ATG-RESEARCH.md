# 哥德巴赫猜想 × 算术张量几何（ATG）——资料梳理与形式化推进报告

生成日期：2026-12-15（Asia/Shanghai）
工作区：`C:\Users\13005\Desktop\数学-老师`
Lean 工程：`MathAgent-Local\lean-core`（Lean 4.37.0 正式版，mathlib rev `0c200c9b54fe785fbaeea52be8f47c60245788bc`）
形式化文件：`MathAgent-Local\lean-core\GoldbachATG.lean`（181 行，`lake env lean GoldbachATG.lean` exit=0，16.7s，无 sorry）

---

## 一、work 目录「算术张量几何」资料清单

| 文件 | 大小 | 说明 |
|---|---|---|
| `C:\Users\13005\Downloads\work\算术张量几何.pdf` | 2,873,401 B | ATG 正式稿 |
| `算术张量几何（更适合大一宝宝阅读的版本）.pdf` | 1,872,413 B | 导论读本《算术张量几何导论：从共享指标到跨赋值逼近》 |
| `算术张量几何配套练习册.pdf` | 689,679 B | 习题 |
| `atg-study.html` | 1,113,706 B | 网页版学习材料 |
| 已提取文本：`C:\Users\13005\Desktop\数学-老师\atg-study-text.txt` | 766,556 B（370 行，单行最长 ~71,291 字符） | 全文检索用 |
| 已抽取章节：`C:\Users\13005\Desktop\数学-老师\atg-ch12-15.txt` | 25,965 字符 | 第 12–15 章 |

**关键事实（全文检索）**：atg 文本中「哥德巴赫 / 哥猜 / Goldbach」出现 **0 次**；「黎曼」出现 21 次。ATG 原文的直接目标包括 Schanuel 猜想、黎曼猜想、abc 猜想、Beal 猜想、Mumford–Tate、Hodge 类等，**并不包含哥德巴赫猜想**。因此「用 ATG 证哥德巴赫」是一条需要自行搭建接口的研究路线，不能直接引用 ATG 定理。

### 读本核心架构（与形式化相关的部分）

- 第 0 章：向量/基/线性映射、张量积、内积范数凸包、误差位数对数、数域绝对值高度、凸包半周长 `Δ = ½∫₀^π width(u)du`。
- 第 1 章「共享指标几何」：局部限制、半周长 `Δ`、权重 `w(Y)=Σ_ν Δ(I_ν) log d_ν`、共享指标张量 `D_I(d)=Σ_j ⊗_{x∈I} e_j`、**展平秩（flattening rank）/ 割秩**。
- 第 2 章：谱泛函与双误差，`Y=Z+G+L`，2 进分解 `b=ν₂(分子)`，格点 `G=2^q round(A/2^q)`，区间宽度、`δ_R` 界（式 2-1..2-3、2-7..2-10）。
- 第 3 章：稳健割秩界 `R ≥ (1−ε²) r · [q−log(1+ε/√(1−ε²))]/(q+b)`，精细熵界 `θ[w−℘(Z)] ≤ αK_L+βK_G+Δh`，`θ=1−α−β>0`。
- 第 4 章：跨赋值、向量/嵌入/乘积公式。第 6 章：黎曼猜想。第 13 章：实指数域可判定性。第 14 章：有效估计与算法（abc、有效截断沃伊塔、高度 `log c`、`Q=c/rad(abc)^{1+ε}`、乘子 `3^m`）。第 15 章：从已知结论到开放问题（霍奇类、Mumford–Tate、周期矩阵、阿贝尔簇）。

**对「证哥德巴赫」的直接含义**：ATG 的强项是「带共享指标的离散结构 → 展平矩阵/割秩下界」与「跨赋值误差控制」两类工具；哥德巴赫的可证部分应当是**把 Goldbach 计数/奇偶函数写成张量对象，得到可验证的秩/下界/转移定理**，而把「最终证出猜想」作为长期目标，诚实标注目前强哥德巴赫仍是开放问题。

---

## 二、GitHub 上哥德巴赫相关猜想与证明进展（截至 2026-12-15 检索）

来源均为仓库 README / 源码直读（raw.githubusercontent.com）。

| 仓库 | 内容 | 状态 |
|---|---|---|
| `sthubbar/goldbach-lean`（Hubbard Lean Lab） | 形式化 Wu 2008、Heath-Brown 1985（Siegel–Walfisz、almost-all binary Goldbach、Vinogradov 三素数）、Granville 2007（RH ⇔ Goldbach 平均估计）、Romanov 1934、Mann 1942、Brun 1919、Schnirelmann 1933（≤30772 素数）、Bombieri–Vinogradov 1965、Rényi 1948（p+m，Ω(m)≤8） | 已证条件的 Lean 形式化；README 明言 **猜想仍开放，仓库不声称证明** |
| `calr3/ternary-goldbach` | Helfgott 三元哥德巴赫完整 Lean 4 形式化，无 sorry；两条已发表数值假设 `PlattGRH`（RH 到 10⁸）、`BinaryGoldbachInput`（binary Goldbach 到 4×10¹⁸）；`ternary_goldbach_large_of_hypotheses` 对 n≥10²⁷ 不需 binary Goldbach | **三元弱猜想已证**（Helfgott 2013 / Harald Helfgott + Platt，Lean 化） |
| `ryzfsu/goldbach-1plus1.75-theorem` | Ruiyi Zhang：`N = p + rq`，`r=1` 或素数，`r≤q^{3/4}`（称为 (1+1.75)）；13 个带符号行估计 + switched upper bound；`D_B > 1.9670889034896913…`，`c_{K2,G0}I(b) < 1.9668599491784240…`，margin > 0.000228954311267289…；依赖 Siegel–Walfisz（阈值可能非有效） | 最新 1+1.75 型成果，待评审 |
| `imzhou/goldbach-conditional-formalization` | 刘建亚/李嘉敏 2026-11 “A Conditional Proof of the Goldbach Conjecture”，方向 1（Hardy 空间紧自伴算子谱方法）；显式假设 GRH 级解析前提；无 sorry，标准公理，`#print axioms` 洁净 | **条件证明**（依赖解析大前提，不是无条件证明） |
| `Goldbach-Proofs/binary-goldbach-chowla` | Corrádi–Kátai 猜想二元形式化（`S_λ(N)=o(N)`、`S_μ(N)=o(N)`），依赖 vendored Dirichlet GRH `New.grh`；MIT 短 GRH 验证记录；Karalis–Cleveland K1/K3 手稿时间线 2026-12-04/05/06 | 条件/猜想性形式化 |
| `goldbach-proofs-resources/goldbach-grh-circle-toolkit` | 纯 Mathlib Lean 4.36.0 工具库 + GRH 显式界（c∈(1074,2866)×10⁻⁹、75 分钟 GRH 内核预算）；主平台 `CGandGameEngineLearner/goldbach-proofs`；GRH 显式界入口 `New.Main`、`RhSchoenfeldPsi`→`ExplicitPsiSubTheta`/`RhThetaBound`→`MertensAbelBridge` | 工具/显式界库 |
| `Astra-Sydney/goldbach-lean` | Lean 4.20.0，零外部依赖：Mann–Dyson、Schnirelmann 加法基、欧几里得引理、Lucas 素性、Pratt 证书；内核认证素数 10⁹+7、10¹²+39、Mersenne 2⁶¹−1、4×10¹⁸+2=211+3999999999999999791 | 计算证书/基础引理 |
| `qubyyang/AI4Math` | Lean 4.36.0，253 证明 / 94,384 行；含 Goldbach 项目 67 条合并证明 22,745 行；0 sorry | 汇总形式化库 |

### 已证 / 未证 归纳

**已经证明（无条件）**：
1. **弱哥德巴赫（三元）猜想**：每个 ≥7 的奇数是三个素数之和（Helfgott 2013；Lean 形式化见 `calr3/ternary-goldbach`）。
2. **陈景润 1+2（1966/1973）**：每个充分大的偶数是素数 + 至多两个素数之积（`IsChenSum` / `ChenTheorem`；已在本文件定义，未形式化完整解析证明）。
3. **Rényi 1948**：每个充分大的偶数是素数 + 一个 Ω≤8 的数。
4. **几乎处处的 binary Goldbach**（Heath-Brown 1985 等）：除去密度 0 的偶数集合，其余都是两个素数之和。
5. **小范围计算验证**：二元 Goldbach 对至 4×10¹⁸（Oliveira e Silva 等）成立；Lean 内核可验证任意有限范围（本文件 `goldbach_up_to_2002` 示例）。
6. **各类显式界/等价关系**：Granville 2007 给出 RH ⇔ Goldbach 平均估计的等价；Schnirelmann 加法基、Mann 定理等。
7. **条件结果**：在 GRH / Hardy 空间谱前提等假设下存在「条件证明」（`imzhou` 仓库 2026-11），不是无条件进展。
8. **新近 (1+1.75) 型结果**（`ryzfsu`）：`N=p+rq`, `r≤q^{3/4}`——在陈景润 1+2 与二元 1+1 之间的一步，依赖 Siegel–Walfisz。

**仍未证明（开放）**：
1. **强哥德巴赫猜想（二元 1+1）**：每个 ≥4 的偶数是两个素数之和——至今没有任何无条件证明；上述仓库都明确标注不声称证明。
2. 陈景润 1+1.5 型（素数+半素数→素数+素数）的最终闭合。
3. 与黎曼猜想的关联：RH 本身仍是开放问题；mathlib 中与 RH 相关的形式化只有 Lucas–Lehmer 素性检验（`Mathlib/NumberTheory/LucasLehmer.lean`）等无关工具，没有 RH 证明。RH 只是哥德巴赫的**研究方向**（Granville 等价、谱方法、显式 GRH 工具），**不是哥德巴赫的子命题也不是已证前提**。

**与 1+2 的关系**：陈景润定理是哥德巴赫最著名的部分进展（1+2），但它不蕴含 1+1；从 1+2 到 1+1 的差距是筛法中的「奇偶障碍」，没有已知的无条件跨越手段。本工程把 `ChenTheorem` 作为已证（外部）定理陈述保留，作为未来形式化的目标之一。

---

## 三、已建立的 Lean 形式化脚手架（`GoldbachATG.lean`）

1. **定义**：`IsGoldbachSum`、`StrongGoldbach`、`IsTernaryGoldbachSum`、`TernaryGoldbach`、`IsChenSum`、`ChenTheorem`。
2. **小实例**：`goldbach_four/six/eight/ten`（内核 `norm_num` 证明）。
3. **计算核验**：`hasGoldbachWitness`、`goldbachCheck`、`isGoldbachSum_of_witness`、`goldbach_verified_upto_2002`（`native_decide`）、`goldbach_up_to_2002`（4..2002 全部偶数）。
4. **ATG 展平核心**：`SharedLabel`、`diagMat`、`constRow`、`sharedLabel_constRow`、`diagMat_const_rows_linearIndependent`（`d` 个常值行线性无关 ⇒ 割秩 ≥ d，无 sorry）。
5. **Goldbach 计数**：`goldbachCount`、`goldbachCount_pos_iff`、`goldbachCount_twenty`（=4）。

### 编译教训（已解决）
- `Matrix.row` 展开需 `Matrix.row_apply`；`simp only` 前要 `classical`。
- 依赖 `Decidable` 实例的 `if` 表达式不能用 `if_pos/if_neg` 直接 rewrite；抽出独立谓词 `SharedLabel` + 等价引理 `sharedLabel_constRow` 后解决。
- `import Mathlib.LinearAlgebra.LinearIndependent` 无 olean，应导入 `.Lemmas`。
- `Finset.card_pos` 不适用于 `List` 计数，用 `List.length_pos_iff_exists_mem`。

---

## 四、下一步（ATG–Goldbach 接口的实际推进点）

1. **把 Goldbach 表示计数写成张量**：定义素数指示向量 `P : Fin N → ℝ`，Goldbach 有序对数 = 卷积 `(P * P)(n)`；形式化「`goldbachCount n > 0` 恰是卷积系数非零」，与 ATG 的共享指标张量/展平矩阵语言对接（割秩下界框架已具备）。
2. **奇偶性的张量刻画**：`StrongGoldbach` 只涉及偶数 `n`，形式化偶数集合上的卷积非零；把奇偶性 `b = ν₂(...)`（ATG 第 2 章 2 进分解）形式化为关于 `n` 的简单引理。
3. **从 ATG 的错位误差/秩界中提取可证命题**：把「共享指标张量的展平秩下界」推广到素数指示向量的卷积矩阵，给出「若某个有限域上 Goldbach 卷积矩阵的秩满足下界，则存在表示」一类有限命题（小心：这只是有限范围的命题，不声称推出无限猜想）。
4. **诚实边界**：强哥德巴赫至今开放；任何「证出」声明必须给出无 sorry、无未声明公理（`#print axioms` 仅含 `propext`/`Classical.choice`/`Quot.sound`）的 Lean 证明。当前工程是**脚手架 + 可验证片段**，不是哥德巴赫证明。

---

## 六、2026-12-16 新增形式化模块（Lean 4.37.0 正式版 / mathlib 0c200c9b）

均在 `MathAgent-Local/lean-core/GoldbachATG/`，`lake build` 通过（6657 jobs），无 `sorry`，`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

### 6.1 `LocalSupport.lean` —— ATG 局部限制接口（第 1 章「局部限制」形式化）
- `mirror (n) (p : Fin (n+1)) := ⟨n - p, _⟩`，`mirror_involutive`、`eq_mirror_iff`、`mirror_fixed_iff (mirror n p = p ↔ 2*p = n)`。
- `localPrimeRows n S := S.filter (fun p => Prime p ∧ Prime (n-p) ∧ mirror n p ∈ S)`，`mirror_mem_localPrimeRows`（局部集合在镜像下封闭）。
- `goldbachBlock n S : Matrix {p // p ∈ S} {q // q ∈ S} ℝ := (goldbachFlatten n).submatrix Subtype.val Subtype.val`。
- 核心定理 `rank_goldbachBlock_local (n) (S) : Matrix.rank (goldbachBlock n S) = (localPrimeRows n S).card`；
  `rank_goldbachBlock_univ : Matrix.rank (goldbachBlock n univ) = goldbachCount n`（`S = univ` 恢复全局秩定理）。
- 意义：对任意有限窗口 `S`，局部子矩阵的秩精确等于窗口内「两端都落在窗口」的素数对数——这是 ATG「局部限制 / 短区间秩」在 Goldbach 展平矩阵上的确切形式。

### 6.2 `Unordered.lean` —— 有序计数 → 无序计数的奇偶归约
- 集合：`goldbachUnorderedIndexSet n := (goldbachIndexSet n).filter (p ≤ n-p)`、`goldbachStrictIndexSet n := filter (p < n-p)`、`goldbachDiagIndexSet n := filter (p = n-p)`；计数 `goldbachUnorderedCount`、`goldbachDiagCount`。
- 分解：`goldbachIndexSet_eq_strict_union_image_union_diag`（有序集 = 严格代表 ∪ 镜像 ∪ 对角线）、`strict_image_card`、`strict_disjoint_image`、`strict_image_disjoint_diag`。
- 计数恒等式：
  - `goldbachCount_eq_two_mul_strict_add_diag : goldbachCount n = 2 * |strict| + diag`
  - `goldbachCount_add_diag : goldbachCount n + goldbachDiagCount n = 2 * goldbachUnorderedCount n`
  - `goldbachDiagCount_le_one : goldbachDiagCount n ≤ 1`
  - `goldbachCount_eq_two_mul_unordered_of_odd (hn : Odd n) : goldbachCount n = 2 * goldbachUnorderedCount n`
- 与猜想：`goldbachUnorderedCount_pos_iff : 0 < goldbachUnorderedCount n ↔ IsGoldbachSum n`；
  `strongGoldbach_iff_unordered_count_pos : StrongGoldbach ↔ ∀ n, 4 ≤ n → Even n → 0 < goldbachUnorderedCount n`。
- 意义：把强哥德巴赫从「有序对计数」化到「无序表示数」，并显式分离对角线 `2p = n` 项（偶数 `n` 时唯一可能对角是 `n = 2p`，即 `n` 为两倍素数）。这是后续「无序表示数下界」与 ATG 误差项对接的接口。

### 6.3 仍然开放的缺口（诚实边界）
- 目前所有模块只给出「秩 / 计数 / 奇偶 / 卷积」的等价与恒等式，**没有**给出 `∀ n ≥ 4 偶, goldbachUnorderedCount n > 0` 的下界估计；后者正是强哥德巴赫本身。
- ATG 的稳健割秩下界（式 3-1）与 2 进双误差界（式 2-6）要产生非平凡结论，需要输入「素数指示向量的谱/展平矩阵误差受控」——目前本地没有关于素数分布的足够强的显式下界，也没有已验证的解析数论形式化可导入（mathlib 无 Goldbach/RH 形式化）。
- 下一步可选方向：(i) 把 `LocalSupport` 的局部秩与 `Unordered` 的计数组合出「短区间内无序表示数 > 0 的有限充分条件」；(ii) 为 `goldbachUnorderedCount` 建立模小素数（2,3,5）的筛法恒等式；(iii) 把 ATG 的 `Δ`（凸包半周长）与展平秩的关系在有限集上形式化。

### 6.4 `Spectral.lean` —— 展平矩阵的行和、平方和与平方迹（2026-12-16 新增）
- 矩阵元取值：`goldbachFlatten_apply_eq_one_iff : goldbachFlatten n p q = 1 ↔ p + q = n ∧ Prime p ∧ Prime q`；`goldbachFlatten_entry_zero_or_one`、`goldbachFlatten_sq_entry (M p q)^2 = M p q`（0/1 矩阵）。
- 行和恒等式：`goldbachFlatten_row_sum : ∑ q, M p q = if Prime p ∧ Prime (n-p) then 1 else 0`（每行至多一个非零元，因为 `q` 被 `q = n - p` 唯一确定）；由此 `sum_goldbachFlatten_row_sum : ∑ p, (if Prime p ∧ Prime (n-p) then 1 else 0) = goldbachCount n`。
- Frobenius 平方和：`goldbachSqSum_eq_goldbachCount : ∑ p, ∑ q, (M p q)^2 = goldbachCount n`——矩阵元平方和（Frobenius 范数平方）等于有序表示数，也等于矩阵秩（与 `rank_goldbachFlatten` 呼应）。
- 平方矩阵：`goldbachFlatten_mul_self_diag : (M*M) p p = primeIndicator p * primeIndicator (n-p)`（对角元 0/1）；`goldbachFlatten_mul_self_offdiag : p ≠ q → (M*M) p q = 0`（`M*M` 是对角矩阵，因为 `M` 的每行/列至多一个非零元）；`goldbachFlatten_mul_self_trace : trace (M*M) = goldbachCount n`。
- `goldbachCount_add_diag_eq_two_mul_unordered`：`有序计数 + 对角计数 = 2 × 无序计数`。
- 对角迹：`goldbachFlatten_trace : trace (goldbachFlatten n) = goldbachDiagCount n`（对角元为 1 ⇔ `p` 为素数且 `2p = n`）；`goldbachFlatten_trace_add_mul_self_trace : trace M + trace (M*M) = 2 × goldbachUnorderedCount n`。这闭合了「迹 ↔ 对角计数 ↔ 无序计数」的链条。
- 编译：`lake build GoldbachATG.Spectral` OK（6646 jobs）；公理审计 `goldbachFlatten_trace`、`goldbachFlatten_trace_add_mul_self_trace`、`goldbachSqSum_eq_goldbachCount`、`goldbachFlatten_mul_self_trace`、`goldbachFlatten_row_sum` 仅 `propext`、`Classical.choice`、`Quot.sound`；无 `sorry`。

### 6.5 `Residue.lean` —— 模 6 剩余类结构（2026-12-16 新增，原创结构引理）

自行证明的初等结构引理（不依赖外部现成定理，只用 Mathlib 素数/模运算原语）：

- `prime_mod_six`：素数 `p` 满足 `p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5`。
- `goldbachDiagCount_eq_of_even`：对偶数 `n`，`goldbachDiagCount n = if Nat.Prime (n/2) then 1 else 0`。
- `goldbachCount_parity_eq_diag`：`goldbachCount n % 2 = goldbachDiagCount n % 2`。
- `goldbachCount_even_of_mod6_zero`：`n` 偶数、`n % 6 = 0`、`n > 6` ⇒ `Even (goldbachCount n)`。
- `goldbachCount_odd_iff_half_prime`：`n` 偶数且 `n % 6 ∈ {2,4}` ⇒ `Odd (goldbachCount n) ↔ Prime (n/2)`。
- `goldbachCount_eq_sum_residue`：按模 6 余类做 fiberwise 分解：`goldbachCount n = ∑ r ∈ range 6, |{p∈Index n | p%6=r}|`。
- `goldbachResidue_one_card_eq_five`：`n % 6 = 0` 时镜像 `p ↦ n - p` 给出余类 1 与余类 5 的等势。
- `residue_of_mod6_zero`：`n % 6 = 0`、`n > 6`、`p` 与 `n-p` 素数且 `p ≤ n` ⇒ `p % 6 ∈ {1,5}`；由此
  `goldbachResidue_other_empty`（余类 0,2,3,4 为空）与 `goldbachCount_eq_two_mul_residue_one`（`n ≡ 0 mod 6, n>6` 时 `goldbachCount n = 2 * |{p∈Index n | p%6=1}|`）。
- 编译：`lake env lean GoldbachATG\Residue.lean` exit=0 无警告；`lake build GoldbachATG.Residue` OK；公理审计 8 条主定理均仅 `[propext, Classical.choice, Quot.sound]`，无 `sorry`。
- 说明：这些是「表示的对称性/模 6 奇偶结构」的结构性成果，属于本项目自行建立的自含引理体系；它们不包含对 `goldbachUnorderedCount n > 0`（强哥德巴赫）的下界估计。

### 6.6 `RobustCutRank.lean` —— ATG 稳健割秩界的 Goldbach 特例（2026-12-16 新增，原创）

对应教材第三章 §1「稳健割秩界」（`thm:robust-cut-rank`）在 `goldbachFlatten n` 上的无整除（`G = 0`）核空间版本：教材的界是 `R ≥ (1−ε²) r (q − log₂(1+ε/√(1−ε²)))/(q+b)`，其 `(1−ε²)` 因子来自「核空间向量被误差矩阵压短」，本模块把这一步独立形式化并给出 `ε < 1` 的离散阈值版本。

- `mirror_mem_goldbachRowSet`：素数行集合 `goldbachRowSet n` 在镜像 `p ↦ n − p` 下封闭。
- `goldbachBlock_row_eq_indicator`：局部块 `goldbachBlock n S` 的素数行是指标向量 `1_{y = mirror n x}`。
- `goldbachBlock_rowSet_mulVec`、`goldbachBlock_rowSet_mulVec_sq_sum`：在 `S = goldbachRowSet n` 上，`P = goldbachBlock n S` 乘以向量就是按对合 `mirrorRowEquiv n` 置换坐标，故 `‖P v‖² = ‖v‖²`（`P` 是正交置换矩阵）。
- `goldbachCount_le_rank_of_close`：对任意实矩阵 `A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ`，若平方 Frobenius 距离 `∑ p, ∑ q, (A p q − goldbachFlatten n p q)² < 1`，则 `goldbachCount n ≤ Matrix.rank A`。证明：令 `E = A|_S − P`，平方和不超过全矩阵平方和（`< 1`），由 Cauchy–Schwarz（`Finset.sum_mul_sq_le_sq_mul_sq`）得 `‖E v‖² ≤ ‖E‖_F² ‖v‖² < ‖v‖²`，故 `(P + E) v = 0 ⇒ ‖v‖² = ‖P v‖² = ‖E v‖² < ‖v‖² ⇒ v = 0`，`det B ≠ 0`，`rank B = |S| = goldbachCount n`，再由 `Matrix.rank_submatrix_le` 得 `rank B ≤ rank A`。
- 与教材的接口：教材定理中 `q, b` 对应条目分母 `2^b` 与整除精度 `2^q` 的格点误差 `G`；本模块取 `G = 0`（无整除误差）、`ε < 1`，只保留「误差矩阵把核空间向量压短」这一核心步骤。带整除误差 `q/(q+b)` 的完整版本已由 6.7–6.10 的格点秩下界与本节 6.11 的 Goldbach 实例化完成。
- 编译：`lake env lean GoldbachATG\RobustCutRank.lean` exit=0 无警告；`lake build GoldbachATG.RobustCutRank` OK（6646 jobs）；公理审计 `goldbachCount_le_rank_of_close`、`goldbachBlock_rowSet_mulVec_sq_sum`、`mirror_mem_goldbachRowSet`、`goldbachBlock_row_eq_indicator` 均仅 `[propext, Classical.choice, Quot.sound]`。
- 边界：这是「秩的稳定性」引理，与强哥德巴赫的下界无直接蕴含；它把 ATG 的稳健割秩工具接到哥德巴赫展平矩阵上，供后续「格点近似 + 秩矛盾」路线调用。

### 6.7 `DetLower.lean`（原 `DivisibleRank.lean` 的整除刚性内容）—— ATG 稳健割秩界的整除刚性引理（2026-12-16 新增，原创；2026-12-17 断环后迁至 `DetLower.lean`）

> **2026-12-17 迁移记**：本节的 `det_add_divisible_of_rank_le` / `natAbs_det_ge_of_rank_le` 现位于自含模块 `GoldbachATG\DetLower.lean`（只 import Mathlib），`RankBound.lean` 改 import 它；`DivisibleRank.lean` 被重写为「格点相图」模块（见 §6.13）。下面 6.8–6.12 的定理与证明不变，仅 import 链改变。原因：`DivisibleRank → GridGoldbach → RobustCutRank → RankBound → DivisibleRank` 形成 import 环，`lake build` 失败。断环方案：① 新建 `DetLower.lean` 重证两定理；② `RankBound` 改 import `DetLower`；③ `flattenInt`/`flattenInt_cast`/`rank_flattenInt_le` 从 `GridGoldbach` 挪到 `Spectral` §5；④ `DivisibleRank` 改 import `Spectral` + `RobustCutRank`。新依赖链：`DetLower → RankBound → RobustCutRank → GridGoldbach`，`Spectral ← flattenInt 家族`，`DivisibleRank ← Spectral + RobustCutRank`，无环。

对应教材第三章 §1 证明的第③步（子式整除下界）：`|det| ≥ 2^{q(s−R)−bR}` 的代数核心。本模块取 `b = 0`（无格点分母）、`q = N`，把「H 全部条目被 2^N 整除 ⇒ det(Z+H) 被 2^{N(s−R)} 整除」独立形式化。

- `det_add_divisible_of_rank_le`：`Z, H : Matrix (Fin s) (Fin s) ℤ`，`∀ i j, (2^N : ℤ) ∣ H i j`，`Matrix.rank (Z.map (fun z => (z : ℚ))) ≤ R` ⇒ `(2^(N·(s−R)) : ℤ) ∣ (Z + H).det`。
  证明四步：(1) `MultilinearMap.map_sum`（`detRowAlternating.toMultilinearMap`）按行分裂 `det (Z+H)` 为 `∑ r : Fin s → Fin 2, det(行选择矩阵)`；(2) 每个分裂项 = `(2^N)^j × 整数行列式`（`j = |{i | r i ≠ 0}|` 取自 H 的行数，用 `Matrix.diagonal` 左乘实现行放大，`det_mul + det_diagonal`）；(3) 若 `s−R > j`（即取自 Z 的行数 `s−j > R`），令 `F = Tᶜ`（取自 Z 的行指标集，`|F| = s−j > R`），则该分裂项的整数行列式为零：否则映射到 ℚ 后 `det ≠ 0 ⇒ 行线性无关`（`linearIndependent_rows_of_det_ne_zero`），经 `LinearIndependent.comp`（`Subtype.val` 单射）与行族转换得 `F` 上的行无关，`LinearIndependent.rank_matrix` 给 `rank = |F|`，而它是 `(Z.map cast).submatrix Subtype.val id` 的秩 ≤ `rank (Z.map cast) ≤ R`（`Matrix.rank_submatrix_le`），矛盾；(4) 剩余项都含因子 `2^{N(s−R)}`，求和即得。
- `natAbs_det_ge_of_rank_le`：同条件下若 `det (Z + H) ≠ 0`，则 `2^(N·(s−R)) ≤ |det (Z + H)|`（`Int.natAbs_dvd_natAbs`）。这正是「下界 × 上界 ⇒ 秩下界」所需形状：后续接奇异值/Frobenius 上界 `|det| ≤ (1+ε√(r/s))^s` 后即可解出 `R` 的下界。
- 编译：`lake env lean GoldbachATG\DivisibleRank.lean` exit=0 无警告；`lake build GoldbachATG.DivisibleRank` OK（3834 jobs，增量）；公理审计 `det_add_divisible_of_rank_le`、`natAbs_det_ge_of_rank_le` 均仅 `[propext, Classical.choice, Quot.sound]`。
- 边界：这是 ATG 证明机器的一个通用代数引理（任意整数矩阵，未接 Goldbach）；完整稳健割秩界还需要：格点分母 `2^b` 版本（子式按行展开时同时携带 `2^{-b}` 因子）、Frobenius 误差下的奇异值上界（`|det| ≤ (1+ε√(r/s))^s`，Mathlib 无现成 Hadamard 界，需经 Gram 矩阵特征值 AM–GM 自证）、以及块分解摊误差步骤。这些列为下一步形式化目标。

### 6.8 `DetUpper.lean` —— 行列式上界（AM–GM / 奇异值步骤）（2026-12-16 新增，原创）

对应教材第三章 §1 证明的第④步（子式奇异值上界）的代数核心。取平方形式避开 `s/2` 次方根与奇偶问题：以 `det M ^ 2 ≤ ((∑ i ∑ j M i j²)/s)^s` 代替 `|det M| ≤ (∑ M i j²/s)^{s/2}`。

关键点：Mathlib 无现成 Hadamard 行列式界、无 unweighted AM–GM，两条均自证。

- `prod_le_pow_sum_div_card`：非负实数的 unweighted AM–GM，`∏ z i ≤ ((∑ z i)/s.card)^s.card`。证明：从加权 AM–GM（`Real.geom_mean_le_arith_mean_weighted`）取均匀权重 `1/s.card`（和为 1）得 `∏ z^{1/s.card} ≤ 均值`，再用 `pow_le_pow_left₀` 把两边同时升到 `s.card` 次幂；`∏ z^{1/k} ^ k = ∏ z` 由 `Finset.prod_pow` + `(x^{1/k})^k = x`（`← Real.rpow_mul` 后指数化简）完成；`s.card = 0` 时两边均为 1。
- `det_sq_le_pow_sum_sq_div_card`：任意实方阵 `M`，`M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2)/(card)) ^ card`。证明链：`Mᵀ·M` 半正定（`Matrix.posSemidef_conjTranspose_mul_self`，ℝ 下 `ᴴ = ᵀ`）⇒ 特征值非负（`posSemidef_iff_eigenvalues_nonneg`）⇒ `∏特征值 = det(Mᵀ·M) = det M²`（`det_eq_prod_eigenvalues`）⇒ `∑特征值 = trace(Mᵀ·M) = ∑ i ∑ j M i j²`（`trace_eq_sum_eigenvalues` + 对角元展开）⇒ 对特征值用 AM–GM。
- 与 6.7 的对接计划：`natAbs_det_ge_of_rank_le`（下界 `2^{N(s−R)} ≤ |det|`）与本模块上界（`det² ≤ (F²/s)^s`，`F² = ∑∑ M i j²`）平方域内比较，解出 `R` 的显式下界；再接 `RobustCutRank` 的核空间步骤（`s ≥ (1−ε²)r`）与 `rank_goldbachFlatten`（`r = goldbachCount n`）。
- 编译：`lake env lean GoldbachATG\DetUpper.lean` exit=0；`lake build GoldbachATG.DetUpper` OK（5686 jobs，增量）；公理审计 `prod_le_pow_sum_div_card`、`det_sq_le_pow_sum_sq_div_card` 均仅 `[propext, Classical.choice, Quot.sound]`。

### 6.9 `RankBound.lean` —— 二进格点行列式下界（教科书指数 2^{q(s−R)−bR}）（2026-12-16 新增，原创）

把 6.7 的整数刚性升级到实矩阵格点形式，对应教材第三章 §1 定理 2.1 的第③步完整形态（`Z ∈ 2^{-b}ℤ` 分母 + `G ∈ 2^qℤ` 整除同时出现）。

- `abs_det_ge_of_grid`：设 `Zr` 条目在格点 `2^{-b}ℤ` 上（即 `Zr = Zi / 2^b`，`Zi` 整数矩阵）、`Gr = 2^q Ki` 为整除误差、`Zr + Gr` 可逆、格点部分秩 ≤ R，则 `(2:ℝ)^((q+b)·(s−R)) ≤ (2:ℝ)^(b·s) · |det(Zr+Gr)|`。
- `abs_det_ge_pow_of_grid`：加 `R ≤ s` 与 `b·R ≤ q·(s−R)`，得 `(2:ℝ)^(q·(s−R)−b·R) ≤ |det(Zr+Gr)|` —— 教科书精确指数。恒等式链：`(q+b)(s−R) = q(s−R) + (b·s − b·R)`（`Nat.add_mul` + `Nat.mul_sub`），再拆 `2^{b·s} = 2^{b·s−b·R} · 2^{b·R}` 取公因子消去。
- 证明骨架：① 逐项重标度 `det(Zi + 2^{q+b}·Ki)` 的 cast 等于 `(2:ℝ)^{b·s} · det(Zr+Gr)`（`RingHom.map_det` + `mapMatrix/map` rfl 桥 + `det_smul`，入口级用 `mul_div_cancel₀` 清分母）；② 可逆性经该恒等式从实矩阵传回整数矩阵（`mul_eq_zero` + `pow_ne_zero`）；③ 对整数对用 `natAbs_det_ge_of_rank_le`（6.7）得 `2^{(q+b)(s−R)} ≤ det.natAbs`；④ `natAbs → |cast|` 桥（`Int.eq_nat_or_neg` 分支 + `Int.natAbs_natCast`/`natAbs_neg`）把界移到实绝对值。
- 教训（Lean 4.37 / 本 Mathlib rev）：`(2 ^ x : ℝ)` 细化为 `(2:ℝ)^x`（Monoid pow），与 `((2^x : ℕ) : ℝ)`（Nat.cast）是不同项，rw 模式互不匹配——全文件统一约定：入口级（hZ/hG 假设）用 cast 形式，行列式级一律 ℝ-pow 形式，桥引理 `hnum : ((2^k : ℕ) : ℝ) = (2:ℝ)^k`（`Nat.cast_pow` + `Nat.cast_ofNat`）；`push_cast` 会把 `↑(2^k)` 归一成 `2^k`，因此 hzmul/hgmul 必须写成 ℝ-pow 形态才能接上；`Int.castRingHom_apply` 不存在，plain cast ↔ RingHom 形态桥用 `simp [Int.castRingHom]`；`Matrix.smul_eq_mul` 不存在（用 `smul_eq_mul`）；`RingHom.map_det` 产出 `(f.mapMatrix M).det`，与 `M.map ⇑f` 用 `rfl` 桥接。
- 编译：`lake env lean GoldbachATG\RankBound.lean` exit=0 无警告；`lake build GoldbachATG.RankBound` OK（3852 jobs，增量）；公理审计 `abs_det_ge_of_grid`、`abs_det_ge_pow_of_grid` 均仅 `[propext, Classical.choice, Quot.sound]`（连同 6.7/6.8 六条主定理一起审计）。
- 剩余步骤（对接完整定理 2.1）：① 块分解摊误差（Y 展平为单位块，挑 `‖E₀‖_F² ≤ ε²r` 的合格块，核空间 `s ≥ (1−ε²)r`——Goldbach 特例已有 `RobustCutRank.goldbachCount_le_rank_of_close` 的 Cauchy–Schwarz 核零论证可复用）；② 把本模块下界与 6.8 上界在平方域内比较（`(2:ℝ)^{2(q(s−R)−bR)} ≤ (∑M²/s)^s`），解出显式秩下界；③ 与 `rank_goldbachFlatten`（`r = goldbachCount n`）对接得 Goldbach 展平的完整稳健割秩定理。

### 6.10 `RankBound.rank_lower_bound_of_grid` —— 带整除误差的显式秩下界（2026-12-16 新增，原创）

剩余步骤 ② 完成：把 6.8 上界与 6.9 下界经 log₂ 合并，解出格点部分秩 `R` 的显式下界——这是 ATG 稳健割秩界（教材第三章 §1 定理 2.1）的定量核心的完整形式化。

- 定理 `rank_lower_bound_of_grid {b q R : ℕ} (C : ℝ) (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)`：设 `Zr = Zi / 2^b`（格点）、`Gr = 2^q Ki`（整除误差）、`rank (Zi.map ℚ→ℚ) ≤ R`、`Zr + Gr` 可逆、`R ≤ s`、`b·R ≤ q·(s−R)`、Frobenius 平方和 `∑∑ (Zr+Gr)² ≤ C` 且 `0 < C`、`0 < s`，则
  `((2·q·s : ℕ) : ℝ) ≤ ((2·(q+b) : ℕ) : ℝ) · R + s · log₂ (C / s)`，
  即 `R ≥ s·(q − (1/2)·log₂(C/s)) / (q+b)`。当 `C/s = (1+ε)²` 时化为教材形式 `R ≥ s·(q − log₂(1+ε))/(q+b)`。
- 证明五步：① 下界 `2^{q(s−R)−bR} ≤ |det|`（`abs_det_ge_pow_of_grid`）；② 上界 `det² ≤ (C/s)^s`（`det_sq_le_pow_sum_sq_div_card` + `pow_le_pow_left₀` + `div_le_div_iff_of_pos_right`）；③ 平方域衔接 `((2:ℝ)^k)² ≤ |det|²`（`pow_two` 展开 + `mul_le_mul` + `sq_abs`）；④ 取 log₂：`2k ≤ s·log₂(C/s)`（`Real.logb_le_logb_of_le` + `Real.logb_pow` + `Real.logb_self_eq_one`，logb API 在 `Mathlib/Analysis/SpecialFunctions/Log/Base.lean`）；⑤ ℕ 代数收尾：`k = q·s − (q+b)·R`（`Nat.mul_sub` + `Nat.add_mul` + `Nat.sub_add_eq`），`Nat.cast_sub` 移入 cast，最后 `linarith`。
- 关键教训：定理方向是 `2·q·s ≤ 2·(q+b)·R + s·log₂(C/s)`（秩的**下**界），初稿方向写反（从 `2k ≤ sL` 正确解出 `R ≥ (qs − sL/2)/(q+b)`）；`linarith` 对 `2·(q·s)` 与 `(2·q)·s` 的结合形式差异会失配失败——先把 h5 用 `← Nat.mul_assoc` 与 `Nat.cast_mul` 化成与目标完全一致的原子（`↑(2·q·s)`、`↑(2·(q+b))·↑R`、`↑s·log`）再 `linarith`；`Nat.add_sub_cancel_left` 是 `n + m − n = m` 形态，`n + (m − n) = m` 走 `Nat.add_comm` + `Nat.sub_add_cancel (Nat.mul_le_mul_left q hRs)`；`mul_le_mul` 第四参数是 `0 ≤ b`（右因子上界），绝对值因子用 `abs_nonneg`。
- 编译：`lake env lean GoldbachATG\RankBound.lean` exit=0 无警告；`lake build GoldbachATG.RankBound` OK（5694 jobs，增量）；公理审计 `rank_lower_bound_of_grid` 仅 `[propext, Classical.choice, Quot.sound]`。
- 剩余步骤（对接完整定理 2.1）：① 块分解摊误差 + 核空间 `s ≥ (1−ε²)r`（复用 `RobustCutRank` 的 Cauchy–Schwarz 论证）；② 与 `rank_goldbachFlatten`（`r = goldbachCount n`）对接，把 `s`、`b`、`q`、`C` 换成 Goldbach 展平参数得 Goldbach 版稳健割秩定理。

### 6.11 `RobustCutRank.goldbachCount_grid_rank_lower_bound` —— Goldbach 展平上的完整稳健割秩定理（2026-12-16 新增，原创）

剩余步骤 ①② 完成：把 6.10 的通用格点秩下界实例化到 `goldbachFlatten n` 上，得到 ATG 稳健割秩界（教材第三章 §1 定理 2.1）的 Goldbach 版完整形态——核空间步骤（Cauchy–Schwarz 压短）、格点整除下界、AM–GM 上界三层在哥德巴赫展平矩阵上闭环。

- 辅助引理：`sum_rowIdx_sq_le (n) (f) (hf : ∀ p q, 0 ≤ f p q)`：非负二重和限制到素数行集合 `RowIdx n = {p // p ∈ goldbachRowSet n}` 上只会减小（`Finset.sum_coe_sort` 两层 + `Finset.sum_le_sum_of_subset_of_nonneg`）；`goldbachBlock_close_det_ne_zero`：`goldbachCount_le_rank_of_close` 的行列式形式——平方 Frobenius 距离 `< 1` 蕴含 `(A.submatrix val val).det ≠ 0`（同一 Cauchy–Schwarz 核零论证 + `Matrix.exists_mulVec_eq_zero_iff`）。
- 主定理 `goldbachCount_grid_rank_lower_bound (n) {b q R} {C}`：设 `Zi, Ki : Matrix (Fin (n+1)) (Fin (n+1)) ℤ`、`A` 实矩阵逐条满足 `A i j = (Zi i j)/2^b + 2^q·(Ki i j)`、`rank (Zi.map ℚ) ≤ R`、`A` 与 `goldbachFlatten n` 平方距离 `< 1`、`R ≤ goldbachCount n`、`b·R ≤ q·(goldbachCount n − R)`、`∑∑ A² ≤ C`、`0 < C`、`0 < goldbachCount n`，则
  `((2·q·goldbachCount n : ℕ) : ℝ) ≤ ((2·(q+b) : ℕ) : ℝ)·R + goldbachCount n·log₂(C/goldbachCount n)`，
  即 `R ≥ r·(q − (1/2)·log₂(C/r))/(q+b)`，`r = goldbachCount n`（`r = rank (goldbachFlatten n)` 由 `rank_goldbachFlatten`）。
- 证明骨架：① `Fintype.card (RowIdx n) = goldbachCount n`（`Fintype.card_coe` + `goldbachRowSet_card_eq_goldbachCount`），取等势 `e : RowIdx n ≃ Fin (goldbachCount n)`（`Fintype.equivFinOfCardEq`）；② 块和恒等 `ZS + GS = A.submatrix val val`（`ZS = ZiS.map (·/2^b)`、`GS = KiS.map (2^q··)`，逐点 `simp [ZS, GS, ZiS, KiS]` + `rw [hA]` + `norm_num`）；③ 块可逆 `hdet`（`goldbachBlock_close_det_ne_zero`）；④ 格点秩转移 `hrankS ≤ R`（`Matrix.rank_submatrix_le` 两层）；⑤ 平方和 `hsubF ≤ C`（`sum_rowIdx_sq_le` + `hF`）；⑥ 经 `e.symm` 子矩阵转移到 `Fin (goldbachCount n)` 索引（`Matrix.det_submatrix_equiv_self`、`Equiv.sum_comp` 内外两层），套用 `rank_lower_bound_of_grid (s := goldbachCount n)`。
- 关键教训：结论含 `(A.submatrix Subtype.val Subtype.val).det` 时必须在语句里显式类型标注 `(: Matrix (RowIdx n) (RowIdx n) ℝ)`，否则 `Subtype.val` 的隐式谓词成为元变量，`DecidableEq/Fintype (Subtype ?m)` 实例搜索卡死；`sum_rowIdx_sq_le` 必须作用于平方项 `fun p q => Efull p q ^ 2`（`Efull` 本身可负）；`simp` 展开嵌套 let 后会把 `↑(2^b)` 归一成 `2^b`，需补 `norm_num` 才能与 `hA` 的 cast 形态对上；`le_trans` 第一参数是等式时用 `le_of_eq`；`DetUpper.lean` 加 `module` 关键字会导致下游 `RankBound` 对其定理的裸名引用失效（unknown identifier），回退——Mathlib import 风格警告保留无害。
- 编译：`lake env lean GoldbachATG\RobustCutRank.lean` exit=0 无警告；`lake build GoldbachATG.RobustCutRank` OK（6976 jobs）；公理审计 `sum_rowIdx_sq_le`、`goldbachBlock_close_det_ne_zero`、`goldbachCount_grid_rank_lower_bound` 均仅 `[propext, Classical.choice, Quot.sound]`。
- 边界：本定理给出「格点 + 整除 + 误差」三要素齐备时的必要秩下界，是必要条件工具而非哥德巴赫下界；把真实素数和矩阵（或其近似）放进该框架（找满足格点分解与误差控制的 `Zi, Ki, A`）仍是开放目标。教材完整定理 2.1 的多块摊误差版本（Y 展平为若干单位块取合格块）在 Goldbach 特例中退化为单块，无需摊平均——这是本实例化恰好闭环的原因。

### 6.12 `GridGoldbach` —— 无 log 干净推论、刚性等式与一致性实例（2026-12-16 新增，原创）

把 6.11 主定理在「能量不超过展平自身」`∑∑ A² ≤ r`（`r = goldbachCount n`，恰为展平自身的能量 `∑∑ flatten²`，由 `goldbachSqSum_eq_goldbachCount`）情形下化简：`log₂(C/r) = 0` 项消失，得到 ℕ 级干净结论与刚性等式——这是用户路线 1（把真实矩阵放进框架）的第一步形式化基础。

- `goldbachCount_grid_rank_ge (n) {b q R} (Zi Ki A) (hA : ∀ i j, A i j = (Zi i j)/2^b + 2^q·(Ki i j)) (hrank : rank (Zi.map ℚ) ≤ R) (hclose) (hRs : R ≤ goldbachCount n) (hexpo : b·R ≤ q·(goldbachCount n − R)) (hF : ∑∑ A² ≤ (goldbachCount n : ℝ)) (hs : 0 < goldbachCount n) : q·goldbachCount n ≤ (q+b)·R`。证明：主定理取 `C = ↑r` 后 `rw [div_self, Real.logb_one, mul_zero, add_zero]` 消去 log 项，`rw [← Nat.cast_mul, Nat.mul_assoc, Nat.mul_assoc]` 把内外 cast 乘积整理成 `↑(2·q·r) ≤ ↑(2·((q+b)·R))`，`Nat.cast_le.mp` + `Nat.le_of_mul_le_mul_left` 收尾。
- `goldbachCount_grid_rank_eq`（**刚性等式**）：同假设下 `(q+b)·R = q·goldbachCount n`。上界由 `hexpo` 经 `Nat.add_mul` + `Nat.add_le_add_left` + `Nat.mul_sub` + `Nat.sub_add_cancel`，下界由前一定理，`Nat.le_antisymm` 夹出。含义：在能量不超过展平自身的约束下，格点秩被粒度参数 `(q, b)` 与 `r` 完全决定——这正对应教材「无 log 情形的最小可行秩」现象。
- 一致性实例：`flattenInt (n)`（展平矩阵的 0/1 整数版，`noncomputable` 因依赖 `Real.decidableEq`）、`flattenInt_cast`（实数化即展平）、`rank_flattenInt_le`（ℚ 化秩 ≤ `goldbachCount n`，prime-row support 论证换域重跑；`funext` 后用 `show` 直接给出逐点 if 目标绕开 `.row/.map` 包装，`simp only` 对包装形式 no progress）、`goldbachFlatten_grid_consistency (n) {q} (hs)`：展平矩阵自身（`b = 0`、`Ki = 0`、`R = r`）满足全部假设，刚性等式退化 `(q + 0)·r = q·r`——框架非空自洽。
- 编译：`lake env lean GoldbachATG\GridGoldbach.lean` exit=0 无警告；`lake build GoldbachATG.GridGoldbach` OK（6982 jobs）；公理审计 `goldbachCount_grid_rank_ge`、`goldbachCount_grid_rank_eq`、`flattenInt_cast`、`rank_flattenInt_le`、`goldbachFlatten_grid_consistency` 均仅 `[propext, Classical.choice, Quot.sound]`。
- 教训：`goldbachRowSet_card_eq_goldbachCount` 是 `card = count` 方向，目标是 `count` 时须 `rw [← …]` 先转成 `card` 才能对上 `rank_le_card_of_support_subset` 的结论形态；`rw [goldbachSqSum_eq_goldbachCount]` 后目标 `↑r ≤ ↑r` 被 rw 的自动 `rfl` 闭合，再写 `exact` 会报 "No goals"。
- 边界与下一步：刚性等式仍是「假设齐备时」的必要条件刻画；要产生实质内容需构造非平凡实例——找满足 `A = Zi/2^b + 2^q·Ki` 且贴近展平的显式 `Zi, Ki, A`（如截断/量化素数和矩阵），并验证 `hexpo` 可满足性。路线 2（goldbach.tech 已解决内容转 ATG 方向）的接入点：`Implications.lean` 的 `strongGoldbach_implies_chen/ternary` 接口与 `Zws*` 系列已验证模块可作外部前提引用，ATG 侧结论仍须本框架原创证明。

### 6.13 `DivisibleRank.lean`（重写为「格点相图」）—— 精确展平矩阵的秩刚性分类（2026-12-17 新增，原创）

把格点框架（6.11/6.12）的相图点 `A = goldbachFlatten n`（精确展平，无误差）完整分类：此时「秩下界 + 整除刚性」升级为**等式刚性**，格点秩被粒度参数完全钉死。

- 镜像置换块（§1）：`PIdx n := {p : Fin (n+1) // p ∈ goldbachRowSet n}`（`RobustCutRank.RowIdx` 的公开别名）；`permBlockInt (n) : Matrix (PIdx n) (PIdx n) ℤ`（`p` 行唯一 1 落在列 `n − p`，即 `goldbachFlatten n` 限制在素数行集合上的 ℤ 置换块）。`permBlockInt_mul_self : permBlockInt n * permBlockInt n = 1`；`permBlockInt_det_sq : (permBlockInt n).det ^ 2 = 1`；`permBlockInt_det_eq : det = 1 ∨ det = −1`；`isUnit_permBlockInt_det`；`permBlockInt_det_ne_zero`。**扰动刚性** `permBlockInt_perturb_det_ne_zero (n) {q} (hq : 0 < q) (Ki : Matrix (PIdx n) (PIdx n) ℤ) : (permBlockInt n − (2^q : ℕ) • Ki).det ≠ 0`——证明：`Int.castRingHom (ZMod (2^q))` 把 `det` 送到 `ZMod`，`RingHom.map_det` 得 `det M ≡ det(permBlockInt) = ±1`（mod `2^q`），而 `2^q • Ki` 在 `ZMod (2^q)` 中为零，故 `det M ≡ ±1 ≠ 0`（`ZMod.one_eq_zero_iff` + `Nat.one_lt_pow`）。
- 秩恰等（§2）：`flattenInt_submatrix_eq_perm : (flattenInt n).submatrix Subtype.val Subtype.val = permBlockInt n`；`rank_flattenInt_eq (n) : Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) = goldbachCount n`。上界 = `Spectral.rank_flattenInt_le`；下界 = 子块 `permBlockInt` 的 ℚ 化 det = ±1 ≠ 0 ⇒ `rank = Fintype.card (PIdx n)`（`Matrix.rank_of_det_ne_zero`、`Fintype.card_coe`、`goldbachRowSet_card_eq_goldbachCount`），再由 `Matrix.rank_submatrix_le` 得 `card ≤ rank flattenInt`。
- 相图四定理（§4）：
  * `goldbachFlatten_grid_phase_eq (n) {q R} (hq : 0 < q) (Zi Ki) (hA : goldbachFlatten n = Zi/2^0 + 2^q·Ki) (hrank : rank (Zi.map ℚ) ≤ R) (hRs : R ≤ goldbachCount n) : R = goldbachCount n`——`b = 0, q ≥ 1` 时任何实例都被钉死在 `R = r`。
  * `goldbachFlatten_grid_phase_no_high_b (n) {b q R} (hq : 0 < q) (hb : b ≠ 0) … (hexpo : b·R ≤ q·(goldbachCount n − R)) (hs : 0 < goldbachCount n) : False`——`b ≥ 1, q ≥ 1` 假设组无实例（`R = r` 后 `hexpo` 强迫 `b·r = 0`，与 `b ≠ 0, r > 0` 矛盾）。
  * `goldbachFlatten_grid_phase_zero (n) (_hs : 0 < goldbachCount n) : ∃ Zi Ki, (∀ i j, goldbachFlatten n i j = Zi i j/2^1 + 2^0·Ki i j) ∧ rank (Zi.map ℚ) ≤ 0 ∧ (0+1)·0 = 0·goldbachCount n`——`q = 0` 平凡实例存在：`Zi = 0, Ki = flattenInt, b = 1, R = 0`。
  * `goldbachFlatten_grid_phase_nontrivial (n) {q} (hq : 0 < q) (hs : 0 < goldbachCount n) : ∃ Zi Ki, (∀ i j, goldbachFlatten n i j = Zi i j/2^0 + 2^q·Ki i j) ∧ rank (Zi.map ℚ) ≤ goldbachCount n ∧ Zi ≠ 0 ∧ Ki ≠ 0`——`b = 0` 非平凡实例：`Zi = (1 − 2^q)·flattenInt, Ki = flattenInt`（`1 < 2^q` ⇒ `1 − 2^q ≠ 0`，`smul_ne_zero`；`rank_intCast_smul_flattenInt_le`：非零标量倍的非零行仍落在素数行集合）。
- 关键证明细节（§3 私有引理）：`grid_hA_ZiS_eq`：从 `hA`（ℝ 层）推出 ℤ 层块等式 `ZiS = 2^b • (permBlockInt − 2^q • KiS)`——ℝ 层 `field_simp; ring`，ℤ 层 `refine Int.cast_injective (α := ℝ) ?_; rw [hz i j]; push_cast; ring`（`Int.cast_injective (α := ℤ)` 是恒等，会抹掉 cast，必须标 `α := ℝ`）；`grid_hA_det_ne_zero`：`det ZiS = 2^(b·card) · det(permBlockInt − 2^q·KiS) ≠ 0`（`Matrix.det_smul`、`pow_ne_zero`、`mul_ne_zero`、`Int.cast_ne_zero`）；`grid_hA_rank_eq`：`rank (ZiS.map ℚ) = card`（`permBlockInt` 块可逆 ⇒ `rank ≥ card`，配合 `hRs` 夹出 `R = r`）。
- 编译/审计：`lake env lean GoldbachATG\DivisibleRank.lean` exit=0 无警告；全链 `lake build`（DetLower, Spectral, DivisibleRank, GridGoldbach, RobustCutRank, RankBound, DetUpper, DetLower…）**Build completed successfully (6996 jobs)**；15 条主定理（DetLower 2 + RankBound 3 + RobustCutRank 1 + GridGoldbach 4 + DivisibleRank 5 条相图/秩）公理审计全部仅 `[propext, Classical.choice, Quot.sound]`；探针 `_probe_*.lean`、`_audit_detlower.lean`、`_bak_DivisibleRank_grid.lean` 已删。
- 教训：`Subtype.ext` 桥接须区分 ℕ 层与 Fin 层（`Fin.ext h`）；`Int.castRingHom (ZMod m)` 应用与 `(z : ZMod m)` 不 defeq，`ZMod.intCast_zmod_eq_zero_iff_dvd` 匹配 `Int.cast` 头而 `Int.cast_ofNat` 不匹配 `↑↑(2^q)`；独立 `.submatrix … .det/.rank/.map` 语句必须显式标注 `(Subtype.val : PIdx n → Fin (n+1))` 否则 `Fintype (Subtype ?m)` 卡死；`zsmul_eq_mul` 对 Matrix 的 `SMul.smul` 头 no progress，直接 `ring`；`Nat.sub_sub_assoc` 不在本 rev，改用 `Nat.add_mul + Nat.sub_add_eq` 组合；`Matrix.rank_of_det_ne_zero` 存在；`Fintype.card_coe` 而非 `Finset.card_coe`。
- 边界与下一步：相图说明「精确展平」这一相点只有 `b = 0`（或平凡 `q = 0`）可行——即真实素数矩阵要进入格点框架，必须允许非零误差 `A ≠ goldbachFlatten n` 并取 `b ≥ 1`（此时 `hexpo` 不再矛盾，因为 `R < r`）。下一步：把真实 Goldbach 展平矩阵的 dyadic 量化/截断版本放入框架（构造 `A` 与 `Zi, Ki` 使 `∑∑(A − flatten)² < 1`、`b·R ≤ q·(r − R)` 可满足），这是路线 1 的实质内容；路线 2（goldbach.tech 已解决内容转 ATG）的接入点已在 6.12 末尾记录（`Implications.lean` 的 Chen/ternary 接口、`Zws*` 外部前提）。

### 6.14 `ErrorTradeoff.lean` —— 误差预算定理：核空间步骤与秩次可加性合流（2026-12-17 新增，原创）

把格点分解 `A = Zi/2^b + 2^q·Ki` 与核空间步骤（6.6 的 `goldbachCount_le_rank_of_close`：`∑∑(A − flatten)² < 1 ⇒ goldbachCount n ≤ rank A`）合流，得到格点框架的**误差预算不等式**——这是把真实矩阵放进框架（路线 1）时的必要约束。

- 基础引理：`rank_smul_le (c) (M) : (c • M).rank ≤ M.rank`（任意标量，无需 `c ≠ 0`：`c • M = diag(λ_.c) * M` 经 `funext + simp [Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul]`，再 `Matrix.rank_mul_le_right`）；`rank_add_le' (M N) : (M + N).rank ≤ M.rank + N.rank`（行空间路线：`(M+N).row i = M.row i + N.row i` 定义等（`Matrix.row A = A`），`Submodule.add_mem_sup` + `Submodule.span_le` 把行空间压进两行空间之 sup，再 `Submodule.finrank_add_le_finrank_add_finrank`；`Matrix.finrank_span_range_row` 在三个秩间桥接，注意其方向是 `finrank = rank`）。Mathlib 本 rev 无 `Matrix.rank_add_le` / `Matrix.rank_smul` / `Matrix.rank_map`，均需自证。
- 主定理 `goldbachCount_error_tradeoff (n) {b q R K} (Zi Ki) (A) (hA : ∀ i j, A i j = (Zi i j)/↑(2^b) + ↑(2^q)·(Ki i j)) (hrankZ : rank (Zi.map ℝ) ≤ R) (hrankK : rank (Ki.map ℝ) ≤ K) (hclose) : goldbachCount n ≤ R + K`。证明链（calc）：核空间步骤 → `A = (1/↑2^b) • ZiR + ↑2^q • KiR`（`funext + rw [hA i j] + ring`）→ `rank_add_le'` → 两个 `rank_smul_le` → `Nat.add_le_add hrankZ hrankK`。含义：**展平的秩 `r` 必须由格点部分与误差部分共同承担**，任何一方单独承载都会撞上该下界。
- 推论 `goldbachCount_rank_ge_of_pure_grid (n) {b q R} (Zi) (A) (hA : A i j = (Zi i j)/↑(2^b) + ↑(2^q)·0) (hrankZ) (hclose) : goldbachCount n ≤ R`——`Ki = 0`（纯格点、无乘性误差）时贴近展平迫使格点秩 `R ≥ r`：格点近似必须独自保留展平的全部秩。这是 `DivisibleRank` 精确展平相图刚性（§6.13）在允许格点分母 `2^b` 后的推广：**近似（格点化）本身不产生降低秩的自由度**，降秩只能来自乘性误差 `Ki`（其秩预算 `K` 被同一不等式约束）。
- 与 6.11 主定理的关系：6.11 的 `goldbachCount_grid_rank_lower_bound` 给出 `2qr ≤ 2(q+b)R + r·log₂(C/r)`（秩下界的解析形态）；本节给出 `r ≤ R + K`（秩预算的组合形态）。二者从两个方向夹住格点实例的可行域：`Ki = 0` 时 `K = 0`，两式同时要求 `R ≥ r`。
- 编译/审计：`lake env lean GoldbachATG\ErrorTradeoff.lean` exit=0 无警告；`lake build GoldbachATG.ErrorTradeoff` OK（6978 jobs）；公理审计 `rank_smul_le`、`rank_add_le'`、`goldbachCount_error_tradeoff`、`goldbachCount_rank_ge_of_pure_grid` 均仅 `[propext, Classical.choice, Quot.sound]`。探针 `_probe_et.lean`、`_audit_et.lean` 已删。
- 教训：`Matrix.row A = A` 是定义等（Pi 层），`(M+N).row i = M.row i + N.row i` 走 `show` 即可；`Submodule.mem_sup` 的匿名构造在 `Set.range` 上易 elaboration 卡死，用 `Submodule.add_mem_sup h1 h2` 更稳；泛型 `s : Type*` 下子模块类型标注须写 `s → ℝ` 而非 `Fin s → ℝ`；`Matrix.rank_zero` 是 `rank 0 = 0` 方向。
- 下一步：构造 `b ≥ 1`、`Ki ≠ 0` 且 `R + K < r` 不可能、但 `R < r` 可行的显式实例（把 `Ki = flattenInt`、`Zi = −2^b(2^q−1)·flattenInt + D`（`D` 为单点扰动）的秩控制形式化——需证 `det(c·P + E') ≠ 0`（核空间论证：`P v + E' v = 0 ⇒ v = 0` 的两分支讨论），从而 `R = r` 时相图无 `b ≥ 1` 解（已被 6.13 `phase_no_high_b` 覆盖）、`R < r` 需要秩的精细估计或更弱的上界 `rank Zi ≤ r` 与 `hexpo` 的可满足性分析。

---

### 6.15 `GridInstance.lean` —— 单点扰动实例机制：相图刚性点的第一个非平凡实例族（2026-12-17 新增，原创）

落实 6.14 的「下一步」：证明精确展平相图点 `R = r` 并非孤立——**单点扰动不改变展平的秩**。这是格点相图（§6.13）之后第一族显式非平凡实例：`A = c·flattenInt n + singleEntry p mp`（`mp = mirrorP n p` 为 `p` 的镜像槽位），其 ℚ 化秩**恰为** `goldbachCount n`。

- 基础对象：`singleEntry p q`（泛 `m`/`R` 的单点 0/1 矩阵）与 `singleEntry_mulVec_apply : (singleEntry p q *ᵥ v) x = if x = p then v q else 0`（`mulVec_apply_eq_sum` 是 rfl，`show` 展开 + `Finset.sum_eq_single_of_mem` 两分支）；`mirrorP n p := ⟨mirror n ↑p, mirror_mem_goldbachRowSet p.property⟩`（`mirrorP_val` 是 rfl、`mirrorP_involutive`）；`permBlockR n R`：置换块的泛域版本（`permBlockInt n = permBlockR n ℤ`），关键逐点公式 `permBlockR_mulVec : (permBlockR n R *ᵥ v) x = v (mirrorP n x)`——**mulVec 恰是「取镜像槽位的值」**。
- **核空间刚性** `permBlockR_add_smul_single_mulVec_eq_zero (n) (hc₁ : c₁ ≠ 0) (hc12 : c₁ + c₂ ≠ 0) (p q) (v) (hv : (c₁ • permBlockR n R + c₂ • singleEntry p q) *ᵥ v = 0) : v = 0`。证明：`Matrix.add_mulVec + Matrix.smul_mulVec`（现成引理，无需自证 smul·mulVec 交换）拆出逐点等式 `c₁·v(mirrorP x) + c₂·(if x = p then v q else 0) = 0`；先证 `v q = 0`（`q = mirrorP n p` 时经 `← add_mul` 得 `(c₁+c₂)·v q = 0`；否则取 `x = mirrorP n q`，`if_neg` 消掉单点项得 `c₁·v q = 0`）；再对任意 `y` 取 `x = mirrorP n y`（`mirrorP_involutive n y` 把 `mirrorP(mirrorP y)` 化回 `y`）逼出 `v y = 0`。两分支恰是 6.14 预言的「两分支讨论」。
- 行列式形式 `permBlockR_add_smul_single_det_ne_zero`：经 `Matrix.exists_mulVec_eq_zero_iff`（逆用：det = 0 ⇒ 存在非零核向量）。
- **主定理** `rank_singlePerturb_eq (n) (p : PIdx n) {c : ℤ} (hc : c ≠ 0) (hc1 : c + 1 ≠ 0) : rank (ℚ化 (c • flattenInt n + singleEntry ↑p ↑(mirrorP n p))) = goldbachCount n`。上界：素数行支撑论证（同 `rank_flattenInt_le` 模式，`hMentry` 逐点展开后单点项在非 `p` 行消失）；下界：子块恒等式 `(M.map ℚ).submatrix val val = (c:ℚ) • permBlockR n ℚ + (1:ℚ) • singleEntry p (mirrorP n p)`（逐点经 `hMentry`/`hperm`（`flattenInt_submatrix_eq_perm` 的逐点化）与 `hq/hp` 四分支，每支 `simp [hq, hpP/hpN, hjmP/hjmN, push_cast]`），子块行列式非零（核空间刚性，`c₁ = ↑c`、`c₂ = 1`）⇒ 子块秩 = `goldbachCount n`（`Matrix.rank_of_det_ne_zero + Fintype.card_coe`）⇒ 主矩阵秩 ≥ r；`le_antisymm` 收尾。
- 含义：相图 §6.13 的刚性相位 `R = r` 在 `b = 0` 侧含一个显式扰动族（`c` 任意非零非 −1 整数）；同时 `phase_no_high_b`（`b ≥ 1, q ≥ 1` 无实例）仍成立——单点扰动是「贴着 `b = 0` 相边」的实例。与 6.14 误差预算合看：扰动后 `Zi = c·flattenInt + E` 的秩仍 = r，任何 `R < r` 的格点近似必须付出 `K ≥ r − R` 的乘性误差秩预算。
- 编译/审计：`lake env lean GoldbachATG\GridInstance.lean` exit=0 零错误零警告；`lake build GoldbachATG.GridInstance` OK（6984 jobs）；公理审计 `singleEntry_mulVec_apply`、`permBlockR_mulVec`、`permBlockR_add_smul_single_mulVec_eq_zero`、`permBlockR_add_smul_single_det_ne_zero`、`rank_singlePerturb_eq` 均仅 `[propext, Classical.choice, Quot.sound]`。探针已清空（`_audit_gridinstance.lean`、`_probe_probability_tmp.lean` 已删）。
- 教训：`Matrix.mulVec` 要求 `[NonUnitalNonAssocSemiring α] + [Fintype n]`（在 Mul.lean 的 NonUnitalNonAssocSemiring section 内），自证 mulVec 引理时 `[Semiring R]` 足够；`mulVec_apply_eq_sum : (M *ᵥ v) i = ∑ j, M i j * v j` 是 rfl，`show` 直接展开；`Matrix.smul_mulVec (b) (M) (v) : (b • M) *ᵥ v = b • M *ᵥ v`（`[IsScalarTower R α α]`）现成可用；函数级 `c₁ • f` 的消 smul 必须先 `Pi.smul_apply` 再 `smul_eq_mul`（`smul_eq_mul` 对函数型 smul 不点火）；`Pi.zero_apply` 消 `(0 : m → R) x`；`if_pos/if_neg` 已弃用，替换名 `ite_eq_left h` / `ite_eq_right h`；`PIdx` 层等式必须 `Subtype.ext (Fin.ext ℕ层等式)`（`Subtype.ext` 只收 Fin 层 val 等式）；`simp [push_cast]` 可把 `↑(c*1+1)` 化 `↑c+1`；`refine f (R := ℚ) (c₂ := (1:ℚ)) n …` 显式给隐参可绕过结论统一顺序问题；simp 报 unused arg 是删参信号（branch 1 的 `hq` 由 `hjmP+hpP` 的 omega 链隐式覆盖）。
- 下一步：①把单点扰动推广到 `t` 点扰动（`t` 个镜像槽位对的同时扰动，核空间刚性推广为 `c₁·v(mirrorP x) + Σ cᵢ·v qᵢ` 的张量版，秩下界经 `rank ≤ (n+1) − t + …` 或分块 Schur 补）；②`R < r` 的相图区域：构造 `Ki ≠ 0` 实例并验证 `R + K = r` 的误差预算紧性；③定量核空间步 `rank B ≥ (1−ε²)·r`（Feng §4.3）。

---

### 6.16 `DiagPerturb.lean` —— 对角扰动实例机制：单点扰动的完整泛化（2026-12-17 新增，原创）

落实 §6.15 下一步①：把单点扰动推广到**对角形式**——所有镜像槽位同时独立扰动，扰动点个数就是 `d` 的非零项个数，不再受「单点」限制。核心是把核空间刚性从 `(c₁, c₂)` 判据升级为**镜像对乘积判据**。

- **核空间刚性（对角版）** `permBlockR_add_diag_mulVec_eq_zero (n) {R} [Field R] (d : PIdx n → R) (hprod : ∀ x, d x * d (mirrorP n x) ≠ 1) (v) (hv : (permBlockR n R + Matrix.diagonal d) *ᵥ v = 0) : v = 0`。证明机制（§6.15 的「两分支讨论」的完整泛化）：`hv x` 给出 `v (mirrorP x) + d x * v x = 0`；在 `mirrorP x` 处（经 `mirrorP_involutive`）得 `v x + d (mirrorP x) * v (mirrorP x) = 0`；代入消去 `v x` 得 `(1 − d x·d (mirrorP x)) · v (mirrorP x) = 0`；由 `mul_eq_zero` 两分支：左因子为零即 `d x·d (mirrorP x) = 1` 与判据矛盾，右因子为零给出 `v (mirrorP x) = 0`，回代得 `v x = 0`。两步代数变换均用 `linear_combination`（negation/subtraction 的环归一化自动完成，绕开了 `eq_neg_of_add_eq_zero` 等引理定位问题）。关键 API：`Matrix.mulVec_diagonal (v w) (x) : (diagonal v *ᵥ w) x = v x * w x`（Mul.lean:790，对角矩阵 mulVec 的现成逐点公式，无需自证）。
- 行列式形式 `permBlockR_add_diag_det_ne_zero`：经 `Matrix.exists_mulVec_eq_zero_iff`（核空间刚性 ⇒ det ≠ 0）。
- **主定理** `rank_diagPerturb_eq (n) (d : Fin (n+1) → ℤ) (hprod : ∀ x : PIdx n, (d ↑x : ℚ) * (d ↑(mirrorP n x) : ℚ) ≠ 1) (hsupp : ∀ i, d i ≠ 0 → i ∈ goldbachRowSet n) : rank (ℚ化 (flattenInt n + Matrix.diagonal d)) = goldbachCount n`。上界：素数行支撑论证（行 `i` 在素数行集合外时 `flattenInt n i j = 0`（`goldbachFlatten_entry_zero_or_one` 链）且 `d i = 0`（`hsupp` + `hnot`））；下界：子块恒等式 `(M.map ℚ).submatrix val val = permBlockR n ℚ + diagonal (fun x => (d ↑x : ℚ))`（逐点：`hfe : ↑(flattenInt ↑i ↑j) = permBlockR n ℚ i j` 由 `flattenInt_submatrix_eq_perm` + cast 分支 + `norm_num`；对角项分 Fin 层条件与 ℕ 层条件两套 ite，经 `Subtype.ext (Fin.ext hij)` 与 `congrArg Fin.val` 双向桥接）+ 子块行列式非零（§1 刚性）⇒ 子块秩 = `goldbachCount n`。
- 含义：**相图刚性相位 `R = r` 不是孤点，而是一个任意有限维的实例族**——对角扰动可以同时放在任意多个镜像槽位上，只要没有一对镜像槽位乘积恰好为 1。判据 `d x·d (mirrorP x) ≠ 1` 是开稠密条件（ℚ 上多项式非零），因此「几乎所有」对角扰动都保持展平的秩。与 §6.14 误差预算合看：对角扰动后格点秩仍 = r，`R < r` 的近似仍需付出乘性误差秩预算 `K ≥ r − R`。
- 编译/审计：`lake env lean GoldbachATG\DiagPerturb.lean` exit=0 零错误零警告（第 3 轮通过）；`lake build GoldbachATG.DiagPerturb` OK（6986 jobs）；公理审计 `permBlockR_add_diag_mulVec_eq_zero`、`permBlockR_add_diag_det_ne_zero`、`rank_diagPerturb_eq` 均仅 `[propext, Classical.choice, Quot.sound]`。探针 `_audit_diag.lean` 已删。
- 教训：`Matrix.diagonal_apply` 的 ite 条件随上下文出现两套层级（子块上 PIdx 层 `i = j`、`hMentry` 展开后 Fin 层 `↑i = ↑j`）——by_cases 必须分别按正确层级做，ℕ 层判据桥接用 `Subtype.ext (Fin.ext hij)`（ℕ→Fin）与 `congrArg Fin.val`（Fin→ℕ）；`sub_eq_zero.mp h`（`1 − a = 0 → 1 = a`）方向与 `absurd` 首参匹配时注意 `.symm`；`ext i j` 后 goal 里 `M` 是 obtain 的局部变量，simp only 列表必须含 `hMentry` 才能展开；`ite_eq_left/ite_eq_right` 是 `if_pos/if_neg` 的非弃用替换名。
- 下一步：①**结构化扰动**：`d` 不限于对角——任意形如 `E = U · diagonal · U⁻¹`（镜像对称基下对角）的扰动，秩不变性经相似变换保持；②**R < r 相图区域**：构造 `Ki ≠ 0` 的显式实例并验证 `R + K = r` 误差预算紧性（§6.15 下一步②未变）；③**定量核空间步** `rank B ≥ (1−ε²)·r`（Feng §4.3）。

---

### 6.17 `ModRigidity.lean` —— 模 2^q 同余刚性：迄今最强的展平刚性（2026-12-17 新增，原创）

落实 §6.15/6.16 路线：把扰动刚性从「精确展平 + 加性扰动」升级为**纯同余刚性**——任何与展平在素数行子块上模 `2^q` 同余的整数矩阵，ℚ 秩必 ≥ `goldbachCount n`，**完全不需要贴近性或小扰动假设**。

- **行列式形式** `flattenInt_mod_congr_det_ne_zero (n) {q} (hq : 0 < q) (L) (hcong : ∀ i j : PIdx n, (L ↑i ↑j : ZMod (2^q)) = (flattenInt n ↑i ↑j : ZMod (2^q)))`：同余给出 `L_sub = permBlockInt n + 2^q·K`（经 `ZMod.intCast_zmod_eq_zero_iff_dvd` + `exists_eq_mul_right_of_dvd` choose 出 `K`）；取 `ZMod (2^q)` 后扰动项消失，行列式同余于 `±1`；`q ≥ 1` 时 `2^q ≥ 2` 故 `±1 ≠ 0`（`ZMod.one_eq_zero_iff` + `Nat.one_lt_pow` + omega）。
- **秩形式** `rank_flattenInt_mod_congr_ge`：`rank_of_det_ne_zero` 给子块秩 = `goldbachCount n`（`Fintype.card_coe` + `goldbachRowSet_card_eq_goldbachCount`），再 `rank_submatrix_le` 下界。
- **格点推论** `goldbachCount_le_grid_rank_of_modCongr (n) {b q R} (hq) (L Zi Ki) (hA 格点分解) (hcong) (hrank : rank Ziℚ ≤ R) : goldbachCount n ≤ R`：`M2 = L − 2^q·Ki` 满足 ①ℚ 层 `M2 = Zi/2^b`（push_cast + linarith，`hMscale` 经 `field_simp`）、②仍与展平模 `2^q` 同余（`2^q·Ki ≡ 0`）、③`rank M2 ≤ rank Zi ≤ R`（`rank_smul_le`）；合流 `r ≤ rank M2 ≤ R`。
- **含义**：相图刚性从「精确展平 + 贴近性」推广到「仅模同余」——**与展平模 `2^q` 同余的矩阵不存在低秩格点分解**。`DivisibleRank` 的 `b ≥ 1, q ≥ 1` 无实例结果由此获得一个无贴近性版本：任何声称 `R < r` 的格点分解都会违反同余刚性。素数子块行列式 ≡ ±1 (mod 2^q) 是本质机制：同余保持子块可逆性，而可逆子块钉死全秩下界。
- 编译/审计：6 轮迭代后 `lake env lean` exit=0 零错误零警告；`lake build GoldbachATG.ModRigidity` OK（6988 jobs）；公理审计 3 条均仅 `[propext, Classical.choice, Quot.sound]`。
- 教训：①`rw [ZMod.intCast_zmod_eq_zero_iff_dvd]` 常在 rewrite 后由 rfl **自动闭合** `((2^q:ℕ):ℤ) ∣ 自身` 型目标——勿再加 `exact dvd_refl _`（"No goals"）；②`exists_eq_mul_right_of_dvd` 是 divisor 在前形式 `b = a * c`；③`Matrix.rank_submatrix_le _` 的 `_` 直接配 `(M.map f)` 目标会触发 whnf 发散超时（map 与 submatrix 头不匹配、metavar 卡死）——须先写 `(M.map f).submatrix r c` 形式再经 `Matrix.submatrix_map` 转换；④`set_option maxHeartbeats … in` 必须放在 docstring **之前**；⑤`hle.trans (le_of_eq h.symm)` 方向易反——链式 `≤` 是 `lower.trans upper`，等式转不等式用 `le_of_eq (h.symm)` 得下界起点；⑥RingHom 系 `map_add/map_mul` 与 `hcast`（f→plain cast）同表时，hcast 先火则 `Int.cast_add/Int.cast_mul` 才是生效分支。
- 下一步：①结构化扰动 `E = U·diagonal·U⁻¹`（镜像对称基下对角，相似变换保秩）；②`R < r` 相图区域的 `Ki ≠ 0` 显式实例与 `R + K = r` 紧性；③定量核空间步 `rank B ≥ (1−ε²)·r`（Feng §4.3）；④把 `goldbachCount_le_grid_rank_of_modCongr` 与 `ErrorTradeoff` 合并成「同余 ⇒ R ≥ r，且误差预算下界 K ≥ r − R」的完整相图叙述。

### 6.18 `GranularRigidity.lean` —— 粒度吸附刚性：贴近性 < 1 ⇒ 无条件全秩下界（2026-12-17 新增，原创）

落实 §6.17 的「下一步 ④」：把同余刚性与 `ErrorTradeoff` 的贴近性假设合并——**关键发现：格点是离散的，任何落在格点胞腔内的矩阵都会被吸附到精确展平上，于是 §6.12 的相图刚性以最强形式生效，且不再需要 `hF`（能量上界）、`hRs`（秩预算）、`hexpo`（指数条件）三个假设中的任何一个**。

- **吸附引理** `flattenInt_eq_of_close (n) (L : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hclose : ∑∑ ((L i j : ℝ) − goldbachFlatten n i j)^2 < 1) : L = flattenInt n`：整数格点离散性——若 `L ≠ flattenInt` 则某项 `|L i j − flattenInt n i j| ≥ 1`（`Int.one_le_abs` + `eq_of_sub_eq_zero`），该项平方 ≥ 1，与平方和 < 1 矛盾（`single_le_sum` 两层 + `linarith`）。
- **主定理** `goldbachCount_le_grid_rank_of_close (n) {b q R} (hq : 0 < q) (L Zi Ki) (hA : L = Zi/2^b + 2^q·Ki 逐项) (hclose : ∑∑ (L − goldbachFlatten)^2 < 1) (hrank : rank Ziℚ ≤ R) : goldbachCount n ≤ R`。证明链：吸附 ⇒ `L = flattenInt` ⇒ ℤ 层 `Zi = 2^b·flattenInt − 2^{q+b}·Ki`（ℝ 层消分母 + `Int.cast_injective`）⇒ 素数子块 `ZiS = 2^b·(permBlockInt − 2^q·KiS)` ⇒ 行列式 `(2^b)^r·det(permBlockInt − 2^q·KiS) ≠ 0`（`q ≥ 1`，复用 `DivisibleRank.permBlockInt_perturb_det_ne_zero`）⇒ 子块满秩 `r` ⇒ `r ≤ rank Zi ≤ R`。
- **一致性实例** `flattenInt_close_grid_consistency`：`b = 0, Zi = flattenInt, Ki = 0, R = r` 满足全部假设（非空假设集，排除「假设无实例」空真）。
- **含义**：`ErrorTradeoff` 的贴近性假设（平方 Frobenius 误差 < 1）在整数格点上不是「近似」而是「精确」——closeness < 1 强制 `L` 与展平逐项相等，格点分解随之坍缩到 §6.13 的刚性相图。与 §6.17 的模同余版本互补：同余刚性不需要贴近性但要求 `L` 整数且与展平逐项同余；吸附刚性要求贴近性但允许任意 `b ≥ 1` 的 dyadic 缩放。两者共同覆盖格点相图的整个刚性区域。
- 编译/审计：8 轮迭代后 `lake env lean` exit=0 零错误零警告；`lake build GoldbachATG.GranularRigidity` OK（6984 jobs）；公理审计 3 条均仅 `[propext, Classical.choice, Quot.sound]`。
- 教训：①`refine` 位置参数全部加括号（`flattenInt n (0 : Matrix …)` 会被解析为过度应用）；②`push Not at h`（新语法）替代 push_neg；③`rw` 自动 `rfl` 闭合后勿再 `exact`（"No goals"）；④`single_le_sum` 外层须 `(f := …)` 显式；⑤`permBlockInt_perturb_det_ne_zero` 只有 3 个显式参数 `(n)(hq)(KiS)`，多余 `_` 会错位成第四参；⑥`simp only [Matrix.zero_apply, Int.cast_zero, mul_zero]; norm_num` 处理零矩阵 cast 恒等式（`div_one` 常多余）。
- 下一步：①结构化扰动 `E = U·diagonal·U⁻¹`（镜像对称基下对角，相似变换保秩）；②`R < r` 相图区域的 `Ki ≠ 0` 显式实例与 `R + K = r` 紧性；③定量核空间步 `rank B ≥ (1−ε²)·r`（Feng §4.3）；④同余刚性 × 误差预算的完整相图叙述（§6.17 下一步 ④ 的合并版，吸附刚性已补上贴近性侧）。

---

### 6.19 `KernelBound.lean` —— 定量核空间步：核每维由一份单位能量支付（2026-12-17 新增，原创）

落实 §6.18「下一步 ③」（即 Feng §4.3 的 step 1）：把「投影分解 ⇒ 核空间 ≥ (1−ε²)·r」中的定量核空间步形式化为独立引理。这是纯线性代数事实，不依赖哥德巴赫结构，可与任何展平/格点模块组合。

- **主定理** `rank_sub_one_ge_of_energy {r : ℕ} (L : Matrix (Fin r) (Fin r) ℝ) (C : ℝ) (hE : ∑ i, ∑ j, L i j ^ 2 ≤ C) : ((Fintype.card (Fin r) : ℝ) - C) ≤ ((1 - L).rank : ℝ)`：Frobenius 能量 ≤ C 的扰动 `L` 只能把 `1 − L` 的秩压低 `C` 个单位。
- **机制**：核空间每维由一份单位能量支付。设 `d = dim ker(1−L)`，B := 1−L；取核（经 ℓ² 等距 `WithLp.linearEquiv` 嵌入 EuclideanSpace）的标准正交基 `u₁,…,u_d`（`stdOrthonormalBasis ℝ ↥K'`，K' := ker(B.mulVecLin) 的映射像）。核向量上 B 恒等 ⇒ `L x = x`，故每个 `‖L xᵢ‖² = ‖xᵢ‖² = 1`（单位能量）。逐行 Bessel：`∑_i ⟪uᵢ, L_j⟫² ≤ ‖L_j‖² = ∑_k L_jk²`（`Orthonormal.sum_inner_products_le` + EuclideanSpace.norm_eq），对行求和（`Finset.sum_comm` 交换）得 `d = ∑_i ‖L xᵢ‖² ≤ ∑_{j,k} L_jk² ≤ C`。秩—零化度（`LinearMap.finrank_range_add_finrank_ker` + `Matrix.finrank_range_mulVecLin` + `Module.finrank_pi`）给 `rank B + d = r`，收尾 `linarith`。
- **与文献的对接**：Feng §4.3 两站误差模型 `B = Z + G`（Z 在 `2^{-b}` 格点、G 带 `2^q` 整除误差）中，投影分解给 `‖I − B‖²_F = (r − s) + ‖P − B‖²_F ≤ ε²·r` ⇒ `‖B‖_F ≤ ε·√s`。取 `L := 1 − B`、`C := ε²·r` 即本定理前提，输出 `rank B ≥ r − ε²·r = (1−ε²)·r`——正是文献的 step ①（核空间步）。它与本地 `RankBound.rank_lower_bound_of_grid`（step ②③ 的行列式下界 + AM–GM 上界）拼接，构成文献精化界 `R/r ≥ (1−ε²)·(q − log₂(1+ε))/(q+b)` 的完整本地化路线。
- **实现要点**（15 轮探针 + 3 轮编译）：①`set` 的 fvar 与内联 coe 链之间的 rfl/rw 匹配不可靠——核向量直接写 `(u i).ofLp`（`WithLp.ofLp`）不引入中间变量 x，`LinearEquiv` 不 set、写全名 `WithLp.linearEquiv 2 ℝ (Fin r → ℝ)` 保 coe 引理（`LinearEquiv.coe_toLinearMap`/`WithLp.coe_symm_linearEquiv`/`toLp_ofLp`）的语法匹配；②`Orthonormal` 是 ⟨∀ i, ‖v i‖ = 1⟩ ∧ Pairwise 结构，constructor 可拆，用 `KB.orthonormal.norm_eq_one`/`inner_eq_zero`；③`sum_inner_products_le` 输出中 `‖inner ℝ …‖` 的实范数用 `rw [Real.norm_eq_abs]` 失败（实例路径差异），`simp only [Real.norm_eq_abs, sq_abs] at hb` 成功；④`Real.sq_sqrt` 的非负前提在 `∑ ‖·‖²` 上 `positivity` 失效，须 `Finset.sum_nonneg fun j _ => sq_nonneg _`；⑤`ℕ` 层 `rank + d = r` 在 `linarith` 前必须 cast 到 ℝ（`exact_mod_cast`），`push_cast [h]` 对无 cast 项的等式不改写；⑥`Matrix.mulVecLin_apply : M.mulVecLin v = M *ᵥ v`（rw [← …] 把 mulVec 目标接到 ker 成员等式）。
- 编译/审计：`lake env lean` exit=0 零错误零警告（第 3 轮）；`lake build GoldbachATG.KernelBound` OK（6750 jobs）；公理审计 `#print axioms GoldbachATG.rank_sub_one_ge_of_energy` → 仅 `[propext, Classical.choice, Quot.sound]`。探针 `_probe_kernel.lean`、审计与日志文件已全部清理。
- 下一步：①把本定理与 `RankBound`/`DetUpper` 拼接成显式精化界引理（`R ≥ r·(1−ε²)·(q − log₂(1+ε))/(q+b)` 的 ℝ 层陈述，对应 Feng §4.3 合并式）；②两误差有限版价格界（Feng 式 (4.3)：α = log₂(1+3ε)、β = b/(b+q)、α+β < 1 时 (1−α−β)[w(Y) − P(Z)] ≤ …）的形式化评估；③结构化扰动 `E = U·diagonal·U⁻¹` 相似不变性（§6.18 下一步 ①）。

---

### 6.20 `Conditional.lean` —— 外部假设接口 × ATG 刚性：条件形式化路线（2026-12-17 新增，原创）

用户指令（m36085）：「结合别人已证的公理与相关引理继续推进，区别是用 ATG 方法」。落地方式：外部已证结果以**显式假设参数**进入（刻意不用 `axiom` 命令，公理审计保持零污染），ATG 方法（相图/刚性/割秩界）承担本地部分，两者拼接成可验证的条件定理。与 Goldbach-Proofs 社区「允许 import `ResearchSupport.GRH` 五定理」的实践兼容——将来换成具体 import 即可去假设化。

- **密度假设接口** `densityHyp (δ : ℝ) : Prop := ∀ n ≥ 4, δ·n/(log n)² ≤ goldbachCount n`：GRH 蕴含此式（δ 取绝对正常数）；singular series 启发式主项给出 δ ≈ 2·C₂ ≈ 1.32；有限 n 由数值验证覆盖。这是「别人的已证引理」进入框架的唯一入口，替换或实例化它即可升级定理等级。
- **条件强哥德巴赫** `strongGoldbach_of_density : densityHyp δ → 0 < δ → StrongGoldbach`：数论重量全部由外部假设承担，本地只做接口拼接——`δ·n/log²n > 0`（`Real.log_pos` + cast 单调）⇒ `goldbachCount n > 0` ⇒ `goldbachConv n > 0` ⇒ 素数对见证（`goldbachConv_pos_iff_exists`，需 `Finset.mem_range.mp` 把成员资格变成 omega 可用的线性约束）⇒ `IsGoldbachSum n`。含义：**猜想归约为单一密度假设**；GRH 若被形式化并证出密度下界，本定理立即去条件化。
- **条件割秩界（ATG 方法独有结论）**：`R_ge_of_density_of_close`（密度 × §6.18 吸附刚性）与 `R_ge_of_density_of_modCongr`（密度 × §6.17 同余刚性）：任何带格点分解 `L = Zi/2^b + 2^q·Ki`（`q ≥ 1`）且「`< 1`-贴近展平」或「素数行子块模 `2^q` 同余于展平」的近似，其格点部分秩满足 `δ·n/(log n)² ≤ R`。证明是两步拼接：外部密度给 `goldbachCount n` 的显式下界，本地刚性给 `goldbachCount n ≤ R`。同余侧不需要贴近性——覆盖更大的相图区域。
- **附带** `rank_flatten_ge_of_density`：密度 ⇒ `goldbachFlatten n` 自身的秩下界（`goldbachCount_eq_rank` 反向改写：目标里 rank 形态要 `rw [← goldbachCount_eq_rank]`，正向找不到 `goldbachCount n` 模式）。
- 编译/审计：第 2 轮 `lake env lean` exit=0 零错误零警告；`lake build GoldbachATG.Conditional` OK（6992 jobs）；公理审计 5 条全 `[propext, Classical.choice, Quot.sound]`。教训：①`Finset.mem_range.mp` 先把 `p ∈ range (n+1)` 转成 `p < n+1` 再 omega（omega 不展开 Finset 成员）；②`fun n h4 _ => …` 中 `n` 由 `h4` 类型推断时代码未引用 n，需 `_n` 消 warning。
- 下一步：①GRH 密度下界的具体形态调研（GRH ⇒ `goldbachCount n ≫ n/log²n` 的文献表述与可形式化强度）；②Feng 精化界拼接（KernelBound + RankBound → `R ≥ r(1−ε²)(q − log₂(1+ε))/(q+b)` 显式引理）；③同余刚性 × 密度的 `b ≥ 1` 相图区域完整条件叙述。
- **GRH 分层调研结论（2026-12-17，sources: [Goldston 例外集界 arXiv:1809.06920](https://arxiv.org/pdf/1809.06920v1)、[SDU MRC 条件证明报告](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf)、[DERZ 1997 via Prime Glossary](https://primes.utm.edu/glossary/xpage/OddGoldbachConjecture.html)）**：GRH **单独**只给例外集稀疏 `E(x) ≪ x^{1/2+ε}`（Hardy–Littlewood 1923），Goldston 改进到 `E(x) ≪ x^{1/2}·log³x`——例外集形态**不蕴含**逐点 `goldbachCount n ≥ δ·n/log²n`（个别 n 仍可能为零）。逐点密度下界需要 **GRH + 额外谱假设**：SDU 报告（李嘉旻/刘建亚谱路线、Hilbert–Pólya 算子 T_N 构造）证明——谱假设（所有谱零实幂恰为 1/2）或额外 GRH 型假设 + GRH ⇒ 每个充分大偶数 N 有 `≫_ϕ S(N)·N/(log N)²` 个 ordered representations 且都在 `[N/3, 2N/3]`。**对 `densityHyp δ` 的含义**：该假设的当前最弱已证入口是「GRH + 谱假设」等级而非 GRH 单独；`δ` 需吸收 singular series 均匀下界（`S(N) ≥ c/log log N`，经典）与区间限制 `[N/3,2N/3]`（ordered 计数与本地 `goldbachCount`（`p ∈ [0,n]` 全域计数）的关系：区间内 ordered 对 ⊆ 全域 ordered 对，`goldbachCount` 计 `p` 侧全域——区间界 ≤ 全域界，兼容）。DERZ 1997 的 GRH 三元哥德巴赫（`n > e^{e^{11.5}}` 验证范围外）只服务三素数，与二元密度无关。

### 6.21 `RefineBound.lean` —— Feng §4.3 精化界本地拼接：两界并陈（2026-12-17 新增，原创）

§6.20 下一步 ② 的落地：把 KernelBound（§6.19 的能量预算步）与 RankBound（行列式整除步）两条**独立**的下界拼成一个定理，完成 Feng（arXiv:2612.21913）§4.3 精化界 `R/r ≥ (1−ε²)·(q − log₂(1+ε))/(q+b)` 的本地可验证形式。

- **`rank_ge_of_two_error_budget`（投影步实例化）**：KernelBound 定理在 `L = 1 − B` 上的直接实例——若两误差矩阵 `B` 对恒等的偏离能量 `∑∑ ((1 − B) i j)² ≤ ε²·r`，则 `(1 − ε²)·r ≤ rank B`。实现要点：`hE` 签名直接写成矩阵 One 形式 `∑∑ ((1 : Matrix … ℝ) − B) i j ^ 2` 与 `rank_sub_one_ge_of_energy` 同形直传——绕开「`1 − B` 的 elaboration 歧义」：`(1 − B) i j` 会被 elaborator 展开成 `1 i j − B i j`（Pi-One）或 `if i = j then 1 else 0`（diagonal 展开），任何 `simpa`/`rfl` 桥都卡住，**同形签名直传是唯一干净路线**；`heq : (1 − (1 − B)) = B` 用 `ext i j; simp [Matrix.sub_apply, sub_sub_cancel]` 逐项证。
- **`rank_ge_of_log_bound`（log 界重排，纯 ℝ 代数）**：`2·q·s ≤ 2·(q+b)·R + s·L` 且 `q + b > 0` ⇒ `s·(q − L/2)/(q+b) ≤ R`。这是 `rank_lower_bound_of_grid` 结论的显式 `R ≥` 形态。证明：`push_cast at h` 统一 cast 形态后 `ring_nf; linarith`；反证分支 `mul_lt_mul_of_pos_right` 产出 `(X)*2 < (Y)*2` 与期望 `2*(Y) < 2*(X)` 形态不符——**calc 三段（ring 交换）绕开**；末步除法 `(q+b)·R/(q+b) = R`：`ring` 处理不了除法、`field_simp` 残留 cast 交换律、`mul_div_cancel₀` 系列签名不可靠——最终 `push_cast at hqbR ⊢; rw [div_eq_iff hqbR.ne']; ring` 三步搞定（`push_cast` 必须同时作用于假设与目标，否则 `div_eq_iff` 的分母模式 `↑(q+b)` 对不上目标里的 `↑q+↑b`）。
- **主定理 `two_sided_rank_lower_of_grid`（两界并陈）**：格点分解 `Zr = Zi/2^b`、`Gr = 2^q·Ki`、和可逆、能量预算 `C`、`R ≤ s`、`b·R ≤ q·(s−R)` 下同时得到（i）log 精化割秩下界 `s·(q − log₂(C/s)/2)/(q+b) ≤ R`（`L = log₂(C/s)` 是 Feng 的组合增益项）；（ii）投影秩下界 `(1 − ε²)·r ≤ rank(Zr + Gr)`（两误差预算）。**两界独立**：前者来自行列式的整除结构（DetLower→RankBound 链），后者来自能量分配（KernelBound 链）——constructor 两支各调一条，`rank_lower_bound_of_grid` 的输出形态（`2qs ≤ 2(q+b)R + s·log₂(C/s)`）恰好直接喂给 `rank_ge_of_log_bound`。
- 编译/审计：第 8 轮 `lake env lean` exit=0 零错误零警告；`lake build GoldbachATG.RefineBound` OK（6970 jobs）；公理审计 3 条全 `[propext, Classical.choice, Quot.sound]`。
- 教训：①cast 分裂：`↑(q+b)` 与 `↑q+↑b` 不是 syntactically 同项，`rw` 模式匹配失败的第一嫌疑——对假设和目标同时 `push_cast`；②`field_simp` 对已分配形态的残差（`(q·R + b·R)·c⁻¹ = R`）会卡住（⁻¹ 当原子，ring 视为非恒等式）——改走 `div_eq_iff` 把除法移到等式另一侧再 `ring`；③`mul_lt_mul_of_pos_right` 等引理的产出形态与期望的乘法顺序可能不同——用 calc 中间步 `by ring` 对齐比猜引理签名可靠；④矩阵字面量 `1` 在 apply 位置的 elaboration 有三种展开路径（Pi-One 应用 / diagonal if-then-else / Matrix.of），泛化签名要么显式 ascription 要么与消费端同形直传。
- 下一步：①把精化比 `R/r ≥ (1−ε²)(q − L/2)/(q+b)` 的显式陈述写出（`two_sided` 的两个界在 `r = rank(Zr+Gr)` 处耦合——还需 `r ≤ R` 侧的上界拼接，即 ErrorTradeoff 的 `R + K` 紧性分析）；②GRH 密度下界形态调研（§6.20 下一步 ① 仍在队列）；③同余刚性 × 密度 × `b ≥ 1` 相图区域完整条件叙述。
- **补记（同日）**：`refined_ratio_bound` 已写入 RefineBound §4——核空间下界 `(1−ε²)·r ≤ s` 与 log 重排界合并为 `(1−ε²)·r·c/(q+b) ≤ R`（`c = q − L/2 ≥ 0`），即 Feng 显式比值形式的本地形态；calc 四段（ring 变形 ×2 + `mul_le_mul_of_nonneg_right` + hR），一次编译通过（第 9 轮 exit=0），公理标准三。注意 `ε > 1` 时左端为负、界平凡——不需要 `ε ≤ 1` 假设。
- **补记 2（同日，队列 ① 落地）**：`goldbachCount_refined_ratio`（RefineBound §5）把精化比直接耦合到展平秩——RankBound 场景（格点分解、可逆、能量预算 `C`、`b·R ≤ q·(s−R)`）+ 增益非负（`log₂(C/s) ≤ 2q`）+ `goldbachCount n ≤ s` ⇒ `(1−ε²)·goldbachCount·(q − log₂(C/s)/2)/(q+b) ≤ R`。机制：`rank_lower_bound_of_grid` 给 `s·c/(q+b) ≤ R`；`ε² ≥ 0` 使 `(1−ε²)·goldbachCount ≤ goldbachCount ≤ s`（`mul_nonneg (sq_nonneg ε) + Nat.cast_le` + linarith）；乘非负增益因子 `c/(q+b)` 串联（calc 四段与 `refined_ratio_bound` 同构但 `r := goldbachCount n` 直接内联）。语义：**在可逆格点近似下，割秩预算 `R` 必须承载 `(1−ε²)` 比例的展平秩乘以增益因子**——`R` 与展平秩不再独立。实现注意：`goldbachCount` 定义在根模块 `GoldbachATG.lean`，`RankBound`（纯格点，只 import DetLower/DetUpper）不传递依赖它——RefineBound 需显式 `import GoldbachATG`（根，无环）。第 11 轮 exit=0 零警告；build OK（6972 jobs）；公理标准三。剩余开放点：`goldbachCount n ≤ s` 目前是显式假设（实际场景 `s = n+1` 时由 `goldbachRowSet_card_eq_goldbachCount + card_le_card` 可自动满足，下一步做成无条件实例）。
- **补记 3（同日，开放点关闭）**：`goldbachCount_le_card_succ : goldbachCount n ≤ n + 1`（`unfold goldbachCount` 后 `List.length_filter_le` + `List.length_range`——根模块的 `goldbachCount` 是 List 层定义，直接用 List 引理，无需 Rank.lean 的 Finset 引理）与 `goldbachCount_refined_ratio_nat`（`s = n+1` 自然维数实例：`hexpo : b·R ≤ q·((n+1)−R)` 与内层同形态直传、`hs : 0 < n+1` 由 `by simp`、`hgc` 由 `goldbachCount_le_card_succ`）——`goldbachCount_refined_ratio` 的假设侧全部自动化完成，剩余前提只有 RankBound 场景 + 增益非负。第 13 轮 exit=0 零警告；build OK（6972 jobs）；公理审计 2 条全标准三。教训：①根模块 `GoldbachATG.lean` 只 import Mathlib（不依赖 Rank.lean），从根拿 `goldbachCount` 时 List 层定义的伴随引理也是 List 层——`List.length_filter_le` 直取，不绕道 Finset；②nat 实例的 `hexpo` 必须与内层同形态 `q·((n+1)−R)`——想当然写 `q·n` 方向反了（`(n+1)−R ≤ n` 当 `R ≥ 1`，弱假设推不出强结论）。

### 6.22 `PhaseMap.lean` —— 相图综合：三刚性分区 × 双预算 × 精化界（2026-12-17 新增，原创）

§6.21 下一步 ① 的落地与 §6.23 相图总览的**形式化闭环**：把既有四条刚性链（ErrorTradeoff §6.14 的误差预算/纯格点刚性、GranularRigidity §6.18 的吸附刚性、ModRigidity §6.17 的模同余刚性）与 RefineBound §6.21 的精化界拼接进同一模块，让 §6.23 的分区叙述成为可编译的 Lean 陈述。

- **`grid_decomp_rat_of_real`（系数层桥接引理）**：ℝ 层分解恒等式 `L i j = Zi i j/2^b + 2^q·Ki i j` 蕴含 ℚ 层恒等式。相图两条主链使用不同系数层——GranularRigidity/ErrorTradeoff 的 `hA` 在 ℝ 层，ModRigidity 的 `hA` 在 ℚ 层——本引理统一分解前提，消除重复假设。证明三段：ℝ 层两端同乘 `2^b`（`mul_div_cancel₀` 消分母）→ `Int.cast_injective` 落回 ℤ 层枢纽 `2^b·L = Zi + 2^b·2^q·Ki` → `congrArg` 投入 ℚ 后用 `mul_left_cancel₀` 消去除法。
- **主定理 `goldbachCount_joint_bounds`（双界并陈）**：同一分解 + 同一贴近假设（`∑∑((L−flatten)²) < 1`，`q ≥ 1`）下**同时**得到 (i) 吸附刚性 `goldbachCount n ≤ R`（GranularRigidity 的无条件形态——吸附钉死全秩，不需要能量/秩预算/指数前提）；(ii) 误差预算 `goldbachCount n ≤ R + K`（ErrorTradeoff 的较松形态，保留误差部分秩 `K` 的显式角色）。秩前提并列给出两层系数形态：ℚ 层 `rank Zi ≤ R` 供 (i)，ℝ 层 `rank Zi ≤ R`、`rank Ki ≤ K` 供 (ii)——Mathlib 没有 Matrix 级 `injective rank_map` 引理，两层秩前提不可互推，并列直传是干净路线。实现要点：`goldbachCount_error_tradeoff` 的 `hA` 在 ℝ 矩阵 `A = L.map cast` 上陈述，用 `(b := b) (q := q)` 显式给隐参（refine 位置参数推断不出），`Matrix.map_apply` 逐项闭合。
- **相图分区 `goldbachCount_phase_partition`（三刚性三分支）**：`(hphase : 纯格点相 ∨ 同余相 ∨ 一般吸附相) → goldbachCount n ≤ R`——①纯格点相（`Ki = 0` 且吸附，**无需 `q ≥ 1`**）：ErrorTradeoff 的 `goldbachCount_rank_ge_of_pure_grid`；②同余相（素数行子块模 `2^q` 同余于展平，`q ≥ 1`，**无需吸附**）：ModRigidity 的 `goldbachCount_le_grid_rank_of_modCongr`，其 ℚ 层分解前提由 `grid_decomp_rat_of_real` 从 ℝ 层桥接；③一般吸附相（吸附 + `q ≥ 1`）：GranularRigidity 的 `goldbachCount_le_grid_rank_of_close`。`rcases hphase with ⟨hKi, hclose⟩ | ⟨hq, hcong⟩ | ⟨hq, hclose⟩` 三分支各 `exact` 对应定理——§6.23「相图分区」一段的逐行形式化。
- **精化界 × 预算联合 `goldbachCount_refined_and_budget`**：RankBound 场景（`s = n+1` 统一 RefineBound 的 `Matrix (Fin s)` 与 GranularRigidity 的 `Matrix (Fin (n+1))` 维数）下同时得到 (i) Feng 精化比 `(1−ε²)·r·(q − log₂(C/s)/2)/(q+b) ≤ R`（`goldbachCount_refined_ratio_nat`，其 `hgc` 由 `goldbachCount_le_card_succ` 自动满足）；(ii) 吸附刚性 `r ≤ R`。两界机制互补：前者行列式整除 + AM–GM，后者格点离散吸附——constructor 两支各调一条。
- 编译/审计：第 3 轮 `lake env lean` exit=0 零错误零警告；`lake build GoldbachATG.PhaseMap` OK（6996 jobs）；公理审计 4 条全 `[propext, Classical.choice, Quot.sound]`。
- 教训：①rw 一条即重写全部匹配项，链式 rw 时用局部 `have` 隔离中间恒等式；②`(((z : ℤ) * L i j : ℤ) : ℚ)` 双重 ascription 语法报错——分解恒等式桥接走 `Int.cast_injective`/`congrArg` 而非嵌套 cast 重写；③refine 调用的隐参 `{b q}` 推不出时显式 `(b := b) (q := q)`；④`Int.cast_natCast` 模式匹配不到（cast 链靠 defeq 由 exact 闭合）；⑤`mul_right_cancel₀` 需因子在右侧，`2^b` 在左时用 `mul_left_cancel₀`；⑥命名空间 `GoldbachATG` 下全名不含模块名（审计探针写 `GoldbachATG.定理名` 而非 `GoldbachATG.PhaseMap.定理名`）。
- 下一步：①开放前沿 1 的相图表述升级——把「`b ≥ 1` 且无贴近且不同余」区域的无界性做成形式化定理（当前三分支分区是该区域外的完备覆盖）；②`R + K` 紧性（§6.23 前沿 2）仍开放；③`densityHyp` 去条件化（§6.20 队列 ③ 仍在）。

### 6.23 相图总览：条件矩阵与开放前沿（2026-12-17 新增）

把 §6.13–§6.21 各模块的主定理放进同一张条件表，按「展平附近的相结构」统一组织。记 `r = goldbachCount n`；格点分解 `A = Zi/2^b + 2^q·Ki`（`b` 为格点分母指数，`q` 为整除误差指数），`R` 为格点部分秩预算，`K` 为乘性误差秩预算，`s` 为两误差模型 `B = Zr + Gr` 的秩。

**条件矩阵**（✓ 需要 / — 不需要）。列名：贴 = 贴近性 `∑∑(A−flatten)² < 1`；q≥1；纯格 = `Ki = 0`；同余 = 素数行子块模 `2^q` 同余于展平；可逆 = 格点和 `Zr + Gr` 可逆；能 = 能量预算 `C`（`hF`/`hE`）；指 = 指数条件 `b·R ≤ q·(r−R)`；密 = 外部 `densityHyp δ`：

| 定理（模块） | 贴 | q≥1 | 纯格 | 同余 | 可逆 | 能 | 指 | 密 | 结论形态 |
|---|---|---|---|---|---|---|---|---|---|
| `goldbachFlatten_grid_phase_eq`（DivisibleRank） | — | ✓ | — | — | — | — | — | — | `R = r`（`b=0` 相被钉死） |
| `goldbachFlatten_grid_phase_no_high_b` | — | ✓ | — | — | — | — | ✓（另需 `b≥1`） | — | `False`（`b≥1` 相无实例） |
| `goldbachFlatten_grid_phase_zero` | — | — | — | — | — | — | — | — | 存在实例（`q=0` 相：`R = 0`） |
| `goldbachFlatten_grid_phase_nontrivial` | — | ✓ | — | — | — | — | — | — | 存在非平凡实例（`R = r`） |
| `flattenInt_eq_of_close`（GranularRigidity） | ✓ | — | — | — | — | — | — | — | `L = flattenInt`（吸附） |
| `goldbachCount_le_grid_rank_of_close`（GranularRigidity） | ✓ | ✓ | — | — | — | — | — | — | `r ≤ R`（无条件全秩） |
| `rank_flattenInt_mod_congr_ge`（ModRigidity） | — | ✓ | — | ✓ | — | — | — | — | `rank L ≥ r` |
| `goldbachCount_le_grid_rank_of_modCongr`（ModRigidity） | — | ✓ | — | ✓ | — | — | — | — | `r ≤ R` |
| `goldbachCount_error_tradeoff`（ErrorTradeoff） | ✓ | — | — | — | — | — | — | — | `r ≤ R + K` |
| `goldbachCount_rank_ge_of_pure_grid`（ErrorTradeoff） | ✓ | — | ✓ | — | — | — | — | — | `r ≤ R` |
| `strongGoldbach_of_density`（Conditional） | — | — | — | — | — | — | — | ✓（+`δ>0`） | `StrongGoldbach` |
| `R_ge_of_density_of_close`（Conditional） | ✓ | ✓ | — | — | — | — | — | ✓ | `δ·n/log²n ≤ R` |
| `R_ge_of_density_of_modCongr`（Conditional） | — | ✓ | — | ✓ | — | — | — | ✓ | `δ·n/log²n ≤ R` |
| `two_sided_rank_lower_of_grid`（RefineBound） | — | — | — | — | ✓ | ✓ | ✓（另需 `R≤s`） | — | 双界并陈（见精化层） |
| `goldbachCount_refined_ratio_nat`（RefineBound） | — | — | — | — | ✓ | ✓ | ✓（`s=n+1`） | — | `(1−ε²)·r·c/(q+b) ≤ R` |

**相图分区**——从展平点 `goldbachFlatten n` 向外，按刚性机制覆盖的区域分层：

- **精确展平层（DivisibleRank 四相，§6.13）**：相点 `A = goldbachFlatten n`（无误差）被完全分类——「秩下界 + 整除刚性」在此升级为**等式刚性**。
  - **`b = 0` 相**（`phase_eq`）：`q ≥ 1` 时任何实例的 `R` 被钉死在 `R = r`；
  - **`b ≥ 1` 高格相**（`phase_no_high_b`）：`hexpo` 强迫 `b·r = 0`，与 `b ≠ 0, r > 0` 矛盾——**该相无实例**；
  - **`q = 0` 实例相**（`phase_zero`）：`Zi = 0, Ki = flattenInt, b = 1, R = 0` 的平凡实例存在——整除误差指数消失时刚性失效；
  - **非平凡相**（`phase_nontrivial`）：`b = 0` 侧含显式非平凡实例（`Zi = (1−2^q)·flattenInt`，二者非零）。
  - 合读：**精确展平这一相点只有 `b = 0`（或平凡 `q = 0`）可行**；真实矩阵要进入格点框架必须允许 `A ≠ goldbachFlatten n` 并取 `b ≥ 1`。
- **近似层（GranularRigidity vs ErrorTradeoff）**：两条路线共用「贴近性 < 1」但强度不同。
  - `GranularRigidity`（§6.18）：整数格点离散性 ⇒ 吸附引理把贴近 < 1 的整数矩阵逐项钉死为精确展平，相图刚性随之以最强形式生效——**主定理 `goldbachCount_le_grid_rank_of_close` 无条件给出 `r ≤ R`，`hF`/`hRs`/`hexpo` 全部不需要**，且允许任意 `b ≥ 1` 与非零 `Ki`（吸附后 `Ki` 不再提供降秩自由度）；
  - `ErrorTradeoff`（§6.14）：不要求 `q ≥ 1`、允许 `Ki ≠ 0`，但结论退为 `r ≤ R + K`——**降秩只能由乘性误差秩预算 `K` 买单**；其推论 `pure_grid`（`Ki = 0`）恢复 `r ≤ R`；
  - 强弱关系：在交叠区域（贴近 < 1 且 `q ≥ 1`）**Granular 严格强于 ErrorTradeoff**；`q = 0` 区域 Granular 失效（`phase_zero` 的 `R = 0` 实例存在），只剩 ErrorTradeoff 的预算不等式约束可行域。
- **同余层（ModRigidity，§6.17）**：**覆盖最大的刚性**——只要求素数行子块模 `2^q` 同余于展平（子块 det ≡ ±1 (mod `2^q`) ⇒ 可逆 ⇒ 子块满秩 `r`）。
  - **完全不需要贴近性**：对任意 `b` 与任意大小的加性误差成立；
  - 格点推论 `goldbachCount_le_grid_rank_of_modCongr`：同余区域内任何声称 `R < r` 的格点分解直接违约——`DivisibleRank` 的 `b ≥ 1` 无实例结果由此获得无贴近性版本。
- **外部假设层（Conditional，§6.20）**：`densityHyp δ`（`∀ n ≥ 4, δ·n/log²n ≤ goldbachCount n`）是外部已证结果进入框架的唯一显式假设入口（刻意不用 `axiom`，公理审计零污染）。
  - **乘积结论**：密度 × 吸附刚性（`R_ge_of_density_of_close`）与密度 × 同余刚性（`R_ge_of_density_of_modCongr`）——同余侧不需贴近性，覆盖更大相图区域；两式均把 `r` 兑换成显式下界 `δ·n/log²n ≤ R`；
  - **猜想归约**：`strongGoldbach_of_density : densityHyp δ → 0 < δ → StrongGoldbach`——数论重量全部由外部假设承担；
  - **假设等级**：当前最弱已证入口是「GRH + 谱假设」而非 GRH 单独（§6.20 调研）。
- **精化层（RefineBound，§6.21）**：两条**独立**下界并陈——(i) 行列式整除链（DetLower→RankBound）给 log 精化割秩下界 `s·(q − log₂(C/s)/2)/(q+b) ≤ R`；(ii) KernelBound 能量链给投影下界 `(1−ε²)·r ≤ rank(Zr+Gr)`。
  - **显式比值** `goldbachCount_refined_ratio_nat`：**`(1−ε²)·r·c/(q+b) ≤ R`，增益 `c = q − log₂(C/s)/2 ≥ 0`**——定量增益恰是 `log₂(C/s)` 项；
  - 极端退化：`C = r`（展平自身能量）时 log 项消失，退化为 `q·r ≤ (q+b)·R`；`ε > 1` 时左端为负、界平凡（无需 `ε ≤ 1` 假设）。

**开放前沿**：

1. **真正的开放区**：`b ≥ 1` 且贴近性 ≥ 1 且素数子块不同余的区域——吸附（需贴）、同余（需同余）、精确相图（需 `b=0`）三个机制均不覆盖，**目前对格点部分秩无任何下界**。
2. ~~`Ki ≠ 0` 实例的误差预算紧性 `R + K = r` 未证~~ **已闭合（2026-12-18，§6.49 `NonzeroErrorTight.lean`）**：n=4 处 `T={2}` 给出 `Ki≠0`、`R=0<goldbachCount 4=1`、`rank Zi + rank Ki = goldbachCount 4` 的显式紧实例；一般 n 的 `R<r` 紧实例由 §6.51 `TightGeneralN.lean` 在显式正性前提 `hg : 0 < goldbachCount n` 下构造（取 `T = goldbachRowSet n`、`R=0`、`K=goldbachCount n`）；去掉 `hg` 的构造等价于待证正性本身。
3. `densityHyp` 的已证入口需 GRH + 谱假设等级；GRH 单独只给例外集稀疏（`E(x) ≪ x^{1/2}·log³x`），**不蕴含逐点密度**（个别 `n` 仍可能为零）。

下一步建议：①构造 `Ki ≠ 0` 且 `R < r` 的显式实例并验证 `R + K = r` 紧性（关闭前沿 2，同时缩小开放区 1 的相图表述）；②结构化扰动 `E = U·diagonal·U⁻¹`（镜像对称基下对角，相似变换保秩）扩展刚性实例族（§6.18 下一步①）；③把 GRH+谱假设的密度下界做成可形式化的具体形态，逼近 `densityHyp` 的去条件化。
### 6.24 `SpectralPerturb.lean` —— 结构化扰动的相似不变性：可逆判据的一般化（2026-12-17 新增，原创）

GridInstance（单点）/DiagPerturb（对角）是「可逆扰动」的两个具体实例；本模块把机制抽象到相似型结构化扰动 `U * (diagonal d + c • 1) * U⁻¹`（`K` 域，`m` 有限指标），回答「什么样的扰动保持格点子块可逆」的一般判据。

**六条定理**（全部 `[propext, Classical.choice, Quot.sound]`，零 sorry）：

1. `similarity_det_eq`：行列式相似不变 `det (U * M * U⁻¹) = det M`。`det_mul` 两次展开后剩 `(det U · det M) · det(U⁻¹)`，其中 `det(U⁻¹) = (det U)⁻¹` 由 `h1 : det U · det(U⁻¹) = 1`（`← det_mul` + `mul_nonsing_inv` + `det_one`）经 `eq_inv_of_mul_eq_one_left`（注意其方向是 `a = b⁻¹`，需补 `inv_inv`）给出；末段 `field_simp` 消去 `(det U)⁻¹`。
2. `rank_similarity_eq`：秩相似不变。上链 `rank_mul_le_left (U*M) U⁻¹` + `rank_mul_le_right U M`；下链经恒等式 `U⁻¹ * (U * M * U⁻¹) * U = M`——**证明技巧**：`simp only [← mul_assoc, nonsing_inv_mul U hU, one_mul]` 左结合归一化（U⁻¹*(U*M) → (U⁻¹*U)*M → M）后剩 `(M*U⁻¹)*U`，再 `rw [mul_assoc, nonsing_inv_mul U hU, mul_one]` 右旋折叠。教训：`← mul_assoc` 的 syntactic 匹配在混合结合形态下会命中最外层 `a*(b*c)` 而非目标位置，分两步（先全左化再右旋）可控。
3. `diagonal_add_const_det_ne_zero`：对角平移判据 `det (diagonal d + c • 1) = ∏ i (d i + c) ≠ 0`（`diagonal_add` + 逐项 ext + `det_diagonal` + `Finset.prod_ne_zero_iff.mpr (fun a _ => hd a)`）。**判据形式**：谱平移取 `d j + c`（非 `c + d j`），与逐点消去分支的 `mul_eq_zero` 第一分量顺序对齐。
4. `similarity_mulVec_zero_iff`：核共轭转移 `M *ᵥ v = 0 ↔ (U * M * U⁻¹) *ᵥ (U *ᵥ v) = 0`。核心是 `mulVec_mulVec`（`M *ᵥ N *ᵥ v = (M*N) *ᵥ v`，即嵌套→乘积为正向 rw）与 `mul_assoc` 的配合：折叠后矩阵 `((U*M)*U⁻¹)*U` 经 `mul_assoc`（外层先匹配，恰好右旋出相邻 `U⁻¹*U`）+ `nonsing_inv_mul` + `mul_one` 得 `U*M`，再 `← mulVec_mulVec` 展回嵌套对 `h` 作用。
5. **主定理** `similarity_kernel_zero`：每个谱平移 `d j + c ≠ 0` ⇒ 结构化扰动核为零。证明路线（比直接折叠 h 干净）：①`hvp : U *ᵥ (U⁻¹ *ᵥ v) = v`（`U`/`U⁻¹` 相邻，一次折叠）；②经 `similarity_mulVec_zero_iff U W hU` 把 `h : (U*W*U⁻¹)*ᵥv = 0` 转移为 `W *ᵥ (U⁻¹*ᵥv) = 0`（`rw [iff, hvp, h]`——**iff 当 rewrite 用**是本轮关键技巧）；③`congrFun hw i` 逐点 + `mulVec_diagonal` + `mul_eq_zero` 消去（`resolve_left (hd i)`）；④`funext` 收拢 + `← hvp` 还原。
6. `similarity_rank_card`：判据成立 ⇒ 满秩 `rank = card m`（`similarity_det_eq` 桥 + `rank_of_det_ne_zero`）。

**与相图的关系**（§6.23 「可逆」列的一般化）：格点子块扰动可逆 ⇔ 扰动谱在每个基线特征（镜置槽特征 `c₁`）处的平移 `d j + c₁ ≠ 0`。单点扰动是 `d` 集中一点的特例；DiagPerturb 的镜像对判据 `d x·d(mirrorP x) ≠ 1` 与本判据在 `U`-对角化基下相互印证。开放方向：`U` 为整数矩阵时的整环版（`IsUnit det` 在 ℤ 上退化到 ±1）、判据与模 `2^q` 同余刚性的组合。

**教训汇总**：①`eq_inv_of_mul_eq_one_left` 方向是 `a = b⁻¹`（不是 `b = a⁻¹`），补 `inv_inv`；②`simp only [← mul_assoc, ...]` 全左化是处理混合结合形态重排的可控套路；③`mulVec_mulVec` 嵌套→乘积是正向 rw，乘积→嵌套用 ←，别混；④iff 引理可直接 `rw`（`rw [iff_lemma, h1, h2]` 链式转移）；⑤`Finset.prod_ne_zero_iff.mpr` 需要成员形式 `fun a (_ : a ∈ univ) => …`。

### 6.25 OpenRegion：开放区反例实例（2026-12-17，多智能体并行交付 1/3）

`GoldbachATG\OpenRegion.lean`（8 定理）。**目标**：证明相图三分支分区（§6.23：纯格 / 模同余 / 贴近吸附）之外的「开放区」非空，且刚性结论 `goldbachCount n ≤ R` 在该区可假——分区是完备叙述（覆盖区内各有界）而非全域真理。

- 实例（n = 5，素对 (2,3),(3,2)，`goldbachCount 5 = 2`）：`Zi = 0`、`Ki = 全 1`、`b = q = 1`、实版 `L = 全 2`。分解恒等式 2 = 0/2 + 2·1 ✓；非贴近取单项 (2,0)：(2−0)² = 4 ≥ 1（两次 `Finset.single_le_sum` 提升）；`rank (Zi.map cast) ≤ 0`（`Matrix.rank_zero`）；`goldbachCount 5 = 2`（`goldbachCount_eq_goldbachRowSet_card` + `ext p` + `fin_cases p <;> decide`）。
- **主定理** `openRegion_nonempty`：∃ b q L Zi Ki，`1≤b ∧ 1≤q ∧ Ki≠0 ∧ 分解 ∧ 平方距离和 ≥ 1 ∧ rank ≤ 0 ∧ goldbachCount 5 = 2`。`openRegion_rank_lt_count`：同实例 `rank (Zi.map cast) < goldbachCount 5`——三刚性链结论在开放区被打破。
- `openRegion_modCongr_premise_fails`：ℤ 版实例（L=全2/Zi=0/Ki=全1/b=q=1/R=0）满足 `goldbachCount_le_grid_rank_of_modCongr` 除同余外全部前提，且 `¬∀ i j : PIdx 5, L ≡ flattenInt (mod 2^q)`（`ZMod.intCast_zmod_eq_zero_iff_dvd` + `dvd_refl 2` 得 1 = 0）——同余前提不可省略。
- **教训**：①`¬∀` 优先级——`¬(A∧B)` 必须加括号否则匿名构造器字段错位；②Fin 元素统一用 `(2 : Fin 6)` 字面量，`⟨2, by decide⟩` 与 simp 归一化形态不匹配；③hcong 索引须 `PIdx 5`（裸 Fin 元素类型拒绝）；④`ZMod.intCast_eq_intCast` 不存在，走 `ZMod.intCast_zmod_eq_zero_iff_dvd`；⑤**`native_decide` 会引入 `Lean.ofReduceBool` 破坏公理审计**（Convolution.lean 用了它，本模块刻意绕开）。

### 6.26 BudgetTight：误差预算紧性（2026-12-17，多智能体并行交付 2/3）

`GoldbachATG\BudgetTight.lean`（10 声明，249 行）。**目标**：证明 `ErrorTradeoff` 的预算界 `goldbachCount n ≤ R + K` 取等实例存在——预算不可改进。

- `rank_le_one_of_rows_le_span`：通用判据（每行 ∈ span{v} ⇒ rank ≤ 1；`Matrix.finrank_span_range_row` + `Submodule.finrank_mono (span_le.mpr hspan)` + `finrank_span_singleton`/`span_singleton_eq_bot` 分类）。
- 实例（n = 5）：`Ki` = 素行块 {2,3} 第 2 列单位向量（rank ≤ 1）、`Zi = 2·(flattenInt 5 − Ki)`（rank ≤ 1）、`b = 1, q = 0`、`A = Zi/2 + Ki = flattenInt 5` 精确成立 → 贴近平方和 = 0 < 1。`goldbachCount_error_tradeoff_tight`：全部假设成立且 `goldbachCount 5 = 2 = 1+1 = R+K` 取等。
- **最小预算定理** `goldbachCount_error_tradeoff_minimal_budget`：任意满足假设（b=1,q=0）的实例必有 `2 ≤ R + K`——与取等实例合并证明预算界在 n=5 恰好紧。
- **教训**：①`if_pos`/`if_neg` 已弃用，本版 Mathlib 用 `ite_eq_left : c → (if c then t else e) = t` / `ite_eq_right`（直接蕴含非 Iff，勿加 `.mpr`）；②`Fin.val_inj.mpr` 在输出类型约束位置卡死（`↑?m = ↑?m` 统一失败），`.mp` 方向正常——一律 ℕ 级 by_cases + `Fin.val_inj.mp`；③`Submodule.finrank_mono` 参数须先 `span_le.mpr` 转 Set-⊆；④`simp only [tightZi]` 须在 rw 前展开 def；⑤`ErrorTradeoff.lean` 不传递导入 Spectral——`flattenInt_cast` 需显式 `import GoldbachATG.Spectral`。

### 6.27 SpectralPerturbInt：整环版判据 + 模同余组合（2026-12-17，多智能体并行交付 3/3）

`GoldbachATG\SpectralPerturbInt.lean`（8 定理，213 行）。**目标**：§6.24 末开放方向的兑现——`U` 整数时的整环版 + 判据与模 `2^q` 同余刚性的组合。

- 泛化：`similarity_det_eq_int`（`[CommRing K]` + `IsUnit U.det`，不用 `field_simp`——`h1 : U.det * (U⁻¹).det = 1` + `mul_assoc`/`mul_comm` 重排 + `one_mul`）、`similarity_mulVec_zero_iff_int`、`similarity_kernel_zero_int`（+ IsDomain，`mul_eq_zero` 逐点）、`similarity_rank_card_int`。
- **核心新定理** `similarity_congr_det_ne_zero`：`1 < s` ∧ `IsUnit c` ∧ `∀ j, s ∣ d j` ∧ `IsUnit U.det` ⇒ `(U * (diagonal d + c•1) * U⁻¹).det ≠ 0`。证明：`Matrix.smul_one_eq_diagonal` 把 `c•1` 化成 `diagonal (fun _ => c)`（该引理可匹配加性 zsmul 项）→ det = ∏(c + d j) → `ZMod s` 层 `d j` 项全消（`ZMod.intCast_zmod_eq_zero_iff_dvd`）→ `φ(det) = φ(c)^card` 是单位幂 → `IsUnit.ne_zero`（`Nontrivial (ZMod s)` 由 `Fact (1 < s)`）→ det = 0 矛盾。`similarity_congr_det_ne_zero_two_pow`：`s = 2^q` 特例与 ModRigidity 口径对齐——**谱 2^q 整除、基线 c 为单位、扰动可逆基的结构化扰动恒非奇异**：同余刚性 × 任意可逆基扰动的组合判据。
- rank 版：`similarity_congr_rank_card`（整环直接版——探针确认 `rank_of_det_ne_zero` 只需 `[CommRing][IsDomain]`）、`similarity_congr_rank_map_rat`（ℚ 化，`RingHom.map_det` 桥）。
- **教训**：①`c • 1` 的 SMul 实例是加性 zsmul（`ZSMul.toSMul`，非逐点乘法 smul）——逐点 simp 出 `↑c j j` 残余，先 `rw [Matrix.smul_one_eq_diagonal]`；②`(∏ i : m, c + d i)` binder 悬空导致 unknown identifier——显式 `Finset.prod Finset.univ (fun i : m => c + d i)`；③prod_congr 分支里 `↑` 双重身份（`⇑(Int.castRingHom …)` vs 普通 `Int.cast`）pp 同形难分辨——用 `exact (map_add …).trans (by simp only […])` term 级桥接。

### 6.28 多智能体并行批次 II：五模块交付（2026-12-17）

用户指令「默认走三个及以上，最多十个智能体并行」——五个子智能体同时开工，全部交付、逐个 root 验收（编译 + grep sorry/native_decide + 公理审计复核）、全量 build 10 jobs 增量全绿、commit `9f14110` 之后新 commit。

#### 6.28.1 MultiPointPerturb：多点镜像槽扰动（`GoldbachATG\MultiPointPerturb.lean`，5 声明）

单点 `singleEntry` → 任意点集 `T ⊆ 素行集`：`multiEntry T` 每行 i∈T 在镜像槽 (i, mirror i) 放单位扰动。**核刚性**：c₁≠0 ∧ c₁+c₂≠0 ∧ (c₁•permBlockR + c₂•multiEntry T) *ᵥ v = 0 ⇒ v = 0——逐点两种 x 都给 v (mirrorP x) = 0，对合 mirrorP 满射收尾（**比单点版更整齐**：无需两分支讨论）。主定理 `rank_multiPerturb_eq`：任意 T 下 `rank (c•permBlockInt + multiEntry T) = goldbachCount n`（照 rank_singlePerturb_eq 结构：obtain ⟨M,hM⟩ + 支撑上界 + ℚ 层核刚性给 det≠0 + le_antisymm）。
坑：`Matrix.map_add` 在 ℚ 化上下文把 f 统一成恒等（Application type mismatch）——绕开矩阵级 map_add，`ext i j` 逐点 `map_apply + add_apply`。

#### 6.28.2 ZeroSlice：R=0 切面刻画（`GoldbachATG\ZeroSlice.lean`，9 定理）

**分区空隙精确化**：Zi = 0（ℚ 化秩 ≤ 0 ⇒ Zi = 0）、q ≥ 1、素对存在时三分支**全不可满足**：
- 禁贴近：`zero_slice_close_absurd`——Zi=0 ⇒ L = 2^q·Ki（Int.cast_injective 逐项读出）⇒ 吸附定理钉死 2^q•Ki = flattenInt n ⇒ 素行镜像项 2^q·Ki = 1 ⇒ 2^q ∣ 1 ⇒ q = 0 矛盾；
- 禁同余：L ≡ 0 vs flattenInt ≡ 1 (mod 2^q)；
- 禁纯格：L = 0 距素行项恰平方 1。
综合定理 `zero_slice_partition_gap`（析取否定，**与 b 无关**）。**对偶正结果** `zero_slice_q_zero_reachable`：q=0 时 R=0 完全可达（L = Ki = flattenInt n，距离恰 0）——禁区精确归因于 q ≥ 1。
坑：`Matrix.map_zero` 带旁目标 `↑0 = 0`（最隐蔽，pp.explicit 定位）；`rw` 留尾 `⊢ ↑1 = 1` 补 simp；`push_neg` 弃用改 `push Not at h`。

#### 6.28.3 BudgetTightGeneral：一般 n 预算逐点取等（`GoldbachATG\BudgetTightGeneral.lean`，4 定理 + 3 定义）

任意 T ⊆ goldbachRowSet n 的切分构造：genKi = T 行的镜像单位向量（rank ≤ |T|）、genZi = 2(flattenInt − genKi)（T 行与展平行 e_{mirror i} **逐项相消** ⇒ 支撑行 = S∖T ⇒ rank ≤ g−|T|，`flattenInt_row_prime` 新引理）、genA = flattenInt 精确（q=0，贴近 0）。主定理 `budget_tight_general`：**每个切分水平取等** `goldbachCount n = (g−|T|)+|T|`——预算界在所有中间水平都紧。端点：T=∅ 纯格（R=g）、T=S 全误差（Zi=0，衔接 OpenRegion/ZeroSlice）。
坑：`.row p` 阻挡 `Matrix.map_apply`——先建无 .row 的 have 再 defeq 传入；∃ 绑定顺序 Zi/Ki/A 与匿名构造器顺序错位会静默类型错。

#### 6.28.4 CountBound：goldbachCount 组合计数界（`GoldbachATG\CountBound.lean`，15 条）

- `goldbachCount_le_primeCounting`：素行集 ⊆ Nat.primesLE n ⇒ r ≤ π(n)；
- `goldbachCount_le_double_primeCounting_half`：按 p ≤ n/2 分半，高半经镜像单射入低半 ⇒ r ≤ 2π(n/2)；
- 镜像结构：`goldbachRowSet_mirror_image`（S.image mirror = S）、`selfMirror_card_le_one`（不动点至多一个）；
- **奇偶定理**：`card_mod_two_of_mirror_closed`（镜像封闭集基数奇偶 = 不动点个数奇偶，一般引理）⇒ `goldbachCount_odd_iff : goldbachCount n % 2 = 1 ↔ ∃ k, 2·k = n ∧ Nat.Prime k`（存在形式避开 n 奇时 Prime (n/2) 假命题陷阱）。
坑：`Nat.primeCounting'` 是 List-based 不通 Finset——改 `Nat.primesLE` + `Nat.primesLE_card_eq_primeCounting`；`card_insert_of_not_mem` 已改名——union+disjoint 路线绕开 ite。

#### 6.28.5 CongrUnit：单位倍数同余刚性（`GoldbachATG\CongrUnit.lean`，4 定理）

同余区扩宽：素行子块 ≡ **c·permBlockInt**（c 奇 = ZMod (2^q) 单位）⇒ det ≠ 0（φ(det) = c'^card·(±1) 单位幂，`IsUnit.ne_zero`）⇒ rank ≥ goldbachCount n ⇒ 主推论 `goldbachCount_le_grid_rank_of_modCongr_unit`（分解 + 单位倍数同余 ⇒ goldbachCount ≤ R）。`modCongr_unit_of_congr`：c=1 与 ModRigidity 一致性检查。
坑：`Nontrivial (ZMod 2^q)` 手搓（Mathlib 只有 ZMod (n+2) 实例）——⟨⟨0,1,…⟩⟩ + `ZMod.one_eq_zero_iff` + `Nat.one_lt_pow` + omega，linter 要求 `have` 非 `haveI`；`hsub` 加法交换序补 ring；`Mathlib.Algebra.Matrix.Determinant.Basic` 无 olean 用 `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`。

#### 并行工程纪要

- `multi-point` 首派因上下文额度耗尽未产出文件（只完成勘察）——重派 `multi-point-2` 带勘察结论从零写，一次收敛。**经验：brief 内嵌勘察结论（签名、真实形态、坑）能显著缩短新 agent 的探索期**。
- 五模块相互独立、文件无交集，公共文件（README/研究文档）由主控最后统一同步——零冲突。
- 全批次验收协议：独立编译 + grep sorry/native_decide + 公理审计（临时 #print axioms 文件用完删）+ 全量 build。43 条新定理全部标准三公理。

### 6.29 GitHub 公开发布（2026-12-17）

- 仓库：https://github.com/murongyunye/goldbach-atg（公开，master，commit `b2fbc28`，42 文件 8516 行）。
- 内容边界：只含哥德巴赫 ATG 形式化——`GoldbachATG/` 35 模块 + 根索引 + 精简 `lakefile.toml`（mathlib @ 0c200c9b，defaultTargets = GoldbachATG，globs 含子模块）+ `lean-toolchain` + `lake-manifest.json` + 哥德巴赫专用 `README.md`（新写，含核心思想/模块地图/独立文献对照/公理审计）+ `docs/GOLDBACH-ATG-RESEARCH.md`（研究日志快照）。出题器/域演算（Domain*/MathCore*/tests）与本地路径全部排除。
- 发布前验证：junction `.lake\packages` 与 `.toolchain` 到 lean-core 后 `lake build GoldbachATG.KernelBound` 成功（Build completed successfully）。
- 工程：无 gh CLI，用 Windows 凭证管理器 PAT（`git credential fill` 带 `username=murongyunye` 才命中，不带会走交互卡死）调 API `POST /user/repos` 建仓；remote 用带用户名 URL 避开 GCM 交互。
- 后续：lean-core 本仓库继续开发；发布仓库随里程碑手动同步（commit 对齐 `9fffb65` → `b2fbc28` 内容一致）。

### 6.30 多智能体并行批次 III：CauchyPrice / SharedLabel / SingularSeries（2026-12-17）

吸收 goldbach-proofs Discussion #11250 与 Ruqing1963 声明的三个可形式化核，三 agent 并行交付
（lean-core 38 模块，发布仓库同步；全部零 sorry、公理仅标准三）：

- **`CauchyPrice.lean`**（230 行，#11250 结果 A 的代数核）：素数 Cauchy 矩阵
  `(1/(p+q))_{p,q∈P}` 满秩——核空间多项式论证：`q_j := ∏_{k≠j}(X + y k)`（次数 ≤ n−1）、
  `g := ∑ v j • q j`、`(C*ᵥv) i = 0` 两边乘 `∏(x i + y k) ≠ 0` 得 `g(x i) = 0`，
  n 个互异根（`eq_zero_of_natDegree_lt_card_of_eval_eq_zero`）⇒ `g = 0` ⇒ 在 `−y j` 处
  孤立出 `v j · ∏_{k≠j}(y k − y j) = 0` ⇒ 核为零 ⇒ det ≠ 0（`exists_mulVec_eq_zero_iff` 逆否）。
  一般版 `x y : Fin n → ℚ` 互异 + 和非零；素数应用推论；**ab-cut 展平秩定理双向精确等式**
  `cutFlatten_rank_eq_card_image`（行 = `Pi.single (f r) 1`，`Pi.linearIndependent_single_one`
  经 `LinearIndependent.comp Subtype.val Subtype.val_injective` 拉回 image 指标）——未降级为单边。
  即「c-cut flattening rank = |P+P| 会高估 price」的注记的形式化。
- **`SharedLabel.lean`**（337 行，#11250 结果 D 的 Goldbach 支撑实例）：Finset 型支撑
  `X_P = (S ×ˢ S).image fun pq => (pq.1, pq.2, pq.1 + pq.2)`；投影基数谱系
  `|X| = n²`、`π_ab = π_ac = π_bc = n²`（三单射：对角/ac/bc 投影在 S×ˢS 上 InjOn）、
  `π_c = m = |P+P|`；核心障碍 `m < n²`（取 a<b∈S，(a,b)≠(b,a) 同和——删去 (b,a) 像不变）；
  `a_S = n²·1·(m/n)·(m/n)/(n·n·m) = m/n² < 1`；组装定理
  `goldbach_support_not_sharedLabel_prod`：三条投影基数恒等式 + `1 ≤ |X|QabQacQbc/(DaDbDc)`
  的必要条件组对 Goldbach 支撑不可满足（恒等式组强制 `Q_ab = 1`、`Q_ac = Q_bc = m/n`，
  代入整数性下界得 `a_S = m/n² < 1` 矛盾）。
- **`SingularSeries.lean`**（172 行，Ruqing1963/6N-goldbach-autocorrelation 声明的严格化）：
  有限奇异级数 `S_X(n) := 2·∏_{2<p≤X}(1−1/(p−1)²)·(if p∣n then (p−1)/(p−2) else 1)`；
  `S_X(n) ≥ c_X = 2∏(1−1/(p−1)²)`、`c_X > 0`、显式常数下界
  `c_X ≥ 2·(3/4)^{#{primes ≤ X, p>2}}`（每因子 ≥ 3/4）；
  **分离定理 `main_term_positivity_not_counting`**：`goldbachCount 2 = 0 ∧ 0 < c_X ∧ c_X ≤ S_X(2)`
  ——「主项正性 ≠ 计数正性」。坑：`MulLeftMono ℚ` 实例不存在 → 自写 `prod_le_prod_q`
  归纳（PosMulMono-scoped 引理）；`goldbachCount 2 = 0` 纯 `decide`。
  同批：发布仓库 `Convolution.lean` 四处小数值 `native_decide`（goldbachCount 4/6/8/10）改
  `decide` 消除 oracle 依赖；`BoundedCheck20000` 六条大数值声明保留 `native_decide` 并在
  AUDIT.md 单独归类（oracle 机器检验，非理论证明链）。
- 验证：发布仓库 `scripts/audit.ps1` **391/391 条声明 PASS**（覆盖全部模块逐条
  `#print axioms`，native_decide 声明单独归类，覆盖不足即 FAIL；部分模块为自含拷贝，
  合并 import 环境冲突故逐模块审计；`#print axioms` 公理列表跨行需折叠解析）。

### 6.31 `MirrorDecomp.lean`：对合矩阵的 ±1 谱投影分解与 Goldbach 镜像实例

- **动机**：镜像置换块 `permBlockR n ℚ`（`p ↦ n − p`）是对合 `P * P = 1`。把对合的
  `+1 / −1` 特征空间分解形式化，给出 `rank (1 + P) + rank (1 − P) = card m` 这一谱投影
  秩和恒等式，并实例化到 Goldbach 素行子块（`card (PIdx n) = goldbachCount n`）。
- **一般对合版（§1–§4，`section General`，任意有限 `m`）**：
  * `involution_mulVec`：`P * P = 1 → P *ᵥ (P *ᵥ v) = v`（`Matrix.mulVec_mulVec` + `one_mulVec`）。
  * `involutionEven P : Submodule ℚ (m → ℚ)`：`{v | P *ᵥ v = v}`；`involutionOdd P`：`{v | P *ᵥ v = -v}`
    （`carrier/zero_mem'/add_mem'/smul_mem'` 手写，`Matrix.mulVec_add/mulVec_smul/mulVec_zero`）。
  * `involution_isCompl`：`IsCompl even odd`——`disjoint_def` 用 `v = −v ⇒ 2 v = 0`（`linear_combination hx`
    得 `v x + v x = 0`，`two_mul` 转 `2 * v x = 0`，`(mul_eq_zero.mp hx3).resolve_left (by norm_num)`）；
    互补用 `rw [codisjoint_iff_le_sup]`（不是 `eq_top_iff`）+ `Submodule.mem_sup` 显式
    `v = (1/2)•(v + P v) + (1/2)•(v − P v)`（`refine ⟨…, ?_, …, ?_, ?_⟩` 顺序须 `y, hy, z, hz, hsum`）。
  * `finrank_involutionEven_add_finrank_involutionOdd`：`finrank even + finrank odd = card m`
    （`Submodule.finrank_add_eq_of_isCompl` + `Module.finrank_fintype_fun_eq_card`——**不是** `finrank_fin_fun`）。
  * `one_add_mulVec` / `one_sub_mulVec`：`(1 ± P) *ᵥ v = v ± P *ᵥ v`（`add_mulVec/sub_mulVec + one_mulVec`）。
  * `range_one_add` / `range_one_sub`：`(mulVecLin (1 + P)).range = involutionEven P`，
    `(mulVecLin (1 − P)).range = involutionOdd P`（`le_antisymm`；反向取 `(1/2)•e`）。
  * **主定理 `rank_one_add_add_rank_one_sub`**：`P * P = 1 → (1 + P).rank + (1 − P).rank = Fintype.card m`
    （`Matrix.finrank_range_mulVecLin` 两次桥接 + `range_one_add/sub` + 维数守恒）。
- **Goldbach 实例（§5）**：
  * `permBlockQ_mul_self n : permBlockR n ℚ * permBlockR n ℚ = 1`——`Matrix.mul_apply/one_apply` +
    `Finset.sum_eq_single_of_mem (mirrorP n i)`；主项 `permBlockR n ℚ i (mirrorP n i) = 1`；
    `i = j` 分支 `rw [mirrorP_val, Nat.sub_sub_self hle]; simp`，否则 `ite_eq_right` 两侧；
    旁项 `if_neg` + `Subtype.ext (Fin.ext hh)`。
  * `rank_one_add_permBlockQ_add_rank_one_sub_permBlockQ n`：
    `(1 + permBlockR n ℚ).rank + (1 − permBlockR n ℚ).rank = goldbachCount n`
    （一般版 + `Fintype.card_coe` + `goldbachRowSet_card_eq_goldbachCount`）。
- **验证**：`lake build GoldbachATG.MirrorDecomp` OK；`_audit_mirror.lean` 10 条定理公理审计全
  `[propext, Classical.choice, Quot.sound]`；发布仓库同步后 `scripts/audit.ps1` **435/435 PASS**
  （审计脚本本版起纳入根模块 `GoldbachATG.lean`，native_decide 数值声明 9 条单独归类，理论链 426 条仅标准三公理）。
- **教训**：①`ℚ` 上 `linarith` 对函数应用的等式（`v x + v x = 0`）会失败，用 `linear_combination`；
  ②`Codisjoint` 用 `codisjoint_iff_le_sup`；③`finrank` 用 `Module.finrank_fintype_fun_eq_card`；
  ④`mem_sup` 的 `refine` 分量顺序是 `⟨y, hy, z, hz, hsum⟩`；⑤`one_add_mulVec` 改写前不要重复 `rw`
  （`rw` 已把目标闭合时再加一条会 "No goals"）。

### 6.32 `ForwardReduction.lean`：前向归约骨架 + 候选桥闸门筛选（方向缺口的显式化）

- **背景**：外部审计（2026-12-17）指出库内全部结论是「计数 → 秩」上界或等价重编码，距
  `goldbachCount n > 0` 存在方向缺口；并给出硬约束：不做横向铺模块、不循环论证、三道闸门
  （非循环性 / 奇偶性诱饵 / 数值证伪）先行。
- **`GoldbachATG/ForwardReduction.lean`**（import `GoldbachATG.DivisibleRank`，7 条声明）：
  * `goldbachCount_pos_iff_rank_pos (n) : 0 < goldbachCount n ↔ 0 < rank (ℚ化 (flattenInt n))`（`rw [rank_flattenInt_eq n]` 一行闭合）；
  * `goldbachCount_pos_of_rank_pos`、`isGoldbachSum_of_rank_pos`（`goldbachCount_pos_iff.mp`）；
  * `goldbachCount_pos_of_imp_rank_pos (n) {H : Prop} (hH : H) (h : H → 0 < rank …) : 0 < goldbachCount n`；
  * `structure ForwardInput (n : ℕ) : Type`（字段 `input : Prop`、`hinput : input`、`bridge : input → 0 < rank …`）
    + `goldbachCount_pos_of_forwardInput` / `isGoldbachSum_of_forwardInput`——**唯一未证的是 `bridge`**，
    作为显式字段而非 `sorry`；`Prop`-值 structure 不能含 `Prop` 字段（投影生成报错），故用 `Type`；
  * `strongGoldbach_iff_rank_pos : StrongGoldbach ↔ ∀ n, 4 ≤ n → Even n → 0 < rank (ℚ化 (flattenInt n))`
    （`goldbachCount_pos_iff_rank_pos` 的 `.mp/.mpr` 与 `goldbachCount_pos_iff` 桥接；`.mpr` 方向是 rank→count）。
  * 循环性警告写入模块 docstring：因 `rank = goldbachCount` 精确，任何只涉及 `flattenInt` 自身的充分条件都与结论等价。
- **已排除的弱假设**（模块 docstring 与研究文档 `docs/FORWARD-REDUCTION.md` §2）：
  `OpenRegion`（三刚性前提全假的开放区非空、刚性下界失效）；`SharedLabel`（`a_S = m/n² < 1`，非 shared-label 对角积支撑）；
  `SingularSeries`（`main_term_positivity_not_counting`：主项正性与 `goldbachCount 2 = 0` 并存）。
- **候选桥闸门筛选**（`docs/FORWARD-REDUCTION.md` §3；脚本 `scripts/screen_candidates.py`）：
  * **C1 逐项 HL 主项/误差分离**（M1）：non_circular PASS；parity_decoy FAIL（只用筛法型大小信息，奇偶盲诱饵同样满足）；
    python_check **FAIL**：`max_{odd i≥3} S(n)/(ln i·ln(n−i))` 在偶数 `n ≤ 200000` 上最后超过 1/2 的是
    **n = 4620**（样本 n=1000→0.23207、10000→0.17399、100000→0.13918；渐近 `S(n)/(ln3·ln n) → 0`）。
    → **DROP**。失败项：逐项主项 `1/ln n` 衰减；圆法必须走全局弧积分/平均。
  * **C2 三元 3-site 张量**（M2）：non_circular PASS；parity_decoy PASS（无奇偶障碍）；python_check 仅一致性
    （`r_3(n)>0` 对 `[7,20001]` 全部 9998 个奇数成立，最小 3 在 n=7）——无 ATG 特有可证伪定量不等式 → 本轮 **DROP**。
  * **C3 Chen 1+2**（M3）：non_circular PASS；parity_decoy PASS；python_check 仅一致性（`c_12(n)>0` 对 `[4,20001]` 偶数成立，最小 1 在 n=4）→ 本轮 **DROP**。
  * 结论：无候选通过全部三闸门进入 Lean 形式化；**最高杠杆瓶颈**是「算术/解析输入 ⇒ 秩 ≥ 1」的桥不存在，
    下一步以 M2 为试验台写出显式定量副弧假设并证「定量假设 ⇒ 秩 ≥ 1 ⇒ IsTernaryGoldbachSum n」的条件归约。
- **验证**：lean-core `lake env lean` exit=0；发布仓库 `lake build GoldbachATG.ForwardReduction` OK；
  `scripts/audit.ps1` 覆盖根模块 + 40 子模块 = 41 个 `.lean`，**442/442 PASS**，native_decide 9 条单独归类，理论链 433 条仅标准三公理。
- **教训**：①`structure … : Prop` 的字段必须是证明（不能有 `Prop` 字段），接口用 `Type`；②`Iff.mpr` 是 `b → a`（rank→count），
  要 count→rank 用 `.mp`；③`rw [iff]` 在目标为右端形态时可能不匹配，用 `(iff n).mp/.mpr` 项级组合更稳。

### 6.33 `WeightedBridge.lean`：加权桥——把外部圆法结果接到 ATG 秩世界

- **动机**：§6.32 的 bridge 调研定位到唯一缺口是「外部解析输入 ⇒ 秩 ≥ 1」；goldbach.tech 研究台已核验
  `L-goldbach-effective-arc-endpoint-bridge`（主弧 `c·n` 下界 + 次弧 `−(c/2)n` 下界 ⇒ 加权对数卷积正性），
  而本仓库已有 `goldbachLogCorr_pos_iff_goldbachCount_pos`（`Weight.lean`）与 `goldbachCount_pos_iff_rank_pos`（`ForwardReduction.lean`）。
  本模块把这两环接起来，使缺口精确压缩到外部解析命题「次弧节省」。
- **6 条声明**（全部零 sorry，公理仅标准三）：
  * `isGoldbachSum_of_logCorr_pos (n) (h : 0 < goldbachLogCorr n) : IsGoldbachSum n`；
  * `rank_pos_of_logCorr_pos (n) (h) : 0 < rank(ℚ化 flattenInt n)`——**非循环桥**，组合
    `goldbachLogCorr_pos_iff_goldbachCount_pos` 与 `goldbachCount_pos_iff_rank_pos`；
  * `logCorrForwardInput (n) (h) : ForwardInput n`——以 `0 < goldbachLogCorr n` 为 `input` 的实例（不含 flattenInt/count）；
  * `logCorrForwardInput_rank_pos`：实例输出与直接桥一致；
  * `structure ArcDecomposition (n)`：`major : ℝ`、`minor : ℝ`、`decomp : goldbachLogCorr n = major + minor`（外部圆法提供）；
  * `rank_pos_eventually_of_arc_bounds (D) (hc) (hmajor) (hminor) : ∀ n≥4 偶, 0 < rank`——主弧 `c·n` 下界 + 次弧 `−(c/2)n` 下界 ⇒ 秩正（`nlinarith` 从 `decomp` 得卷积正）；
  * `arcForwardInput (n) (hn4) (hne) (d) (hc) (hmajor) (hminor) : ForwardInput n`。
- **诚实边界**：`ArcDecomposition` 由外部提供，本模块不构造它，也不证明主弧/次弧下界——因此**不**证明哥德巴赫；
  它把整条「圆法 ⇒ 秩正」链条形式化到只剩两个外部解析输入（主弧下界已由 goldbach.tech 核验，次弧节省仍开放）。
- **验证**：`lake build GoldbachATG.WeightedBridge` OK（6988 jobs）；6 条声明 `#print axioms` 全为
  `[propext, Classical.choice, Quot.sound]`；全量审计 448/448（理论链 439，native_decide 9）。
- **教训**：`goldbachLogCorr_pos_iff` 是带 `(n : ℕ)` 参数的定理，须写 `(goldbachLogCorr_pos_iff n).mp`，不能写 `goldbachLogCorr_pos_iff.mp`；
  `noncomputable def` 中未使用的证明参数改名前加 `_` 消除 linter warning；`nlinarith` 可直接从 `decomp` + 两个弧界 + `0 < (n:ℝ)` 推出卷积正。

### 6.34 `ExceptionalSet.lean`：GRH 例外集接口——修正「GRH ⇒ 全称密度」的过度声称

- **动机**：bridge 前置引理调研（§6.32）的一手来源确认：GRH 单独**不**蕴含二元 Goldbach 的全称密度下界
  `densityHyp δ := ∀ n≥4, δ·n/(log n)² ≤ goldbachCount n`；GRH 只给例外集上界 `E(X) ≪ X^{1/2+ε}`
  （Hardy–Littlewood；更强的 `E(X) ≪ X^{0.914}` 见 Li）。`Conditional.lean` 原注释「密度假设可由 GRH（外部已证）承担」
  与来源不符，已在两份副本更正。本模块把 GRH 真正能承担的输入——例外集上界——形式化进 ATG 秩世界。
- **7 条声明**（全部零 sorry，公理仅标准三）：
  * `noncomputable def goldbachExceptions (X) : Finset ℕ`——`4 ≤ n ≤ X`、`Even n`、`¬ IsGoldbachSum n` 的有限集；
  * `mem_goldbachExceptions`——成员刻画 `n ∈ E(X) ↔ 4≤n ∧ n≤X ∧ Even n ∧ ¬ IsGoldbachSum n`；
  * `isGoldbachSum_iff_rank_pos (n) : IsGoldbachSum n ↔ 0 < rank(ℚ化 flattenInt n)`——已有等价的重述；
  * `rank_pos_iff_not_mem_exceptions (h4)(hnX)(hne) : n ∉ E(X) ↔ 0 < rank(ℚ化 flattenInt n)`——**无条件**等价；
  * `rank_pos_of_not_mem_exceptions`——上式正向 convenience 形式；
  * `def exceptionHyp (θ : ℝ) : Prop := ∀ X, (E(X).card : ℝ) ≤ X^θ`——外部解析输入接口（GRH 给 θ=1/2+ε）；
  * `goldbachExceptions_empty_iff_strong : (∀ X, E(X).card = 0) ↔ StrongGoldbach`——例外集全空 ⇔ 强哥德巴赫。
- **诚实边界**：本模块不证明 GRH，也不证明例外集上界 `E(X) ≤ X^θ`——它只固定接口并把「例外集 → ATG 秩」推理闭合。
  `exceptionHyp θ` 只控制例外集大小，不声称它为空；要把 `θ < 1` 的例外集上界升级成逐点 `goldbachCount n > 0`
  仍需额外的例外集稀疏性论证（例如与 Li–Liu 的 GRH+S 谱投影链衔接）。整条主线仍条件于开放解析假设。
- **验证**：`lake env lean GoldbachATG/ExceptionalSet.lean` exit=0；正式版 `lake build GoldbachATG.ExceptionalSet`
  OK（6986 jobs）；7 条声明 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **教训**：`Finset.filter` 谓词含 `¬ IsGoldbachSum n`（∃ 两个 Nat 素数）时 `DecidablePred` 不可自动合成，
   定义体须 `by classical exact …` 并把 `def` 标为 `noncomputable`；证明 `¬b → a` 型分支时 `intro h; by_contra` 比
   `intro h h'` 更稳（后者在箭头目标是命题而非蕴含时会报 introN 失败）。

### 6.35 `GRHPlusSBridge.lean`：GRH + Hypothesis S 条件桥（Li–Liu 路线 × ATG 秩接口）

- **动机**：bridge 前置引理调研（§6.32）确认，唯一被 Lean 核对过、能真正承担全称密度下界的路线
  是 Jiamin Li + Jianya Liu《A conditional proof of the Goldbach conjecture》(Hexagon 2612.01076v1)
  的「GRH + Hypothesis S ⇒ 加权 HL 渐近 ⇒ 正密度」。本模块把这条路线写成**显式假设接口**，
  再与 ATG 秩语言拼接；不证明 GRH、S 或强哥德巴赫本身。
- **外部来源**：https://hexagonmath.org/2612.01076 ；Zhou 条件 Lean 库
  https://github.com/subfish-zhou/conditional-goldbach-lean (c55db645) ；Shoal 项目
  https://shoal.club/shoal/goldbach-spectral-bridge （GRH+S⇒Goldbach 已形式化并 Comparator 核对，S 开放、R 已反证）。
- **7 条声明**（全部零 sorry，公理仅标准三）：
  * `structure AnalyticDensityInput : Type`——外部解析输入包：`GRH : Prop`、`spectral : Prop`（S 或 PC）、
    `bridge : GRH → spectral → {δ : ℝ // 0 < δ ∧ densityHyp δ}`（**subtype 见证**，非 `∃`，见教训）；
  * `abbrev LiLiuInput` / `abbrev PairCorrelationInput`——谱假设 S / 零对关联 PC 两路接口别名；
  * `densityHyp_of_analytic`——取出密度假设 witness；
  * `strongGoldbach_of_analytic`——外部 GRH+S ⇒ `StrongGoldbach`（接 `strongGoldbach_of_density`）；
  * `isGoldbachSum_of_analytic` / `goldbachCount_pos_of_analytic`——逐点条件形式（`4 ≤ n`）；
  * `noncomputable def forwardInput_of_analytic`——**核心接口定理**：把外部解析输入装进 `ForwardInput n` 桥结构；
  * `gridRank_ge_of_analytic_close` / `gridRank_ge_of_analytic_modCongr`——与 ATG 刚性拼接：
    外部 GRH+S + 贴近/同余刚性 ⇒ 格点部分秩下界 `δ·n/(log n)² ≤ R`。
- **本地贡献（ATG 侧）**：外部解析假设只负责给出 `densityHyp δ`；本仓库完成
  `densityHyp ⇒ 0 < rank(ℚ化 flattenInt n) ⇒ IsGoldbachSum`（`ForwardReduction` 的
  `goldbachCount_pos_iff_rank_pos` + `rank_flattenInt_eq`），并把它与两条刚性拼接成格点秩下界。
- **诚实边界**：`bridge` 字段类型要求外部输入推出**全称** `densityHyp δ`，无法用单点计数或结论退化实例化；
  GRH 单独只给例外集上界 `E(X) ≪ X^{1/2+ε}`（§6.34），不足以实例化本接口。全部声明条件于开放解析假设。
- **验证**：`lake env lean GoldbachATG/GRHPlusSBridge.lean` exit=0；`lake build GoldbachATG.GRHPlusSBridge`
  OK（6996 jobs）；7 条声明 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
- **教训**：①`structure` 的 `bridge` 字段若返回 `∃ δ, …`（Prop），在构造 `ForwardInput n`（Type）时
  `cases` 报 `Exists.casesOn can only eliminate into Prop`——改用 subtype `{δ // …}`（Type）即可消除到 Type；
  ②据此 `forwardInput_of_analytic` 返回值是 `ForwardInput n`（Type 值），必须声明为 `noncomputable def` 而非
  `theorem`（Lean 不允许 theorem 类型是 Prop 之外的 Sort）；③ `densityHyp_of_analytic` 用 `let hd := …; exact ⟨hd.1, hd.2.1, hd.2.2⟩`
  从 subtype 投影，比 `rcases` 更稳。

### 6.36 `OpenRegionUnbounded.lean`：开放区反例的一般化 + 前向归约链接（2026-12-17，任务3A）

- **动机**：§6.23 开放前沿①（真正的开放区 `b≥1` 且非贴近且不同余无下界）此前只有 `n=5` 单例
  （§6.25 `OpenRegion.lean`）。本模块把反例一般化到**任意有 Goldbach 表示的 `n`**，并把结论接进
  `ForwardReduction` 主链（"强化链接"）。
- **4 条声明**（零 sorry，公理仅标准三）：
  * `openRegion_unbounded (n) (hg : 0 < goldbachCount n)`：∃ `b q L Zi Ki`，`1≤b ∧ 1≤q ∧ Ki≠0 ∧`
    格点分解 ∧ 平方距离和 ≥ 1 ∧ `rank(Zi.map cast) ≤ 0 ∧ 0 < goldbachCount n`；构造 `b=q=1, Zi=0, Ki=全1, L=常数2`，
    非贴近取 `(0,0)` 处 `goldbachFlatten n 0 0=0`（`Nat.not_prime_zero`）得 `(2−0)²=4≥1`，两级 `Finset.single_le_sum`。
  * `openRegion_not_modCongr (n) (hg)`：同构造下某素行 `(p, n−p)` 处 ZMod 2 不同余——`2 ≡ 0` 而 `flattenInt n p (n−p)=1`，
    由 `hg → goldbachConv_pos_iff_exists` 取素对。
  * `noncomputable def forwardInput_of_openRegion (n) (hg)`：把具体算术输入 `0 < goldbachCount n` 装进
    `ForwardInput n`，`bridge := (goldbachCount_pos_iff_rank_pos n).mp`（来自 ATG 自身 `rank_flattenInt_eq`，非循环）；
  * `isGoldbachSum_of_openRegion` 链：经 `isGoldbachSum_of_forwardInput` 复原 `IsGoldbachSum n`。
- **意义**：开放区三刚性前提（纯格/同余/贴近）全失效，故 `ForwardInput.bridge` 必须由外部算术/解析输入承担——
  这正是"开放区无下界"的精确含义，也是 §6.32 候选桥闸门的反例依据。
- **验证**：`lake env lean`/`lake build GoldbachATG.OpenRegionUnbounded` exit=0（7006 jobs）；4 条声明公理审计全标准三。
- **教训**：①`theorem` 不能返回 `Type`（`ForwardInput n` 是 Type）→ 用 `noncomputable def`；②`norm_num` 不化简 ZMod 等式，
  改用 `(1 : ZMod 2)` 字面量 + `ZMod.natCast_self 2`；`Int.cast 1` 与 numeral `1` 在 `rw` 中不统一。

### 6.37 `TightBudgetLink.lean`：误差预算取等的一般化 + 前向归约链接（2026-12-17，任务3B）

- **动机**：§6.23 开放前沿②（`Ki≠0` 且 `R<r` 的 `R+K=r` 紧性）此前只有 `n=5`、`q=0` 单例（§6.26 `BudgetTight.lean`）。
  本模块对任意 `n` 给出**真实秩取等**并接进前向归约。
- **15 条声明**（零 sorry，公理仅标准三），分四组：
  * 秩线性代数：`tight_rank_smul_eq_of_ne_zero`（域上非零标量倍不改秩）、`tight_matrix_rank_pos_of_ne_zero`、
    `tight_rank_pos_of_int_matrix_ne_zero`（整数矩阵非零 ⇒ 实化秩正）；
  * 误差可分性：`tight_one_le_budgetK_of_nonzero_error`——`q≥1` 分解下 `Ki≠0 ∧ rank(Kiℝ)≤K ⇒ 1≤K`
    （一般切分 `R+K≥r+1` 会被 Z 侧预算下降抵消，故采用此稳定版本）；
  * 真实秩取等：`tight_rank_flattenInt_real_eq`（`rank(flattenInt n ℝ)=goldbachCount n`）、
    `tight_pure_grid_decomp/close/z_rank/k_rank`（`T=∅` 的纯格端点：`genZi n ∅` 实化秩 = `goldbachCount n`，`genKi n ∅=0`）、
    **`tight_budget_rank_equality`**（任意 `n` 存在 `Zi Ki A` 满足分解+贴近且 `goldbachCount n = rank(Ziℝ)+rank(Kiℝ)`）；
  * 前向归约：`structure TightBudgetInput`、`goldbachCount_pos_of_tightBudgetInput`、
    `isGoldbachSum_of_tightBudgetInput`、`budget_tight_forwardInput`、`isGoldbachSum_of_budget_tight_forwardInput`。
- **与 §6.27 BudgetTightGeneral 的差异**：后者给出任意 `T⊆goldbachRowSet n` 的预算 Split（上界语义）；
  本模块取纯格端点 `T=∅` 证明**真实秩取等**（非仅预算上界），并把紧预算结构封装成 `TightBudgetInput` 接通 `ForwardInput n`。
- **验证**：`lake env lean`/`lake build GoldbachATG.TightBudgetLink` exit=0（6992 jobs）；15 条声明公理审计全标准三。
- **教训**：①标量秩等式避免 `rw [hM]`（会改掉目标里全部 `M`）→ 用 `congrArg Matrix.rank hM`；
  ②Finset → Set membership 需显式过 `Finset.mem_coe`；③贴近平方和证明中 `hzero` 左端须与 `simp` 展开形态完全一致，否则成闲置假设。

### 6.38 `LiuNormCondition.lean`：Hypothesis S 算子范数条件的具体化（2026-12-17，任务1，强化链接）

- **动机**：§6.35 `GRHPlusSBridge.lean` 的 `AnalyticDensityInput.spectral` 目前是空 `Prop`，无法核对。
  本模块按调研 §3 的 Li–Liu 论文（Hexagon 2612.01076v1）把它具体化为**解析算子范数条件**，并本地证明其内部算术一致性，
  完成"外部解析假设 ↔ ATG 秩接口"的形态桥接。
- **结构 `LiuSpectralData`**（字段全为解析量及正性，**不含** `goldbachCount`/`densityHyp`/`flattenInt`/ATG 秩，保证非循环）：
  `S h TNorm : ℕ → ℝ`，`hSpos : ∀ N≥4, 0<S N`，`hhpos : ∀ N≥4, 0<h N`，`hTnonneg : ∀ N≥4, 0≤TNorm N`。
  * `liuEta d N = h(N)²·(log N)³/((N:ℝ)·S N)`，`liuDelta d N = S N/(N:ℝ)·√((log N)³)`（用 `sqrt` 避开 rpow 分数幂）；
  * `liuHypothesisS d := ∀ᶠ N in atTop, Even N → η_N ≤ 1/4 ∧ ‖T_N‖ ≤ δ_N/(2η_N(1−η_N))`（论文 Theorem 6.1 的算子范数形式）。
- **本地算术一致性引理（核心本地贡献，全部真证）**：`liuEta_pos`（`Real.log_pos`+`pow_pos`+`div_pos`）、
  `liu_one_sub_eta_pos`、`liu_denom_pos`、`liu_eta_le_quarter_iff`（`div_le_iff₀` 消去除法后 `nlinarith` 得交叉乘）、
  **`liu_norm_bound_simplify`**（`Real.sq_sqrt` 改写 `log³N=(√(log³N))²` + `field_simp` 得范数界的闭式化简）。
- **接回主链**：`liuInput GRHcond d bridge : AnalyticDensityInput`（`spectral` 取 `liuHypothesisS d`）与
  `strongGoldbach_of_liu`（调 `strongGoldbach_of_analytic`）。
- **诚实边界**：`hypothesisS ⇒ densityHyp` 的数论重量仍由显式 `bridge` 参数（外部 Li–Liu 定理）承担，本模块只形式化解析条件形态与算术一致性。
- **验证**：`lake env lean`/`lake build GoldbachATG.LiuNormCondition` exit=0（6998 jobs）；7 条声明公理审计全标准三。
- **教训**：①`ring` 不闭合 `√(r²)²=r²` → `field_simp` 后 `simp`；②`rw [← hsq]` 会同时改写外层 `sqrt` 内的 `log³N`，域化简后须靠 `simp` 归一 `sqrt(r²)`；③`simp [abs_of_pos hrpos]` 触发未用参数警告 → 改 `simp`。

### 6.39 `ExceptionalRank.lean`：Montgomery–Vaughan 例外集密度零 → 密度版秩 ≥ 1（2026-12-17）

- **动机**：用户指令「上目前最强的已证结果：Montgomery–Vaughan 的『Goldbach 例外集密度为 0』——比 Chen 1+2 更贴近目标，把它接进 ATG，形式化出密度版 rank≥1」。这是继 §6.34 `ExceptionalSet`（GRH 单独只给幂 saving `E(X) ≤ X^{1/2+ε}`）之后的**更强已证输入**：偶数 Goldbach 例外的自然密度为零（MV 定理，1975，无条件已证）。
- **外部输入作显式 `Prop` 假设（不用 `axiom`）**：`densityZeroHyp : Prop := ∀ ε > 0, ∃ X₀, ∀ X ≥ X₀, ((goldbachExceptions X).card : ℝ) / X ≤ ε`——重述例外集密度零，公理审计零污染。
- **定理**：
  * `exists_large_goldbach_even (h) (X₀) : ∃ n ≥ X₀, Even n ∧ IsGoldbachSum n`（取 ε=1/2，例外数 < X 的一半 ⇒ 必有非例外偶数）；
  * `exists_large_rank_pos (h) (X₀) : ∃ n ≥ X₀, Even n ∧ 0 < rank(ℚ化 flattenInt n)`（经 `rank_pos_iff_not_mem_exceptions` 与 `goldbachCount_pos_iff_rank_pos` 接到 ATG 秩）；
  * `infinitely_many_goldbach_evens (h) : {n | Even n ∧ IsGoldbachSum n}.Infinite`；
  * `densityZeroHyp_iff_exceptions_ratio : densityZeroHyp ↔ (∀ ε>0, ∃X₀, ∀X≥X₀, (E X).card ≤ ε·X)`（比值/绝对两形态等价）；
  * `densityZeroHyp_of_strong : StrongGoldbach → densityZeroHyp`（强猜想 ⇒ 异常集空 ⇒ 密度零，方向记录）。
- **诚实边界**：密度一 ≠ 全部偶数——本模块停在「无界多个 / 密度一多个」秩正的偶数，**未**给全称 `∀ n`。这是与 `StrongGoldbach` 的真实差距，不掩盖。
- **验证**：`lake env lean` exit=0 零警告；`lake build GoldbachATG.ExceptionalRank` OK；6 条声明公理审计全 `[propext, Classical.choice, Quot.sound]`。

### 6.40 `ChenP2Rank.lean`：陈氏 1+2 的 P₂ 展平秩 + 缺口精确定位（2026-12-17）

- **动机**：用户指令「并行把 Chen 的 P₂ 展平秩做出来，最后精确定位到全称还差哪一步」。一手调研确认外部库（subfish-zhou/goldbach-lean）的 `ChenTheorem` **只是字面 Prop 陈述、无证明**，故陈氏定理只能作显式假设进入；Chen 只给 `p + P₂`（P₂ = 素数或两素数之积），不是 `p + q`，故不能直接喂给 `flattenInt`。
- **结构**：
  * `isP2 m := Prime m ∨ ∃ a b < m+1, Prime a ∧ Prime b ∧ m = a·b`（有界保证 `Decidable`），`isP2_iff_chenSecond` 桥回无界陈述，`isChenSum_iff_isP2`，`semiprime_not_prime`；
  * `chenFlatten n`（0/1 矩阵，**素数行 + P₂ 列**，对照 `flattenInt` 的素数行 + 素数列）；
  * `rank_chenFlatten_pos_of_isChenSum` / `rank_chenFlatten_pos_of_chen`（陈氏定理作显式 `ChenTheorem` 假设）：Chen 表示 ⇒ Chen 展平 ℚ 化秩 > 0（用 1×1 子块 `det=1` + `rank_of_det_ne_zero` + `rank_submatrix_le`）；
  * `chenFlatten_eq_flattenInt_at_prime_column`、`semiprime_column_zero_in_flatten`：两矩阵**仅在素数列一致**，半素数列在 `flattenInt` 恒为 0。
- **缺口精确定位 `chen_rank_gap_exact`**：若偶数 n 是 Chen 但非 Goldbach，则 `0 < rank(chenFlatten) ∧ rank(flattenInt) = 0`——精确隔离剩余步骤：Chen 分解的第二项须被**强制为素数**（而非两素数之积）。这是「Chen 1+2 ⇒ 1+1」缺口在展平秩语言中的精确表述。
- **验证**：`lake env lean` exit=0 零输出；`lake build GoldbachATG.ChenP2Rank` OK（6990 jobs）；10 条声明公理审计全标准三（`semiprime_not_prime` 仅 `propext`）。
- **教训**：①`by classical` 必须包住含 `isP2` 的 `def` 与每个 `unfold` 它的证明，否则 Decidable 合成失败；②`dsimp [A,i,j]` 后 `Matrix.map_apply` 已自动展开，勿重复 `rw`；③`omega` 在 `1 ≤ rank A` -with-`simpa[hrank]` 处失败，改 `lt_of_lt_of_le (by norm_num) hsub`；④弃用的 `if_neg` 用 `ite_eq_right` 替换。

### 6.41 多智能体合作攻哥德巴赫生态复核：结论与对本路线的约束（2026-12-18）

- **来源**：三份子智能体专题报告 `docs/COLLAB-SITES-{PROOFMESH,FUNCTIONFIELD,SWARM}.md`（ProofMesh/goldbach-proofs 主仓、函数域 char 2、各众包平台），合并后交资深数论 + Lean 形式化专家（Gemini）复核；整合结论落档 `docs/COLLAB-SITES-SYNTHESIS.md`。
- **一句话**：生态工程基础设施（多 agent 编排、防幻觉校验、双核 Comparator、DAG 子引理拆解）已成熟，但**二元强哥德巴赫实质壁垒寸步未动**；无任何平台证出无条件逐点 binary bridge，无任何路线为本仓库核心缺口「算术输入 ⇒ `rank(ℚ化 flattenInt n) > 0`」提供现成可形式化引理。
- **五类 bridge 的真相**：①形式化重言式/反向端点（`effective-arc-endpoint-bridge`、`prime-weight-extraction`、`log-correlation-iff`——无条件但只是等价改写，次弧 `arc-minor-saving` 开放且依赖被反证的 `major-arc-asymptotic`）；②脏依赖（`exception-four-sevenths-*` 标 `proved=true` 但 `readiness=blocked_refuted`，不可引用）；③条件/平均/例外集（`E(X)≪X^0.345`、`X^{17/131}`、sthubbar、chowla——均未碰逐点）；④弱化点态（`gersh/ternary-goldbach-lean` 全场唯一无条件 ∀n 完整形式化，但对象是三素数）；⑤函数域平行世界（char 2 固定域，无整数侧转移桥）。
- **三重硬隔离解释「为何没有现成引理」**：数学对象错位（权函数/Finset 卷积/Dirichlet L/F_q[T] vs `flattenInt`/张量展平/ℚ 上矩阵秩）；蕴含方向错位（「正卷积⇒素数对」而非「算术输入⇒秩正」）；已知障碍未破（Discussion #11250 明言 `T_P` 非 `Y^{⊗n}` 幂型、`D_S(q)` 对角子秩未知）。
- **例外集密度界不能推逐点（对 §6.39 的边界佐证）**：任意正幂量级例外集可含无穷多偶数（sparse-infinite-obstruction）；L² 均值界到 L∞ 逐点界有壁垒；与有限验算拼接需 `E(X)=o(1)` 显式有限上界。⇒ `densityZeroHyp` 只给「几乎所有/无界多」秩正，到全称是原则性数学断层，非工程胶水。
- **三处过度声称警戒**：grh-lean discharge 后称「unconditional」是陈述保真度误导（`#print axioms` 防不了未经人类消化的巨型形式化风险）；跨报告对 Our Proof 评级 B/C 不一致不可混用；「例外集界→逐 n 只差胶水」是逻辑滑坡。
- **吸收决策（仅工程规范，不引理论前提）**：①`gersh` 的信任边界三工序（source rebuild + satisfiability + fresh `#print axioms` + receipts 隔离）作 ATG 工程规范；②`prime-weight-extraction`/`log-correlation-iff` 作未来「秩正⇒加权自卷积正」出口契约模板；③Comparator 双核协议/proof-sketches 作多 agent 编排。引入外部定理前逐一查 `readiness`：`blocked_refuted` 一律拒收，`proved+ready` 只作模板不作无假设基石。

### 6.42 Discussion #11360 三引理的独立重证：外积行列归属 / 支撑权平移 / 符号矩阵障碍（2026-12-18）

来源：[goldbach-proofs Discussion #11360](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11360) 附 gist 含
`AtgSlice.lean` / `AtgShift.lean` / `AtgBarrier.lean` 三个研究台已验收模块（纯 Mathlib、标准三公理）。
本仓库按自身命名与文档规范**独立重写**为 `OuterTensorSlice` / `SupportWeightShift` / `SignMatrixBarrier`，
数学内容一致，不移植、不改名、不引入任何外部依赖（全部自足 Mathlib）。

#### 6.42.1 `OuterTensorSlice.lean`：外积张成空间的行列归属

- `outerTensorSpan_rows_mem_cols (m n) (U : Submodule ℝ (Fin m → ℝ)) (V : Submodule ℝ (Fin n → ℝ))`：
  设 `W = span ℝ {w : Fin m × Fin n → ℝ | ∃ u∈U, ∃ v∈V, w p = u p.1 * v p.2}`，
  则 `∀ w∈W, (∀ i, (fun j => w (i,j)) ∈ V) ∧ (∀ j, (fun i => w (i,j)) ∈ U)`。
- 证明用 `Submodule.span_induction` 四支：`mem` 支行归属 `V.smul_mem (u i) hv`、列归属需先
  `rw [show (fun i => u i * v j) = v j • u from funext …; exact mul_comm _ _]` 再 `U.smul_mem (v j) hu`；
  `zero`/`add`/`smul` 三支逐点闭。
- **单向**：只证「`w ∈ W` ⇒ 每行 ∈ V、每列 ∈ U」，不声称反向（反向一般假）。
- ATG 意义：把全局秩一张量扩张的成员条件降解为逐行/逐列支撑，无需任何算术假设的基础引理。

#### 6.42.2 `SupportWeightShift.lean`：支撑权扰动的秩阈值 Lipschitz 控制

- 记号 `h q v = ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j`（只在支撑非零点累计权），
  `R q t = finrank ℝ (span ℝ {v : V | h q v ≤ t})`。
- `supportWeight_rank_threshold_shift (n) (V) (B) (p q) (hp : ∀j, 0≤p j) (hq : ∀j, 0≤q j) (t)`：
  `R p t ≤ R q (t + ∑ j∈B, |p j − q j|)`。
- 证明链：`Submodule.finrank_mono ∘ Submodule.span_mono`；逐点
  `h q v ≤ ∑_{j∈S}(p j + |p j−q j|) = h p v + ∑_{j∈S}|p j−q j| ≤ t + ∑_{j∈B}|p j−q j|`
  （`neg_le_abs` + `Finset.sum_le_sum_of_subset_of_nonneg`）。
- ATG 意义：支撑权由 `p` 换 `q` 时可达秩阈值按权的 ℓ¹ 偏差平移；`RobustCutRank`/`KernelBound`
  一类误差预算引理的抽象骨架，只依赖有限维线性代数。

#### 6.42.3 `SignMatrixBarrier.lean`：符号矩阵限制的单调性障碍

- 自足定义 `IsPure c`（只依赖第一坐标）、`BoardRes a b := ∃ c, IsPure c ∧ ∀ p, b p = a p * c p`
  （`b` 由 `a` 逐点乘纯因子得到）。原 gist 依赖外部 `TensorLayout`（arcadiastra 移植 OpenAI/math），
  此处用自足定义抓住同一数学本质。
- `whiteBoard ≡ 1`；`stripeBoard p = if p.1 = 0 then 1 else -1`（纯因子，`stripeBoard² = 1`）。
- `board_mutual_res`：`BoardRes white stripe ∧ BoardRes stripe white`（互相处于限制关系）。
- `board_no_separation (H) (mono : ∀a b, BoardRes a b → H b ≤ H a)`：
  `H white = H stripe`，但逐点和 `∑ white = 4 ≠ 0 = ∑ stripe`（`board_totals`）。
- ATG 意义：精确形式化 **price / 奇偶障碍**——只看「沿纯因子缩放」单调的量（秩、谱范数这类）
  无法区分总和不同的符号结构，解释了纯秩下界为何不能直接恢复带符号相关和与计数正性。

工程记录：三模块均为纯 Mathlib 自足证明，已纳入全量 `lake build` 与 `scripts/audit.ps1` 公理审计
（结论见 `AUDIT.md`）；README 模块地图已加三条。与 §6.41 的生态复核一致：这里吸收的是工程规范与
已被研究台验收的基础线性代数引理，不涉及任何算术前提。

### 6.43 `SignDetection.lean`：从单调障碍到可判定的符号检测准则（2026-12-18）

承接 §6.42.3 的 `SignMatrixBarrier` 负面障碍（任何 `BoardRes`-单调量 H 满足
`H white = H stripe`，故秩/谱范数类单调量无法区分逐点和不同的符号结构），
`SignDetection` 把该「解释」推进为**可判定条件**：给出「什么量能检测符号结构」的
显式判据与可计算区分器。纯 Mathlib，仅依赖 `SignMatrixBarrier`，8 条定理全标准三公理。

#### 6.43.1 沿纯因子轨道的逐点和公式（判定条件的核心）

- `boardRes_sum_formula (a c) (hc : IsPure c)`：
  `∑ p, a p * c p = (a₀₀+a₀₁)·c₀₀ + (a₁₀+a₁₁)·c₁₀`——同一行两格共享 `c` 取值，
  由 `hc (0,1) (0,0) rfl` / `hc (1,1) (1,0) rfl` 加 `simp [Fintype.sum_prod_type, Fin.sum_univ_two]` + `ring`。
- `whiteBoardRes_sum (c) (hc)`：`∑ p, white p * c p = 2·(c₀₀ + c₁₀)`（white 每行和为 2）。
- `signSum_detect_row_cancel (c) (hc)`：white 轨道上逐点和为 0 ⟺ `c₀₀ + c₁₀ = 0`，
  即**可判定条件**：纯因子两行取值相消恰对应符号检测信号归零。

#### 6.43.2 能区分 ⟺ 非单调（可判定的违反见证）

- `mono_implies_no_separation (H) (mono)`：`H white = H stripe`（障碍的逆向叙述）。
- `separates_iff_nonmono_witness (H) (hsep : H white ≠ H stripe)`：
  `∃ a b, BoardRes a b ∧ H b > H a`——用 `lt_or_gt_of_ne` 分两支，
  显式见证对就是 `(white, stripe)` 或 `(stripe, white)`（由 `board_mutual_res`）。
  这把「H 能否区分符号」与「H 是否违反 `BoardRes`-单调性」精确等价，并给出可构造见证。

#### 6.43.3 显式可计算区分器 `signSum`

- `signSum a := ∑ p, a p`；`signSum_white = 4`、`signSum_stripe = 0`、`signSum_separates`。
- `signSum_nonmono`：见证 `(stripe, white)` 满足 `BoardRes stripe white ∧ signSum white > signSum stripe`。
- `signSum_reachable_all (y : ℝ)`：`∃ c, IsPure c ∧ ∑ p, white p * c p = y`（取常值 `c ≡ y/4`），
  即 `signSum` 沿 white 的纯因子轨道**取遍所有实数**，而秩等单调量在该轨道恒定；
  这就把「检测符号必须用非单调量」从定性解释判定化为可达值全空间的事实。

ATG 意义：从纯秩下界走向 `goldbachCount > 0`，必须引入非单调量（带符号相关和 / Dirichlet 特征
投影，见 `WeightedBridge` / `LiuNormCondition`）。本模块给出「必须使用什么」的可判定版本：
凡能检测符号结构者必违反 `BoardRes`-单调性，`signSum` 是可构造的最小见证；与 §6.40
`chen_rank_gap_exact`（Chen 展平秩正但 Goldbach 展平秩零）一致——秩正与计数正分离。

工程记录：单模块纯 Mathlib 自足证明，`lake build` 零错误，`#print axioms` 8 条全
`[propext, Classical.choice, Quot.sound]`；README 模块地图已加条目，全量审计覆盖数随之更新。

### 6.44 `RowScaleCriterion.lean`：秩盲性的维度推广——纯行缩放保持秩（2026-12-18）

承接 §6.43 的 2×2 判据，`RowScaleCriterion` 把「秩盲于符号相消」从 toy 推广到**任意维度**，
补上可判定条件的理论根基：给出秩为何在整条 `BoardRes`/符号缩放轨道上恒定的一般定理。
纯 Mathlib，6 条定理全标准三公理。

#### 6.44.1 秩在纯行缩放下不变（BoardRes 的矩阵化）

- `BoardRes a b`（b(i,j) = a(i,j)·c(i)，c 只依赖行）在矩阵世界恰是**左乘对角矩阵**
  `B = diag(c)·A`（`(diag c·A) i j = c i·A i j`）。
- `rank_row_scale_eq (A) (c) (hc : ∀i, c i ≠ 0)`：`(diag c · A).rank = A.rank`。
  证明：一侧用 `Matrix.rank_mul_le_right (diag c) A`；反向构造
  `diag(c⁻¹)·(diag c·A) = A`（逐项 `inv_mul_cancel₀`），再用 `rank_mul_le_right`。
- `rank_row_scale_le`（无零点假设）：`(diag c·A).rank ≤ A.rank`。
- 意义：任意有限矩阵的非零纯行缩放都不改变秩——这直接适用于真实展平 `flattenInt n`
  （映射至 ℚ 后为有限矩阵）。它是 SignMatrixBarrier/SignDetection 中「秩无法检测符号相消」
  的一般根源：秩在整条 `BoardRes` 轨道恒定，故任何仅靠秩的量都看不到逐点和的改变。

#### 6.44.2 white/stripe 同秩推论

- `whiteMatrixQ m n`（全 1）、`stripeMatrixQ m n`（按行 ±1）、
  `stripe_eq_row_scale`（stripe = 非零对角缩放·white）、
  `rank_white_eq_stripe`：`(whiteMatrixQ m n).rank = (stripeMatrixQ m n).rank`。
- 把 2×2 的「秩相同、逐点和 4 vs 0」提升到任意 m×n，证明秩盲性不是 toy 巧合。

#### 6.44.3 一般棋盘相消判据

- `board_sum_formula {ι κ}`：`∑_{ι×κ} a·c = ∑_i c(i)·(∑_κ a(i,·))`（`Fintype.sum_prod_type` + `Finset.mul_sum`）。
- `white_sum_row_cancel {ι κ} [Nonempty κ] (c)`：`∑_{ι×κ} c(p.1) = 0 ↔ ∑_i c(i) = 0`
  （列数为正可约去），把 §6.43 的 2×2 `signSum_detect_row_cancel` 推广到任意有限棋盘。

ATG 意义：从 toy 到真实展平的桥梁完成——秩对纯行符号缩放一律不变，因此 `goldbachCount`
依赖的带符号结构不可能由秩单独恢复；判定符号必须走出 `BoardRes`-单调类，与 §6.43 非单调见证、
§6.40 `chen_rank_gap_exact`（Chen 展平秩正而 Goldbach 展平秩零）三方一致。

工程记录：单模块纯 Mathlib，`lake build` 零错误，6 条 `#print axioms` 全标准三公理；
两仓 README/AUDIT 计数与文档同步。编译坑：对角因子需显式标注 `(1 : ℚ)` 避免 `if` 分支被推成 ℤ；
`rw [← hleft]` 会改写等式两侧，改用 `calc` 链只重写一侧。

### 6.45 `FlattenRowSign.lean`：秩盲性特化到真实展平——素数行符号翻转不改秩（2026-12-18）

把 §6.44 的一般定理 `rank_row_scale_eq` **显式特化到真实展平** `flattenInt n`，
得到 ATG 可直接使用的具体推论。纯 Mathlib，3 条定理（另有 1 个 noncomputable abbrev）全标准三公理。

- `flattenQ n := (flattenInt n).map (fun z : ℤ => (z : ℚ))`：`flattenInt n` 是 `Fin (n+1) × Fin (n+1)`
  上的有限 ℤ 矩阵，ℚ 化后正是 `RowScaleCriterion` 适用的有限矩阵（标 `noncomputable` 因 `flattenInt` 非计算）。
- `rank_flatten_row_scale_eq (n) (s) (hs : ∀i, s i ≠ 0)`：
  `rank (diag(s) · flattenQ n) = goldbachCount n`——任意非零行因子（含 ±1 符号翻转）作用于
  真实展平后秩不变，收尾用 `rank_flattenInt_eq n`。
- `primeSignFlip n i := if i ∈ goldbachRowSet n then -1 else 1`（素数行 = p 与 n−p 均素，
  即所有 Goldbach 表示所在行，取 −1；其余取 +1）；`primeSignFlip_ne_zero`。
- `rank_prime_sign_flip_eq (n)`：`rank (diag(primeSignFlip n) · flattenQ n) = goldbachCount n`。
  把全部 Goldbach 表示行的符号取反（逐点和改变），秩与计数仍不变。

ATG 意义：`goldbachCount n` 由非零行数精确编码（`rank_flattenInt_eq`），而行符号是纯行缩放
（`BoardRes`），秩对其盲——这是「秩看不到带符号结构」在真实展平上的具体实例，
与 §6.43 `SignDetection` 非单调见证、§6.44 同秩推论、§6.40 `chen_rank_gap_exact`
（Chen 展平秩正而 Goldbach 展平秩零）一致。

工程记录：单模块纯 Mathlib，`lake build` 零错误，3 条 `#print axioms` 全标准三公理；
两仓 README/AUDIT 计数与文档同步。编译坑：`flattenQ` 依赖 noncomputable `flattenInt`，
缩写须标 `noncomputable`；符号因子作用在 ℚ 层，避开 `map`/`diagonal` 交换。

### 6.46 `GlobalChenRank.lean`：全局 1+2 拼接与 1+a 谱系——缺口不随 a 收窄（2026-12-18）

承接 §6.40 `ChenP2Rank`（Chen 1+2 展平秩与缺口精确定位），把两点外部进展以**显式 Prop 假设**
接进 ATG 展平秩世界（不新增公理、不移植外部代码）：

**（一）全局 1+2（涵盖所有偶数，无「充分大」阈值）**。外部一手来源：
Our Proof 仓库 `The-global-1-plus-2-Goldbach-conjecture`（Li–Shen 主导，Dirichlet–GRH +
4·10¹⁸ 机器验证，`log N ≤ 4600` 解析阈值衔接，Zenodo 43≤log N≤4600 复算表）、
Alpöge–Claude 的 RH/GRH Lean 证明（标准三公理，Lean FRO + mathlib 2026-11-21 认证）、
yy5652-hash/chen-1plus2-grh（GRH ⇒ log N ≥ 42.83 的 1+2 + 4·10¹⁸ 验证，
doi 10.5281/zenodo.24649898）、arXiv:2611.38910v1（引 Li–Shen，形式 `∀ N≥4 even,
N=p+m, m∈P₂sf`）。B 站科普视频 BV1jdm9zHEeZ（UP 主「分析学爱好者」）亦指向此结果。
本模块记录：

- `GlobalChenTheorem : Prop := ∀ n, 4≤n → Even n → IsChenSum n`（无阈值，强于 `ChenTheorem`）；
- `global_of_eventual_and_finite`（通用拼接内核：解析阈值 `N₀` 之上 + 有限区间
  `4 ≤ n < N₀` 验证 ⇒ 全称；纯一阶推理）；`globalChen_of_eventual_and_finite`、
  `globalChen_of_chen`（由带阈值 Chen 定理 + 有限验证得全局版）、`chen_of_globalChen`（反向，
  取阈值 4）；同一模板 `strongGoldbach_of_eventual_and_finite` 适用于 Helfgott–Platt 弱哥德巴赫；
- `rank_chenFlatten_pos_of_globalChen`（每个偶数 `n ≥ 4` 的 Chen 展平 ℚ 化秩 ≥ 1，无阈值）；
  `globalChen_gap_at`（全局 1+2 下若某偶数无 Goldbach 表示，则 Chen 秩正而 Goldbach 秩零）。

**（二）1+a 谱系（1+2 / 1+1.9 / 1+1.894 / 1+1.75）**。外部一手来源：
`goldbach-proofs` 仓库 `THEOREMS.md`（`one_plus_one_nine`：`r^10 ≤ q^9`；Wu04/Wu08：
`r^500 ≤ q^447`；端点 `*_unconditional`，非循环且无 new axiom）、
Ruiyi Zhang preprint 2026-11-12（doi 10.5281/zenodo.24184562，106 页，
13 signed row estimates + switched upper bound，margin > 2.28·10⁻⁴，`r ≤ q^{3/4}`）。
本模块统一写为：

- `IsOnePlusAlphaSum k d n : Prop := ∃ p r q, Nat.Prime p ∧ (r=1∨Nat.Prime r) ∧
  Nat.Prime q ∧ n=p+r*q ∧ r^k ≤ q^d`（`a=(k+d)/k`，整数幂避开实幂）；
- 谱系特化：`IsOnePlusTwoSum`(1,1)、`IsOnePlusOnePointNineSum`(10,9)、
  `IsOnePlusOnePoint75Sum`(4,3)、`IsOnePlusOnePoint894Sum`(500,447)；
- `isChenSum_of_isOnePlusAlpha`（任一 1+a 表示都是 Chen 1+2 表示）、
  `rank_chenFlatten_pos_of_onePlusAlpha`、`globalChen_of_onePlusAlpha`、
  `isChenSum_of_isOnePlusOnePoint75`。

**核心结论（缺口不随 a 收窄而消失）**：`onePlusAlpha_witness_branch` 给出每个 1+a witness 的
二择一——`r=1` 直接是 Goldbach witness；`r` 素数则 `r·q` 非素数（半素分支，由
`semiprime_not_prime`）。于是 `onePlusAlpha_gap_exact` 对**任意** `(k,d)`（含 1+1.75 的 (4,3)）
成立：无 Goldbach 表示时 Chen 秩正而 Goldbach 秩零；大小约束 `r^k ≤ q^d` 完全不出现在结论中。
`onePlusAlpha_semiprime_column_zero`（列级见证）、`onePlusOnePoint75_gap_exact`（谱系特化）。
ATG 意义：从 1+2 推进到 1+1.75（a→1）只收窄第二项的半素因子大小，不触及「第二项须为素数」
这一步；与 §6.40 `chen_rank_gap_exact`、§6.43–6.45 秩盲性链一致——**1+1 必须单独要求某个
witness 的 `r = 1`**，这是外部 1+a 谱系给不出、ATG 秩亦看不到的缺口。

工程记录：纯 Mathlib + 本仓 `ChenP2Rank`/`ForwardReduction`，零 `sorry`，全部声明标准三公理；
编译坑：`chen_of_globalChen` 阈值须取 4（n=2 虽偶但不是 `IsChenSum`，取 0 会被 `omega` 反例否证）；
`{k d}` 在 witness branch 中不参与结论，改 `{_k _d}` 消除 unused-variable 警告。

### 6.47 `FrobeniusProjection.lean`：Feng §4.3 投影分解恒等式的独立重证（2026-12-18）

承接 §6.4 `RankBound` 的投影上界与 §6.6 `KernelBound` 的核空间步，把 Feng
（arXiv:2612.21913）§4.3 step 3 的投影分解恒等式单独落地——此前仓库只形式化了
§4.3 的核空间步与行列式计账，这一条分解恒等式是最后一块未兑现的明文靶点。

**主定理**（`frobenius_projection_decomposition`）：设 `B` 是 r 阶实矩阵，`W` 为其行空间，
`P` 为 W 上的正交投影矩阵（`rowSpaceOrthogonalProjection B`），则

  ∑ i, ∑ j, ((1 - B) i j)^2 = (r - B.rank : ℕ) + ∑ i, ∑ j, ((P - B) i j)^2.

即「1−B 的 Frobenius 平方和 = 秩亏量 + P−B 的 Frobenius 平方和」，精确量化了用
`r − rank B` 个自由参数逼近单位矩阵时的最优残差下界。

**证明机制**：逐行在 `EuclideanSpace ℝ (Fin r)` 中做勾股分解
`e_i − row_i = (e_i − proj e_i) + (proj e_i − row_i)`，两项分别落在 `W⊥` 与 `W`；
对 i 求和，用 `W⊥` 的标准正交基 + Parseval 把第一项识别为 `finrank W⊥ = r − rank B`，
再用 EuclideanSpace 范数平方 = 坐标平方和收尾。

**12 条声明**（全部标准三公理、零 `sorry`）：`euclidean_norm_sq_eq_sum_sq`、
`rowVec`、`matrixRowSpace`、`rowSpaceOrthogonalProjection`、`rowVec_mem_matrixRowSpace`、
`finrank_matrixRowSpace`、`rowVec_norm_sq`、`one_sub_rowVec_norm_sq`、
`projection_sub_rowVec_norm_sq`、`row_pythagorean_identity`、`orthogonal_complement_energy`、
`frobenius_projection_decomposition`。

工程记录：只用 mathlib（`Submodule.starProjection` / `starProjection_orthogonal_val` /
`inner_starProjection_left_eq_right`、`EuclideanSpace.basisFun_inner`），零外部假设；
subagent 初稿用 `module` + `public` 修饰消除 mathlib 迁移警告，主控改回普通 `import` /
`noncomputable section`，与本仓其他 55 个模块风格一致（那 5 条 module-system 迁移警告
不影响编译、公理与 CI）。两仓副本 SHA256 一致。

### 6.48 `ProjectionDetUpper.lean`：Feng §4.3 step 3 投影路径行列式上界（2026-12-18）

承接 §6.47 `FrobeniusProjection` 的投影分解恒等式与 §6.4 `DetUpper` 的 AM–GM 路径，把 Feng
（arXiv:2612.21913）§4.3 step 3 的**投影路径 det 上界**单独落地——这是 §7.1 第 3 步
「投影论证 `|D| ≤ (1+ε)^s`」在仓库里首次成为可机检定理，此前只有分解恒等式与并行的均值路径。

**主定理**（`proj_abs_det_le_of_frobenius`）：设 `B` 是 r 阶实矩阵，`s = rank B`，`P` 为行空间
正交投影，`0 ≤ ε ≤ 1`，能量假设 `‖1−B‖²_F = ∑∑(1−B)² ≤ ε²·r`，则对任意选定的 `s × s`
子块 `B.submatrix rows cols`：

  |det(B.submatrix rows cols)| ≤ (1 + ε)^s.

平方版 `proj_det_sq_le_of_frobenius` 给 `det² ≤ (1+ε)^(2s)`；满秩子块为特例。

**四步链**（逐条标准三公理、零 `sorry`）：

1. `rowSpaceOrthogonalProjection_frobenius_sq`：`‖P‖²_F = rank B`（逐行勾股 + Parseval，复用
   §6.47 的 `orthogonal_complement_energy`）；
2. `proj_det_upper_of_frobenius`：复用 `frobenius_projection_decomposition` 分解 + 关键不等式
   `(1−ε²)(r−s) ≥ 0`（由 `rank B ≤ r` 与 `ε ≤ 1`），把 `‖1−B‖²_F ≤ ε²r` 压到
   `‖P−B‖²_F ≤ ε²s`；
3. `frobenius_sq_le_of_proj_residual`：以 `B = P − (P−B)` 走 Frobenius 三角不等式得
   `‖B‖²_F ≤ (1+ε)²s`（算子范数界的 Frobenius 版本）；
4. `submatrix_frobenius_sq_le` + `det_sq_le_pow_sum_sq_div_card`（§6.4）对子块取 AM–GM 上界，
   开方收尾。

**强度与诚实边界**：走的是 Frobenius/AM–GM 路径，未用 mathlib 缺失的 Hadamard 行范数乘积/
算子范数 API；但结论强度达到 Feng step 3 所需的 `(1+ε)^s` 子式上界。互补区间
`ε ≥ 1` 的反向事实 `frobenius_energy_le_of_proj_residual_of_one_le` 一并保留，明确 Feng
`ε < 1` 区间该反向一般不成立，避免在文档链里误用「双向等价」。纯 Mathlib、零外部假设、
7 条声明，两仓副本 SHA256 一致。

### 6.49 `NonzeroErrorTight.lean`：开放前沿 2 闭合——`Ki ≠ 0` 的紧预算实例（2026-12-18）

§6.23 把「`Ki ≠ 0` 实例的误差预算紧性 `R + K = r`」列为开放前沿 2（此前只有 Ki=0、R=r 的
平凡取等实例 `TightBudgetLink.tight_budget_rank_equality`）。本模块把它变成可机检定理。

**主定理**（`nonzero_error_tight_instance`）：在 `n = 4` 处显式构造整数格点矩阵 `Zi`、误差矩阵
`Ki`、实矩阵 `A` 与预算参数 `R = 0, K = 1`，满足：

- `Ki ≠ 0`（误差矩阵非零）；
- `R = 0 < goldbachCount 4 = 1`（格点秩严格小于总秩）；
- 分解式 `A i j = Zi i j / 2 + 1 · Ki i j`（b=1, q=0）；
- 贴近性 `∑∑(A − goldbachFlatten 4)² = 0 < 1`；
- 真实秩取等 `rank Zi = 0 = R`、`rank Ki = 1 = K`、`goldbachCount 4 = R + K`。

**构造**：取 `T = {2}`（n=4 的唯一 Goldbach 行），`Zi = genZi 4 T`、`Ki = genKi 4 T`、
`A = genA 4 T`。把第 2 行从格点侧整行转到误差侧：`Zi = 0`（每行逐项 `norm_num` 验证），
`Ki` 仅在 (2,2) 取 1（镜像自配对），`A = flattenInt 4` 实化故贴近误差为 0。

**夹逼机制**：行支撑 ⊂ T 给 `rank Ki ≤ 1`，`Ki ≠ 0` 给 `rank Ki > 0`，故 `rank Ki = 1`；
`rank Zi = 0`。把 `rank Zi ≤ 0`、`rank Ki ≤ 1`、贴近误差 0 喂给
`goldbachCount_error_tradeoff` 得 `goldbachCount 4 ≤ 1`，配合 `goldbachRowSet` 基数给的正性
`0 < goldbachCount 4` 夹出 `goldbachCount 4 = 1`，于是 `rank Zi + rank Ki = goldbachCount 4`。

**意义**：紧性 `R + K = r` 在 `Ki ≠ 0` 情形首次有了显式见证，缩小了 §6.23 开放区 1 的
表述空间；但实例是 n=4 的最小情形（r=1），一般 n 的 `R < r` 紧实例仍待构造。3 条声明、
纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.50 `ThreeSiteBoundary.lean`：ATG 三站点适用边界——flattening 秩盲于 price（2026-12-18）

把 §7.1 Feng §4.4 的警示做成可机检定理：当站点数 ≥ 3 时，三个 site-vs-rest flattening
秩相等**不保证**张量的 price（几何/熵价格）相等——flattening 秩检验会漏掉 price 差。

**反例**：`Fin 2 × Fin 2 × Fin 2` 上的两个有理张量——`tensorY`（偶校验，4 个支撑点
(0,0,0)/(0,1,1)/(1,0,1)/(1,1,0)）与 `tensorU`（多加 (0,0,1)，共 5 点）。定义三种展平
`flatten_ab`/`flatten_ac`/`flatten_bc`（分别 A|(B,C)、B|(A,C)、C|(A,B)）。

**两族结果**：
- `rank_eq_two_of_det_ne_zero`（二阶非奇异子式 ⇒ rank=2，上界 `rank_le_card_height` +
  下界 `rank_of_det_ne_zero` + `rank_submatrix_le_of_finite_width`）给出六个 flattening 秩
  精确为 2（`firstTwoCols` 抽取的 2×2 子式 det=1≠0）——Y/U 三者秩逐项相等；
- `priceProxy`（支撑基数）给 `tensorY_price_proxy=4`、`tensorU_price_proxy=5`（kernel
  `decide`，无 native_decide），严格差 4<5。

**主定理** `flatten_rank_blind_to_price`：三个 flattening 秩逐项相等 ∧ `priceProxy Y < priceProxy U`。
作为离散价格代理，支撑基数单调反映 Feng 几何/熵价格的支撑代价；完整的 log-price 形式化代价高，
本模块停在可机检的最小反例。

**适用边界**：本地哥德巴赫展平是行/列**两站点**（§6.4 `rank_flatten_row_scale_eq`、
§6.48/6.47），本边界不适用于本地主线；它标记 ATG 价格理论在 ≥3 站点时不能只看 pairwise
flattening 秩。19 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.51 `TightGeneralN.lean`：一般 n 的紧实例（2026-12-18）

承接 §6.49 `NonzeroErrorTight` 的 n=4 特例，把它推广到**任意偶数 n**：在显式正性前提
`hg : 0 < goldbachCount n` 下构造满足误差预算与秩取等的紧分解。

**构造**：全切分取 `T = goldbachRowSet n`，令 `Zi = genZi n T`、`Ki = genKi n T`、
`A = genA n T`（= `flattenInt n` 的实数化），`R = 0`、`K = goldbachCount n`。

**两族关键引理**：
- `tight_genKi_rowSet_submatrix_apply`：`genKi n T` 在 Goldbach 行块上逐项等于镜像置换
  指示矩阵（`tight_mirror_equiv` 是 `p ↦ n−p` 的对合，`tight_mirror_equiv_apply_apply` 为
  `@[simp]`）；
- `tight_rank_genKi_rowSet`：`rank (genKi n T 的 ℝ 化) = goldbachCount n`——上界用
  `rank_le_card_of_support_subset`，下界用 `goldbachBlock_rowSet_mulVec` 型满射
  （`Matrix.mulVec_surjective_iff_rank_eq_card`），避开置换行列式 API；
- `tight_genZi_rowSet_zero`：全切分下非 Goldbach 行本为 0、Goldbach 行相消，故 `genZi = 0`。

**主定理** `tight_instance_of_goldbachCount_pos (n) (hg : 0 < goldbachCount n)`：
`∃ Zi Ki A R K, Ki ≠ 0 ∧ R < goldbachCount n ∧ (∀ij, A ij = Zi ij/2 + Ki ij) ∧
‖A − flatten‖²_F < 1 ∧ rank(Ziℝ)=R ∧ rank(Kiℝ)=K ∧ goldbachCount n = R + K`。

**诚实边界**：`hg` 是显式前提、非本仓库证明的定理（它等价于待证的 Goldbach 正性），
本模块贡献的是「一旦有正性，紧实例可在一般 n 上机检构造」这一结构结论，
与 §6.23 相图、§6.49 的 n=4 实例一致。6 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.52 `FengConstant.lean`：从能量预算导出 Feng §4.3 精确常数（2026-12-18）

§6.21 `RefineBound` 把 Feng §4.3 的精化比写成抽象增益 `q − log₂(C/s)/2`，并在文档里指出
「AM–GM 给 `log₂(1+ε) ≤ L/2`（`L=log₂(C/s)`）时取 Feng 精确形式 `q − log₂(1+ε)`」，
但此前这一步由调用方额外提供 `C`/`hL` 假设，未从误差预算本身推出。本模块把这一步闭合：
用与 `KernelBound` 相同的误差预算 `‖1−B‖²_F ≤ ε²·s` 直接推出 Frobenius 天花板与精确增益。

**关键链**：
- `sum_sq_add_le_sqrt`：有限和平方形式的 Cauchy–Schwarz 三角 `(∑(x+y)²) ≤ (√∑x²+√∑y²)²`；
- `one_matrix_frobenius_sq`：`‖1‖²_F = s`；
- `frobenius_sq_le_of_error_budget`：`‖1−B‖²_F ≤ ε²s ⇒ ‖B‖²_F ≤ (1+ε)²s`——
  把 `B = 1 + (B−1)` 代入三角，再用 `√‖1−B‖² ≤ ε√s`；
- `logb_frobenius_gain`：取 `C=(1+ε)²s` 时 `log₂(C/s)/2 = log₂(1+ε)`（`Real.logb_pow` + `field_simp`）。

**主定理** `goldbachCount_feng_exact`：在 `RankBound` 的格点分解 / 缩放 / 行列式非零 /
`b·R ≤ q·(s−R)` 场景与能量预算 `‖1−(Zr+Gr)‖² ≤ ε²(n+1)` 下，调用方只需额外给标量界
`log₂(1+ε) ≤ q`（增益非负），即得
`(1−ε²)·goldbachCount n·(q − log₂(1+ε))/(q+b) ≤ R`。
`C=(1+ε)²(n+1)` 与其正性、增益非负所需的 Frobenius 上界全部由能量预算与标量界推出，
不再由调用方 postulate。

**诚实边界**：整除/行列式步仍假设 `Zr+Gr` 可逆（`hdet`）与 dyadic 格点前提（继承 `RankBound`），
本模块贡献的是「把抽象增益常数从误差预算自动特化为 Feng 精确常数」这一步，非无条件证明。
5 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.53 `SubspaceDet.lean`：子空间行列式步——把 det 下界限制到秩子空间（2026-12-18）

§6.21 `RefineBound.lean` 的诚实边界指出：Feng 精化比 `R/r ≥ (1−ε²)(q−log₂(1+ε))/(q+b)` 的证明在 `B = Zr+Gr` 奇异时，需要把整除行列式下界限制到 `rank B` 维的非零子空间；此前 `RankBound` 的 det 下界要求 `B` 本身可逆（`hdet`）且需 `hexpo : b·R ≤ q·(s−R)`。本模块闭合这一步，且**去掉 hexpo 前提**。

**关键链**：
- `exists_rank_submatrix_det_ne_zero`（通用域）：任意秩 `d` 矩阵存在 `d×d` 子矩阵行列式非零——必须行 `f`、列 `g` **分别**注入选取（principal minor 对一般矩阵为假，如 `[[0,1],[0,0]]`）；证法用 `exists_linearIndependent'` 两次选行空间基/列空间基并各重编号成 `Fin d`。
- `submatrix_frobenius_le`：注入行列选取的子矩阵元素平方和不超过原矩阵（`Finset.sum_image` + `sum_le_sum_of_subset_of_nonneg`）。
- `rank_lower_bound_of_subspace`（核心）：非奇异 `d×d` 子矩阵 `B' = B.submatrix f g` 继承 dyadic 格点分解（`2^{-b}` 格点 + `2^q` 整除误差）与格点秩上界 `rank Z' ≤ R`，其 Frobenius 平方和 `≤ C`，则 `2·q·d ≤ 2·(q+b)·R + d·log₂(C/d)`。
- `rank_lower_bound_of_singular_grid`：自动取 `d = B.rank` 的非奇异子矩阵，`B` 不必可逆。

**相对 RankBound 的改进**：整除下界保留原始形式 `2^{(q+b)(d−R)} ≤ 2^{bd}·|det B'|`，取 `log₂` 后 `2bd` 与 `2(q+b)(d−R)` 中的 `2bd` 自动抵消（`Real.logb_mul` 展开右端为 `bd + log₂|det|`），再与 `log₂(det²) ≤ d·log₂(C/d)` 联立消去 `log₂|det|`——**不需要 hexpo**，比 `RankBound.rank_lower_bound_of_grid` 更强。

**诚实边界**：仍是「若存在满足 dyadic 格点分解的非奇异子矩阵且格点秩 `≤ R`，则给出秩下界」的条件定理，子矩阵能量上界 `C` 由调用方给（可由 FrobeniusProjection/FengConstant 的能量预算提供）；非无条件证明。4 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.54 `SingularFeng.lean`：Feng §4.3 完整精化比（奇异 B、无 hexpo，2026-12-18）

§6.21 `RefineBound` 与 §6.52 `FengConstant` 的完整精化比都继承 `RankBound` 两个前提：`hdet : (Zr+Gr).det ≠ 0`（B 可逆）与 `hexpo : b·R ≤ q·(s−R)`。§6.53 `SubspaceDet` 已在整除步去掉这两个前提；本模块把整条 Feng §4.3 链在奇异 B 下拼完整。

**拼接链**（四块）：
- `SubspaceDet.rank_lower_bound_of_singular_grid`：`d = rank(Zr+Gr) > 0`、`R ≤ d` 时 `2qd ≤ 2(q+b)R + d·log₂(C/d)`（无 det 非零、无 hexpo）；
- `KernelBound.rank_sub_one_ge_of_energy`：同一能量预算 `‖1−B‖²_F ≤ ε²(n+1)` 给 `(1−ε²)(n+1) ≤ rank(B)`（核空间每维由单位能量支付）；
- `FengConstant.frobenius_sq_le_of_error_budget`：`C = (1+ε)²(n+1)` 是 Frobenius 天花板；
- `RefineBound.rank_ge_of_log_bound` + `refined_ratio_bound`：log 重排 + 核界/展平秩上界合并。

**主定理** `goldbachCount_feng_singular`：`(1−ε²)·goldbachCount n·(q − log₂(C/d)/2)/(q+b) ≤ R`，其中 `d = rank(Zr+Gr)`、`C = (1+ε)²(n+1)`，**同时去掉 hdet 与 hexpo**。核步合并处对 `ε ≤ 1` 与 `ε > 1` 分情形（后者左端为负、平凡成立），故不需 `ε ≤ 1` 假设。

**满秩退化** `goldbachCount_feng_singular_full_rank`：若 `rank(Zr+Gr) = n+1`，则 `logb_frobenius_gain` 给 `log₂(C/d)/2 = log₂(1+ε)`，恢复 Feng 精确常数比 `q − log₂(1+ε)`，而前提严格弱于 `FengConstant.goldbachCount_feng_exact`（不要求 `det ≠ 0`、不要求 hexpo）。

**诚实边界**：仍需能量预算、`rank(B) > 0`、`R ≤ rank(B)`、`q+b > 0`、增益非负 `log₂(C/d) ≤ 2q`；这是条件精化，非无条件正性证明——`ForwardInput.bridge` 的非循环解析输入仍是主线缺口。2 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.55 `FengRankPos.lean`：从能量预算自动推出 rank(B)>0——去掉 hd 前提（2026-12-18）

§6.54 `SingularFeng` 的主定理要求调用方显式提供 `hd : 0 < rank(Zr+Gr)`；本模块证明这个前提在 `0 ≤ ε < 1` 时是冗余的，从而把 Feng §4.3 精化比的调用面进一步收窄。

**§1 正性传递** `rank_pos_of_energy_budget_lt_one`：把同一能量预算 `‖1−B‖²_F ≤ ε²(n+1)` 喂给 `KernelBound.rank_sub_one_ge_of_energy`（其中 `B = Zr+Gr`，`L = 1−B`），得 `(1−ε²)(n+1) ≤ rank(B)`；当 `0 ≤ ε < 1` 时 `ε² < 1`（由 `sq_nonneg (ε−1)` 与 `sq_nonneg ε` 经 nlinarith 得到），故左端 `(1−ε²)(n+1) > 0`，经 `lt_of_lt_of_le` 与 `Nat.cast_pos.mp` 传递出 `0 < rank(B)`。关键化简是 `1 − (1 − (Zr+Gr)) = Zr+Gr`（逐项 `simp [Matrix.sub_apply]`）。

**§2 主定理** `goldbachCount_feng_singular_no_hd`：与 `SingularFeng.goldbachCount_feng_singular` 同结论但去掉 `hd` 前提，分两情形：
- `ε < 1`：由 §1 推出 `hd` 后直接接 §6.54 主定理；
- `ε ≥ 1`（`le_of_not_gt`）：`hcoef : 1−ε² ≤ 0`（`nlinarith [hge, sq_nonneg (ε−1)]`），增益项 `q − log₂(C/d)/2 ≥ 0` 由 `hL' : log₂(C/d) ≤ 2q` 经 `div_le_iff₀` 推出，于是左端 = 非正系数 × 非负计数 × 非负增益 / 正分母 ≤ 0（`mul_nonpos_of_nonpos_of_nonneg` 两次 + `div_nonpos_of_nonpos_of_nonneg`），而 `R ≥ 0`，故由 `le_trans` 平凡成立。

**诚实边界**：调用方仍需能量预算、`R ≤ rank(B)`、`q+b>0`、增益非负；去掉的只是 `rank(B)>0`（已由能量预算 + `ε<1` 蕴含）——仍是条件精化，非无条件正性证明，`ForwardInput.bridge` 的非循环解析输入仍是主线缺口。2 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.56 `HadamardDetBound.lean`：经典 Hadamard 行列式不等式（2026-12-18）

§6.48 `ProjectionDetUpper` 的 det 上界走的是 Frobenius/AM–GM 路径（`det² ≤ (∑∑A²/n)^n`，由算术平均 ≥ 几何平均）。本模块补上严格更强的经典 **Hadamard 不等式**：实数方阵满足

```
|det A| ≤ ∏ᵢ ‖rowᵢ(A)‖₂     ⇒     det² ≤ ∏ᵢ ∑ⱼ Aᵢⱼ²
```

因为 AM ≥ GM，`(∑∑A²/n)^n ≥ ∏ᵢ‖rowᵢ‖²`，故本界严格强于 DetUpper 的 AM–GM 版（各行范数相等时取等）。这是 det 上界工具链的一次独立加强，非新猜想假设。

**构造路径（Gram–Schmidt，全部 Mathlib 现成 API）**：

1. 把行向量族 `f i = WithLp.toLp 2 (A i)` 看成欧氏空间 `EuclideanSpace ℝ (Fin n)` 的向量。`euc_norm_sq_eq_sum_sq` 用 `real_inner_self_eq_norm_sq` + `PiLp.inner_apply` 把 ‖x‖² 还原成坐标平方和。
2. Mathlib 的 `InnerProductSpace.gramSchmidtOrthonormalBasis_det` 给正交规范基 `b`：`b.toBasis.det f = ∏ᵢ ⟪b i, f i⟫`。
3. `det_euc_std_basis`：标准正交基下同一行族的 det 就是 `A.det`（逐项 `inner` = 坐标，得矩阵 `Aᵀ`，`det_transpose` 不改变 det）。
4. `abs_det_orthonormal_change`：两个正交规范基的变换矩阵 `M` 满足 `M·Mᵀ=1`（第 (i,k) 项 = `⟪b k, b i⟫ = δᵢₖ`），取 det 得 `|M.det|²=1`，故 `|M.det|=1`。由 `toMatrix_mul_toMatrix` 的 det 展开得 `|det A| = |∏ᵢ ⟪b i, f i⟫|`。
5. Cauchy–Schwarz（`abs_real_inner_le_norm`）+ `‖b i‖=1`（正交规范）给每因子 `|⟪b i, f i⟫| ≤ ‖f i‖`，连乘收尾得 `abs_det_le_prod_row_norm`；平方后由 `Finset.prod_pow` 与 §1 的坐标还原得主定理 `abs_det_sq_le_prod_row_sum_sq`。

**诚实边界**：本模块只加强 det 上界工具链，是 Feng §4.3 det 上界的另一种更紧形式；它**不触碰** `ForwardInput.bridge`（input → 0<rank 需非循环解析输入），也不提供哥德巴赫正性。7 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.57 `HadamardEnergy.lean`：两条 det 上界的关系与逐行能量预算（2026-12-18）

§6.55 的 Hadamard 逐行界 `det² ≤ ∏ᵢ ∑ⱼ Aᵢⱼ²` 与 §6.48 的 DetUpper 全局 AM–GM 界 `det² ≤ ((∑ᵢⱼ Aᵢⱼ²)/n)^n` 此前并存于工具链，但「前者严格强于后者」只是文档声称、无形式化证据。本模块填补这个缺口，并把 Hadamard 界推广到逐行能量预算。

**四条声明**：

1. `prod_row_sum_sq_le_pow_sum_sq_div_card`：`∏ᵢ∑ⱼAᵢⱼ² ≤ ((∑ᵢ∑ⱼAᵢⱼ²)/n)^n` —— 直接把 `DetUpper.prod_le_pow_sum_div_card`（AM–GM）作用在行能量族 `z i = ∑ⱼAᵢⱼ² ≥ 0` 上。等号当且仅当各行能量相等，故 Hadamard 界严格强于 AM–GM 界（只在各行等能量时取齐）。
2. `det_sq_le_amgm_via_hadamard`：`det² ≤ (总能量/n)^n` —— §6.55 主定理接 §1，给出 DetUpper 的 AM–GM det 界的**第二证明**（不经 `MᵀM` 特征值/迹，走 Gram–Schmidt + Cauchy–Schwarz + AM–GM）。
3. `det_sq_le_prod_of_row_energy`：若逐行预算 `∑ⱼAᵢⱼ² ≤ cᵢ`（∀i），则 `det² ≤ ∏ᵢ cᵢ` —— Hadamard 主定理接 `Finset.prod_le_prod'`。这是能量预算的逐行版，允许各行能量上界不同。
4. `prod_row_energy_le_pow_of_sum_le`：若 `cᵢ ≥ 0` 且 `∑ᵢcᵢ ≤ C`，则 `∏ᵢcᵢ ≤ (C/n)^n`（`n=0` 时两边同为 1）—— AM–GM + `div_le_div_of_nonneg_right` + `pow_le_pow_left₀`。与 §3 串成完整链 `det² ≤ ∏cᵢ ≤ (C/n)^n`：逐行预算收回到全局能量界。

**诚实边界**：本模块是 det 上界工具链**内部**的关系定理与预算推广，不引入新猜想假设，不触碰 `ForwardInput.bridge`（input → 0<rank 需非循环解析输入），也不提供哥德巴赫正性。4 条声明、纯 Mathlib 零外部假设、标准三公理、零 `sorry`。

### 6.58 `UnitRestriction.lean`：从参考仓 MA10 借鉴的单位限制 vs 原始和接口（2026-12-18，任务书 A2）

任务书 Part A 任务 A2 要求核查参考仓 `fuck-tecent/goldbach-atg` 的 `ma10_bridge.lean`
是否给本仓带来「原始和 vs 单位限制和」的桥接隐患。核查结论：**本仓不存在该隐患**——
`GoldbachATG/WeightedBridge.lean`（99 行，走 `goldbachLogCorr` + `ArcDecomposition` 路径）
全仓无 `DirichletCharacter` / `splitDot` / `rawTypeII` / `vonMangoldt` 概念。
但参考仓 MA10 的接口约束本身有形式化价值，故抽象成自包含模块落地。

参考仓源码事实（`ma10_bridge.lean`）：`sign_normalized_bridge` 的右端是单位限制和
`unitTypeIIAt`（`(N−mn).Coprime N`），有恒等式 `rawTypeII_eq_unit_add_nonUnit`；
MA1 §5 把右端字面替换为原始和 `rawTypeII(N)` 在 `N=12` 被核证伪
（`R_12 = −(log 2)² ≠ 0`，`T×(12)=0`）。

**十四条声明**：

1. `unitRestrictedSum (s) (p) [DecidablePred p] (w)` / `nonUnitSum` —— 对谓词 `p` 的互斥划分求和，
   定义在 `Finset` 上，抽象掉具体数论背景。
2. `raw_eq_unit_add_nonUnit` —— 原始和 = 单位限制和 + 非单位和（划分恒真，无公理）。
3. `unitRestrictedSum_eq_zero` / `raw_eq_unit_iff_nonUnit_eq_zero` —— 单位限制和为零、以及
   「原始和 = 单位限制和 ⇔ 非单位和 = 0」的等价。
4. `typeIIPairsPure (U N) : Finset (ℕ × ℕ)`（`U<m ∧ U<n ∧ 2mn<N`）与
   `typeIIPairsPure_one_twelve : typeIIPairsPure 1 12 = {(2,2)}` —— `N=12` 唯一合法素数对。
5. `reflectedUnit (N) (q) := (N − q.1*q.2).Coprime N`（附 Decidable 实例）与
   `not_reflectedUnit_12 : ¬ reflectedUnit 12 (2,2)`（`¬Coprime 8 12`，`by decide` 零公理）。
6. `unitRestrictedSum_twelve_zero`、`rawSum_twelve_one`、`raw_ne_unitRestricted_twelve`、
   `nonUnitSum_twelve_ne_zero` —— `N=12` 处单位限制和为 0 而原始和为 1，字面替代被证伪。

**诚实边界**：本模块不引入任何外部数学假设，不触碰 `ForwardInput.bridge`，
不提供 `goldbachCount` 正性；它只固化「桥右端只能是单位限制和，不能是原始和」这一接口约束，
供未来若把圆法特征桥接入 ATG 时使用。14 条声明（3 个定义 + 1 个 instance + 10 条定理）、纯 Mathlib、标准三公理、零 `sorry`
（`not_reflectedUnit_12` 甚至零公理，纯 `decide`）。

### 6.59 `TensorBlockIso.lean`：共享标签展平的单位块结构（2026-12-19，任务书 B Step 1）

联合任务书 Part B Step 1 要求形式化「共享指标乘积张量 `Y = ⊗_ν D_{Iν}(dν)` 在一切割上删全零行列后
同构于全 1 矩阵 ⊗ `I_r`，故展平秩恰为 `r`；提取受扰动子块 `B = Z₀ + G₀ = I_r − E₀`」。
本仓 `ATGInterface.lean` 已有共享标签展平 `diagMat A B d` 的完整秩理论（`diagMat_rank_eq : rank = d`
与常值行/列刻画），故本模块在其上补齐三件此前缺口，**不重复**已有秩结论：

1. **删零行列 = `I_d` 子矩阵**：`diagMat_submatrix_constRow_eq_one` —— 由常值行/列刻画与
   `diagMat_constRow_apply`（`δ_{jk}`）得 `(diagMat A B d).submatrix (constRow A) (constRow B) = 1`；
   `diagMat_submatrix_constRow_rank` 给该子块秩 = `d`（即 `r = d`）。不同块互不重叠正是 `δ_{jk}`。
2. **Frobenius 归一化**：`diagMat_entry_sq_eq_self`（元素非 0 即 1）+ `diagMat_frobenius_sq`
   （`∑∑(diagMat)² = d`，整张矩阵恰 `d` 个 1，落在 `(constRow A j, constRow B j)`）——
   这是 Step 2 中 `‖Y‖_F²` 与块结构的归一化系数对照；`constRow_injective` 提供单射计数。
3. **受扰动子块提取**：`diagMat_subblock_of_decomposition` —— 若 `diagMat = Z + G + E`，
   取同一常值子块并用 `submatrix_add` 得 `Z₀ + G₀ = I_d − E₀`，即任务书的 `B = I_r − E₀`。

**诚实边界**：本模块只形式化单个共享指标（`d` 值）的块结构；多共享指标的 Kronecker 张量积推广
不在现有 `diagMat` 框架内，留作后续。6 条声明均为纯 Mathlib、标准三公理、零 `sorry`；
`constRow_injective` 仅依赖 `Classical.choice`，其余 5 条依赖 `[propext, Classical.choice, Quot.sound]` 子集。
这把任务书 `ATG-BRIEF-STATUS.md` 的 Step 1 从 PARTIAL 提到 DONE（单指标形态）。

### 6.60 `KroneckerBlock.lean`：Step 1 的多共享指标 Kronecker 推广（2026-12-19）

§6.59 `TensorBlockIso` 只形式化单个共享指标 `d`；任务书 Step 1 原文的输入是
`Y = ⊗_ν D_{Iν}(dν)`（多共享指标乘积张量），要求删零行列后 ≅ `I_r`、`rank = r`。
本模块在 `TensorBlockIso` 之上补齐双指标 Kronecker 推广的四个组件（4 条声明，纯 Mathlib）：

1. **`kronecker_frobenius_sq`**：Kronecker 积的元素平方和乘法性
   `∑∑(A ⊗ₖ B)² = (∑∑A²)·(∑∑B²)`（一般有限类型，纯求和恒等：展开 `Fintype.sum_prod_type`、
   换序 `Finset.sum_comm`、`Finset.sum_mul`/`mul_sum`）。这是 Step 2 `‖Y‖²_F` 在张量积下的归一化基础。
2. **`kron_submatrix_constRow_eq_one`**：两共享指标展平 `diagMat A₁ B₁ d₁ ⊗ₖ diagMat A₂ B₂ d₂`
   在常值行×常值列子块上 = `I_{d₁·d₂}`（`kroneckerMap_submatrix_submatrix` + 单指标 `I_d` + `one_kronecker_one`）；
   不同块互不重叠推广到双指标。
3. **`kron_submatrix_constRow_rank`**：该子块秩 = `d₁·d₂`（`Matrix.rank_one`），即多指标展平秩为各指标之积 `r = r₁·r₂`。
4. **`kron_frobenius_sq_eq_prod`**：两个 diagMat 张量积的元素平方和 = `d₁·d₂`
   （`kronecker_frobenius_sq` + 两次 `diagMat_frobenius_sq`），与子块秩一致，给出 `‖Y‖²_F = r` 的归一化关系。

**诚实边界**：只做到**双**指标的 Kronecker 积（mathlib 有 `kronecker_assoc`，任意有限多指标可归纳推广，
本模块不逐一展开）；不触碰 `ForwardInput.bridge`、不提供正性、不改变任何哥德巴赫接口。
4 条声明均标准三公理、零 `sorry`，`#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。

### 6.61 `DensityBoundary.lean`：密度假设的去条件化边界 × 渐近密度衔接（2026-12-19）

goal 点名的两个待闭环增量——「`densityHyp` 去条件化边界刻画」与「条件链衔接
`goldbachCount` 渐近下界」——由本模块一次性落地（12 条声明：4 定义 + 8 定理，
纯 Mathlib 零外部假设）。

**第一部分：渐近密度衔接**（把外部解析输入从「全称」降到「渐近 + 有限验证」）：

1. `densityHypEventually δ : Prop`：`∃ N₀, ∀ n, max N₀ 4 ≤ n →
   δ·n/(log n)² ≤ goldbachCount n`——GRH + 谱假设真正能承担的下界形态（充分大 `n`）。
2. `densityHypEventually_of_density`：全称密度 ⇒ 渐近密度（取 `N₀ = 4`）。
3. `densityHyp_of_eventually_and_finite`：渐近下界 + 阈值以下 `[4, N₀)` 的有限验证
   ⇒ 恢复全称 `densityHyp δ`。这是「解析阈值 + 有限区间机器验证」全局 1+2 方法论
   在密度假设层面的拼接内核。
4. `densityHyp_iff_eventually_and_finite`：全称密度 ⇔ 渐近部分 ∧ 有限部分（等价拆分）。
5. `strongGoldbach_of_eventualDensity`：渐近密度 + `δ > 0` + 有限验证 ⇒ `StrongGoldbach`
   （衔接 `strongGoldbach_of_density`），把解析输入负担降到渐近部分。

**第二部分：去条件化边界**（证明「密度零」严格弱于「逐点密度」，去条件化会丢信息）：

6. `densityZeroHyp_of_densityHyp`：`densityHyp δ ∧ δ > 0 ⇒ densityZeroHyp`
   （经强哥德巴赫中转的正向蕴含）。
7. `countDensityHyp c δ`（抽象计数函数 `c` 上的逐点密度下界）/`predDensityZero p`
   （谓词密度零）/`oneExceptionCount`（`c 4 = 0`、其余 `c n = n+1` 的单点例外反例）。
8. `oneExceptionCount_predDensityZero`：反例例外集至多 `{4}`，故谓词密度零——用
   `exists_nat_gt (1/ε)` 取阈值 `N`，配合 `div_lt_iff₀` 得 `1 ≤ ε·X`（`X ≥ N`）。
9. `oneExceptionCount_not_countDensityHyp`：但 δ=1 的逐点密度下界在 `n=4` 失败
   （`4/(log 4)² > 0 = c 4`）。
10. **主定理** `densityZero_not_sufficient_for_density`：∃ c δ>0，谓词密度零成立而
    逐点密度下界失败——**密度零不足以去条件化出 `densityHyp`**。

**诚实边界**：本模块不证明 GRH、不证明任何密度下界的数论内容；第一部分给出拼接
骨架（解析渐近部分仍是外部输入），第二部分给出严格性反例（抽象计数函数层面）。
`densityHyp δ` 的逐点正性入口仍需 GRH + 谱假设（§6.20/§6.35），有限区间验证由
数值覆盖；ForwardInput.bridge 的算术输入仍是唯一无条件不可闭合的外部阻塞。
12 条声明全标准三公理、零 `sorry`。

### 6.62 `ShortIntervalWitness.lean`：短窗口表示存在的有限充分条件（2026-12-19，任务书第四章方向 (i)）

§6.1 `LocalSupport` 给出局部限制精确秩 `rank(goldbachBlock n S) = (localPrimeRows n S).card`，
§6.2 `Unordered` 给出无序计数归约；但早期第四章方向 (i) 一直未把两者拼成「短区间内
表示存在」的充分条件。本模块补上这个纯组合接口（12 条声明：10 定理 + 2 定义），
**只做从存在到存在的重言式拼接，不产生任何新数论下界**：

1. `isGoldbachSum_of_mem_localPrimeRows`：局部素数行 `p ∈ localPrimeRows n S` 本身
   就编码一个表示 `p + (n−p) = n`（两端素数由 `mem_localPrimeRows` 直接给出，
   `p ≤ n` 由 `Fin` 界 + `omega`）；
2. `isGoldbachSum_of_localPrimeRows_nonempty` / `rank_goldbachBlock_pos_iff`
   （经 `rank_goldbachBlock_local` + `Finset.card_pos`）；
3. **核心有限充分条件** `isGoldbachSum_of_rank_goldbachBlock_pos`：
   `0 < rank(goldbachBlock n S) ⇒ IsGoldbachSum n`——ATG 局部秩正 ⇒ 表示存在；
4. 局部无序版：`localUnorderedIndexSet n S`（取 `p ≤ n−p` 的一半）、
   `localUnorderedCount`、`localUnorderedCount_pos_iff`、
   `isGoldbachSum_of_mem_localUnorderedIndexSet` /
   `isGoldbachSum_of_localUnorderedCount_pos`；
5. 有序/无序非空等价 `localPrimeRows_nonempty_iff_unordered`：由镜像封闭性
   `mirror_mem_localPrimeRows`，`p ≤ n−p` 与 `n−p ≤ p` 必居其一，取较小端作代表；
   配套两个方向 `localPrimeRows_nonempty_of_localUnordered` /
   `localUnordered_nonempty_of_localPrimeRows`。

**诚实边界**：本模块是接口补全，输入「局部秩正」或「局部无序计数正」本身就要先有
一个 Goldbach 表示（局部素数行非空 ⇔ 存在 p 使两端素数），因此不构成对猜想的推进；
真正缺的仍是 `ForwardInput.bridge` 的算术输入（无条件不可闭合的外部阻塞）。
12 条声明全标准三公理、零 `sorry`。

### 6.63 `SieveResidue.lean`：小素数 2/3/5 筛法剩余类（2026-12-19，任务书第四章方向 (ii)）

任务书第四章方向 (ii) 要求形式化「Goldbach 指标在小素数筛下的必要条件」。本模块给出纯
Mathlib 的精确剩余类刻画，11 条声明（10 定理 + 1 定义，`reducedResidueThirty`）：

1. 素数模小素数分类 `prime_mod_two` / `prime_mod_three` / `prime_mod_five`：素数要么等于该小素数，
   要么落在非零剩余类（用 `Nat.dvd_of_mod_eq_zero` + `hp.dvd_iff_eq` 排除零类）；
2. 缩剩余类集 `reducedResidueThirty = {1,7,11,13,17,19,23,29}` 与判据
   `residue_thirty_coprime_iff_mem`（`interval_cases r` + `decide` 穷举 30 类）；
3. `prime_gt_five_residue_thirty`：大于 5 的素数模 30 必落八大缩剩余类——把模 2/3/5 三条
   非零约束用 `omega` 提升到模 30，再 `interval_cases` 穷举；
4. 有序计数纤维分解 `goldbachCount_eq_sum_residue_mod30`（`Finset.card_eq_sum_card_fiberwise`，
   纤维按 `p % 30` 切分）；
5. `n ≡ 0 (mod 30)` 且 `n > 30` 时 Goldbach 指标不为 2/3/5（`goldbachIndexSet_ne_two/three/five`：
   若 p=ℓ 则 `ℓ ∣ n−ℓ`，素数性迫使 `n−ℓ=ℓ`，即 `n=2ℓ≤10`，与 `n>30` 矛盾），从而
   `goldbachIndexSet_residue_thirty`：全部指标落八大缩剩余类。

**诚实边界**：这是筛法的「必要条件」侧（指标必须落在缩剩余类），不提供下界、不构造表示、
不触碰 `ForwardInput.bridge`。11 条声明全标准三公理（`reducedResidueThirty` 仅 `[propext, Quot.sound]`）、
零 `sorry`。

### 6.64 `ConvexSpanRank.lean`：离散凸包跨度控制展平秩（2026-12-19，任务书第四章方向 (iii)）

ATG 以共享指标集凸包半周长 `Δ(I) = ½∫width(u)du` 度量几何尺度，并给共享张量赋权
`w(Y) = Σ Δ(I_ν) log d_ν`。本模块形式化该关系的**一维离散影子**（不做连续几何）：有限集
`S ⊆ ℕ` 的凸包是实区间 `[min S, max S]`，直径（一维 `Δ` 替代）为 `max S − min S`，
有限性给出 `S.card ≤ diameter + 1`。4 条声明：

1. `convexSpan (S) := if h : S.Nonempty then S.max' h − S.min' h else 0`；
2. `card_le_span_add_one`：`S ⊆ Icc (min' S) (max' S)`，`Nat.card_Icc` 给区间基数 `diameter+1`，
   由 `Finset.card_le_card` 得界；
3. `goldbachCount_le_span_add_one` / `flatten_rank_le_span_add_one`：特化 `S = goldbachIndexSet n`，
   配合 `rank (ℚ-flattenInt n) = goldbachCount n = card S`，得几何跨度控制展平秩
   `rank ≤ convexSpan + 1`；
4. `convexSpan_mono`：集合膨胀不缩小跨度（`min'` 反单调 + `max'` 单调 + Nat 减法单调）。

**诚实边界**：这是一维离散影子，不是 ATG 连续 `Δ`/权重不等式，也不是任何密度或正性结果；
不触碰 `ForwardInput.bridge`，不构成对猜想的推进。4 条声明全标准三公理、零 `sorry`。

### 6.65 `AsymptoticAnalyticBridge.lean`：渐近解析输入到 ATG 条件链的拼接内核（2026-12-19，goal 点名增量）

goal objective 点名的「条件链衔接 `goldbachCount` 渐近下界」此前只完成了一半：§6.61
`DensityBoundary` 定义了渐近下界 `densityHypEventually δ` 与拼接内核
`densityHyp_of_eventually_and_finite`（渐近 + 有限验证 ⇒ 全称密度），但 §6.35
`GRHPlusSBridge.AnalyticDensityInput.bridge` 仍要求外部解析输入**直接给出全称** `densityHyp δ`——
与外部 Li–Liu / GRH+S 真正能承担的「充分大 n 渐近下界」之间存在接口缺口。本模块补上这个缺口，
10 条声明（1 结构 + 3 别名/定义 + 6 定理/定义）：

1. `AnalyticEventuallyInput`：`bridge : GRH → spectral → {δ // 0 < δ ∧ densityHypEventually δ}`
   ——外部输入只需给渐近密度下界（而非全称）；`LiLiuEventuallyInput` /
   `PairCorrelationEventuallyInput` 为 Li–Liu 的 Hypothesis S 与零对关联（PC）路线别名；
2. `EventuallyFiniteVerifier : Prop`：对任意 δ 与渐近下界 hEV，补齐阈值 `Classical.choose hEV`
   以下 `[4, N₀)` 的逐点密度验证——「解析阈值 + 有限区间机器验证」的有限部分；
3. **拼接内核** `analyticInput_of_eventually`：渐近输入 + 有限验证 ⇒ 全称版
   `AnalyticDensityInput`，于是 `GRHPlusSBridge` 的全部条件主定理自动可用；
4. `densityHypEventually_of_analytic`：从渐近外部输入取出 δ 与渐近下界；
5. 渐近版条件主定理 `strongGoldbach_of_analyticEventually` / `isGoldbachSum_of_analyticEventually`
   / `goldbachCount_pos_of_analyticEventually` / `forwardInput_of_analyticEventually`（接回
   `ForwardInput n`）；
6. 与 ATG 刚性拼接 `gridRank_ge_of_analyticEventually_close` /
   `gridRank_ge_of_analyticEventually_modCongr`：贴近侧 / 同余侧渐近版格点秩下界。

**诚实边界**：本模块不证明 GRH、Hypothesis S 或任何数论下界，只把外部输入负担从「全称」
降到「渐近 + 有限验证」并拼回 ATG 链；`ForwardInput.bridge` 的算术输入仍是唯一无条件不可闭合的
外部阻塞。10 条声明全标准三公理、零 `sorry`。至此 goal 点名的「`densityHyp` 去条件化边界刻画」
（§6.61）与「条件链衔接 `goldbachCount` 渐近下界」（§6.61 + 本模块）两条增量均完整闭环。

## 七、附：外部文献速递与引用关系（2026-12-17）

引用规范：外部素材一律以**官方 GitHub 仓库、Discussion、arXiv/Zenodo 预印本与论文**为准；
本节不再引用本地文件路径（早期全文抽取副本仅供离线阅读，非引用依据）。

### 7.1 Pengbin Feng（USC）《Arithmetic Tensor Geometry and the Cost of Sharing Information》

arXiv:2612.21913v1（stat.AP，2026-12-14，142 页），OpenAI ATG 的独立综述/再推导。

**对本地链条的直接价值——§4.3（"A determinant measured in two ways"）**：作者用矩阵语言独立重证了我们 DivisibleRank→RankBound→DetUpper 整条链。设定 `B = Z + G = I_r − L`，`‖L‖_F ≤ ε√r`（0 ≤ ε < 1），Z 的元素 ∈ 2^{−b}ℤ（b = 分数位）、G 的元素 ∈ 2^qℤ（q = 低位不受扰），s = rank B、R = rank Z：

1. **核空间论证**：s ≥ (1−ε²)r > 0。
2. **行列式展开下界**：选中 s×s 子式 D，按每行取 Z 行或 G 行展开；取 k 行来自 Z 的项提出 2^{−bk}·2^{q(s−k)}，指数 q(s−k)−bk 在 k = R 处最小，故 **|D| ≥ 2^{q(s−R)−bR}**——与本地 `RankBound.abs_det_ge_pow_of_grid`（指数 q(s−R)−bR）逐字一致。
3. **投影上界**：P 为 B 行空间正交投影，`‖I_r − B‖²_F = (r−s) + ‖P−B‖²_F ≤ ε²r` ⇒ ‖P−B‖²_F ≤ ε²r − (r−s) ≤ ε²s ⇒ ‖B‖ ≤ (1+ε)√s ⇒ **|D| ≤ (1+ε)^s**——与本地 DetUpper AM–GM 链同结果（本地的 Frobenius/均值路径给同一上界；投影论证是获得 ε²s 精化的更短路径）。
4. **合并**：R ≥ s[q − log₂(1+ε)]/(q+b)——与本地 `rank_lower_bound_of_grid`（C/s = (1+ε)² 时）逐字一致；**精化形式 R/r ≥ (1−ε²)(q − log₂(1+ε))/(q+b)**（用 s ≥ (1−ε²)r）。

⇒ 本地形式化目标被独立文献确认；§4.3 的三个新增形式化靶**均已落地**：定量核空间步 `rank B ≥ (1−ε²)·r`（§6.19 `KernelBound.lean`）、投影分解恒等式 `‖I−B‖²_F = (r−s) + ‖P−B‖²_F`（§6.47 `FrobeniusProjection.lean`，2026-12-18 独立重证）与投影路径 det 上界 `|D| ≤ (1+ε)^s`（§6.48 `ProjectionDetUpper.lean`，2026-12-18 独立重证），三者可作为 ErrorTradeoff 的推广模块。

**§4.5 Theorem 4.1（two-error 渐近价格界，引 OpenAI [39] Thm 1.1/Cor 1.2）**：Y^⊗n = Zn + Gn + Ln，Zn ∈ 2^{−bn}ℤ、Gn ∈ 2^{qn}ℤ，b_n/q_n → 0 且相对误差 → 0 ⇒ liminf P(Zn)/n ≥ w(Y)（几何价格 = 半周长/平均宽度 × log₂ 字母表）。有限版（式 4.3）：α = log₂(1+3ε)、β = b/(b+q)，α+β < 1 时 (1−α−β)[w(Y) − P(Z)] ≤ (α+β)·diam(S)·log₂ D_Y + Δ(S)·log₂ 3。这是「分享信息的代价」框架的渐近引擎。

**§4.4 的警示**：三站点时三种 flattening 秩全为 d 但价格差无界（Y vs U 例，d = 4096 时代价差 ≥ 3.62）——**flattening 秩检验在 ≥3 站点会漏掉代价差**；本地哥德巴赫展平是 2 站点（行/列），flattening 秩路线在此不受影响。此适用边界已于 2026-12-18 形式化为 §6.50 `ThreeSiteBoundary.lean` 的最小反例（`flatten_rank_blind_to_price`：三 flattening 秩相等但支撑基数价格代理 4<5）。


### 7.2 Matthew Eltgroth《Dynamical Neglectons: A Taxonomy of Invisible Obstructions Across Mathematics》

Zenodo DOI [10.5281/zenodo.19140974](https://doi.org/10.5281/zenodo.19140974)（2026-03-20，72 页）。

- 纲领：以非半单张量范畴的 negligible ideal + Geer–Patureau-Mirand–Virelizier modified trace 形式化「从 almost all 到 all」的范畴型障碍；transfer-functor tower、wild-phase 判据 β₁ ≥ 2、自由度阈值 deff = 3（区分已解：三元哥德巴赫；未解：二元哥德巴赫、孪生素数）。
- **§5 Goldbach neglecton**（对本地最相关）：筛塔 Rm = (Z/ΠmZ)^×（Πm = 前 m 素数之积），转移算子 Pm(r) = (N−r) mod Πm——与本地展平/镜像结构同型（对合配对）。Theorem 5.1（engine-ghost coupling）：(i) 有限层平凡性 Eγ(ωm) = 0；(ii) 若模 Πm 的实特征无 Siegel 零（β > 1 − c/log q），则二元哥德巴赫对充分大 N 成立；(iii) 由 Deuring–Heilbronn 斥力，至多一个 Siegel 零，归约到 O(m) 个 Legendre 符号特征 L(s, (·/pᵢ))。
- **评估**：本质是对经典「例外零归约」的范畴语言重述（筛塔 + Dirichlet L + Siegel–Walfisz + Deuring–Heilbronn），自承 Riemann/Navier–Stokes 部分形式化、其余为类比；**未 Lean 验证，无可直接引用的新形式化引理**。对本地路线的价值是结构对照：其转移算子与本地 `flatten` 镜像对合同构，其「有限层平凡 + 逆极限衰减」二分与本地「精确展平相图刚性（§6.13）vs 格点近似自由度（§6.14）」二分在方法论上同构。

### 7.3 Goldbach-Proofs 协作生态坐标与本仓库引用关系（2026-12-17）

以下条目按「外部坐标 → 本仓库吸收点」整理；未标注吸收点的条目仅为进展追踪记录，
尚未进入形式化（开放前沿清单见 §6.23 相图总览）。

**核心协作仓库**

- [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)：
  协作主仓库（ProofMesh 任务板 + Goldbach CI）。已吸收：
  - **Discussion #11250**（yangliangzhuhu，ATG price 对 Goldbach 张量的精确夹逼
    `d_ab·log₂|P| ≤ H(T_P;x) ≤ (d_ac+d_bc)·log₂|P|`、1+2 下界、模 2 证书障碍、
    结果 A/D）→ 结果 A 代数核进 `CauchyPrice.lean`（素数 Cauchy 矩阵满秩 + ab-cut
    秩精确等式）、结果 D 实例进 `SharedLabel.lean`（支撑投影基数谱系 + `a_S = m/n²`
    排除 shared-label 对角积支撑必要条件）。
  - **CI 机制**（ci(merge-train) PR 序列，`goldbach-proof-ci[bot]` 逐 PR
    "verified proof(s)" 徽章）：本仓库 `scripts/audit.ps1` 的逐模块 `#print axioms`
    审计与其核验思路同源（见 AUDIT.md）。
- [OurGoldbachProofs/char2-twin-primes-goldbach](https://github.com/OurGoldbachProofs/char2-twin-primes-goldbach)：
  特征二有限域上的多项式孪生素数、强二元哥德巴赫及整数 Skolem 问题化归报告
  （2026-12-14，含独立复现 discussion）。追踪中，暂无直接吸收点。
- [429349613/fq-char2-superpoly-chowla](https://github.com/429349613/fq-char2-superpoly-chowla)：
  v1.0.0（118 个 Lean 4.36 模块）——固定有限域上的一致 moving-shift 孪生素数与
  强二元哥德巴赫；协作讨论在其 Issue #1（CappuChira 发起，平滑项圈 + 共享核验
  的奇特征延拓倡议）。追踪中，暂无直接吸收点。
- [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla)：
  二元 Corrádi–Kátai 猜想 Lean 形式化（2026-12-08，全整数版本独立构建 + 公理审计；
  依赖的 Dirichlet GRH 形式化仍在复核）。方法论参照（公理审计流程）。

**独立研究者仓库与声明**

- [Ruqing1963/6N-goldbach-autocorrelation](https://github.com/Ruqing1963/6N-goldbach-autocorrelation)：
  「HL 奇异级数主项的正性 ≠ 计数的正性」→ `SingularSeries.lean` 将其严格化为
  分离定理（有限奇异级数下界 + `goldbachCount 2 = 0` 并存）。
- goldbach-proofs Discussion：二次变/有限域工具分享（xu123456for，
  `L-goldbach-tgfqt-short` 等模块族）与 farey-centered divisor variance
  （mmjYumengJin）：进展追踪，暂无直接吸收点。

**基础设施**

- [zhu-chen/ProofMesh](https://github.com/zhu-chen/ProofMesh)（协作任务板，beta）、
  [Goldbach-Proofs/goldbach-proofs-cli](https://github.com/Goldbach-Proofs/goldbach-proofs-cli)（CLI）。
- 允许引用的外部形式化依赖：`ResearchSupport.GRH`（五条 Dirichlet GRH 定理，
  社区维护）——本仓库当前未使用（全部模块自含，无外部数学假设）。

---

## 八、附：环境与核对事实

- 工具链 `leanprover/lean4:v4.37.0`（正式版，commit `8ace68f`）；mathlib rev `0c200c9b54fe785fbaeea52be8f47c60245788bc`（见仓库 `lean-toolchain` / `lake-manifest.json`）。
- 哥德巴赫在 mathlib 中无形式化（仅 `NumberTheory/Fermat.lean:100` 提到 Fermat 数两两互素）。
- 文中所有 GitHub 仓库均为公开仓库，引用日期 2026-12-15。

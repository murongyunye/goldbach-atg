# 二元哥德巴赫：逐偶数输入核查

2026-12-19。令 G(N) 表示 N 是两个素数之和。下列一手来源中，**未找到无条件证明 `∀ N ≥ 4, Even N → G(N)` 的可用输入**。核查范围是论文原文、Lean 源码签名和下述算术反例；未重跑外部 Lean 构建或大规模验算。

## 条件定理的量词

[Huang–Li，v2，定理 1.1、推论 1、§3.4](https://arxiv.org/html/2005.03811v2)：固定某些 `0 < θ < 1`、`ε > 0`，假设 `EH(N^θ (log N)^(12+ε))` 与 `EHμ(N^(1−θ))` 同时成立，则 `∃ N₀, ∀ N ≥ N₀, Even N → G(N)`。两种估计都要求对每个 `A > 0` 有 `≪ N/(log N)^A` 的误差界；对模数求和、对截点和互素剩余类取最大值，**不是对目标 N 求平均**。第二种针对 `Λ(n)μ(N−n)`，不是普通 EH。借 Bombieri–Vinogradov，单独假设某个 `θ′ > 1/2` 的 `EHμ(N^θ′)` 也足够；等号不在该推论内。

推论证明取 `A = 2 + ε/2`，以正主项下界压过含隐常数的误差，未给数值 N₀。即使补齐假设，要与已发表的 [Oliveira e Silva–Herzog–Pardi 验算](https://doi.org/10.1090/S0025-5718-2013-02787-1) 直接拼接，还须证明尾段覆盖从 `4·10^18 + 2` 起的每个偶数，或另验空缺区间。

## GitHub 源码中输入与结论的方向

- [calr3，提交 2301f04，Statement.lean](https://github.com/calr3/ternary-goldbach/blob/2301f04/TernaryGoldbach/Statement.lean)：`BinaryGoldbachInput` 是 `BinaryGoldbachUpTo (4 * 10 ^ 18)` 的定义，含两端点，作为假设传入；`Statement` 对象是大于 5 的奇数与三个素数。
- [anser-software，Main.lean](https://github.com/anser-software/goldbach-numbers-in-short-intervals/blob/main/lean/GoldbachRH/Main.lean)：`goldbach_log_sq_main` 接受 RH、Schoenfeld 界的蕴含式、显式公式、有限验算、`Prop13T` 五项假设。结论是每个合格实数 x 的 `(x, x + log² x]` 内**存在某个** G(n)，没有指定 n 为给定偶数。

## 对无条件主张的反查

[Agama v9，引理 4.3、4.9 与定理 4.10](https://arxiv.org/html/1706.09803v9) 声称充分大偶数全部成立。取实部记为 z₁、z₂、w₁。定理取 `t=4`，引理 4.3 要求 `z₁ < w₁ < z₁+4`；引理 4.9 的渐近比较没有给出这个固定宽度。式 (4.7) 的 `358772` 只是短区间选素数的起点。

**对原文所选 z₂ 的反例族（本次推导）：** 取 `k=42j+4`，使 `3k−1=126j+11` 为素数；因 `gcd(126,11)=1`，[狄利克雷定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DirichletCharacter/PrimesInAP.html) 保证这样的 k 任意大。令 `n=4k`，则不超过 `3n/4` 的最大素数正是 `3k−1`，故原文选法给 `z₁=k+1`。开区间内唯一奇数 `k+3=7(6j+1)` 在 j 正时为合数。例：试除核验 `k=89884, n=359536, z₂=269651` 为对应取值，候选 `89887=7×12841`。这否定的是该选法满足夹逼前提的推断，不是 G(n+2)。

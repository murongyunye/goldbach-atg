/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.KernelBound
import GoldbachATG.RankBound
import GoldbachATG

/-!
# RefineBound — Feng §4.3 精化界的本地拼接

将 `KernelBound`（定量核空间步）与 `RankBound`（行列式下界 + AM–GM 上界）
拼接到两站误差模型上。Feng《Arithmetic Tensor Geometry and the Cost of
Sharing Information》(arXiv:2612.21913) §4.3 的模型：`B = Z + G`，`Z` 在
`2^{-b}` 格点、`G` 带 `2^q` 整除误差，核空间能量预算
`‖1 − B‖_F² ≤ ε²·r`。

本地拼接的三块：

1. **核空间步实例化** `rank_ge_of_two_error_budget`：能量预算直接变成
   `rank B ≥ (1 − ε²)·r`（`KernelBound.rank_sub_one_ge_of_energy` 在
   `L = 1 − B` 上的实例化）。
2. **log 界重排** `rank_ge_of_log_bound`：`RankBound.rank_lower_bound_of_grid`
   输出的 `2·q·s ≤ 2·(q+b)·R + s·log₂(C/s)` 重排为
   `R ≥ s·(q − log₂(C/s)/2)/(q+b)`（纯 ℝ 代数）。
3. **两界并陈** `two_sided_rank_lower_of_grid`：可逆格点近似同时满足
   分裂步秩下界与核空间秩下界。

诚实边界：Feng 的**乘积合并** `R/r ≥ (1−ε²)·(q − log₂(1+ε))/(q+b)` 需要
在 `B` 奇异时把行列式下界限制到 `rank B` 维非零子空间上（`s ↦ s'` 的
子空间行列式步）；该步尚待形式化，本模块给出两条链的可逆情形并陈，
作为合并的中间形态。
-/

open scoped Matrix

namespace GoldbachATG

/-! ## 1. 核空间步的两站实例化 -/

/-- **两站误差模型的核空间步**：若 `B` 与单位阵的 Frobenius 距离平方
`∑∑ (1 − B)² ≤ ε²·r`，则 `rank B ≥ (1 − ε²)·r`。

即 `KernelBound.rank_sub_one_ge_of_energy` 在 `L = 1 − B` 上的实例化：
能量预算 `C = ε²·r` 扮演 Feng §4.3 的投影分解预算。任何「接近单位阵」
的矩阵秩不会低于 `(1 − ε²)·r`——两站模型里这就是 `rank(Z + G) ≥
(1 − ε²)·r`。 -/
theorem rank_ge_of_two_error_budget {r : ℕ} (ε : ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (hE : ∑ i, ∑ j, ((1 : Matrix (Fin r) (Fin r) ℝ) - B) i j ^ 2
      ≤ ε ^ 2 * (Fintype.card (Fin r))) :
    ((1 - ε ^ 2) * (Fintype.card (Fin r) : ℝ)) ≤ (B.rank : ℝ) := by
  have h1 := rank_sub_one_ge_of_energy (1 - B) (ε ^ 2 * Fintype.card (Fin r)) hE
  have heq : (1 - (1 - B)) = B := by
    ext i j
    simp [Matrix.sub_apply, sub_sub_cancel]
  rw [heq] at h1
  rw [Fintype.card_fin] at h1 ⊢
  ring_nf
  linarith

/-! ## 2. log 界的重排 -/

/-- **log 界重排**：`2·q·s ≤ 2·(q+b)·R + s·L` 且 `q + b > 0` 蕴含
`s·(q − L/2)/(q+b) ≤ R`（纯 ℝ 代数，无格点内容）。
这是 `RankBound.rank_lower_bound_of_grid` 的显式 `R ≥` 形态。 -/
theorem rank_ge_of_log_bound (q b R s : ℕ) (L : ℝ) (hqb : 0 < q + b)
    (h : ((2 * q * s : ℕ) : ℝ) ≤ ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ) + (s : ℝ) * L) :
    (s : ℝ) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  have hqbR : (0 : ℝ) < ((q + b : ℕ) : ℝ) := Nat.cast_pos.mpr hqb
  -- 乘 2 化简分母里的 1/2：2·s·(q − L/2) = 2·q·s − s·L
  have h4 : (2 : ℝ) * ((q : ℝ) * (s : ℝ) - (s : ℝ) * L / 2)
      ≤ (2 : ℝ) * (((q : ℝ) + (b : ℝ)) * (R : ℝ)) := by
    push_cast at h
    ring_nf
    linarith
  -- 除以 2（反证 + linarith）
  have h5 : (q : ℝ) * (s : ℝ) - (s : ℝ) * L / 2
      ≤ ((q : ℝ) + (b : ℝ)) * (R : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h6 : (2 : ℝ) * (((q : ℝ) + (b : ℝ)) * (R : ℝ))
        < (2 : ℝ) * ((q : ℝ) * (s : ℝ) - (s : ℝ) * L / 2) :=
      calc (2 : ℝ) * (((q : ℝ) + (b : ℝ)) * (R : ℝ))
          = (((q : ℝ) + (b : ℝ)) * (R : ℝ)) * 2 := by ring
        _ < ((q : ℝ) * (s : ℝ) - (s : ℝ) * L / 2) * 2 :=
          mul_lt_mul_of_pos_right hcon (by norm_num : (0 : ℝ) < 2)
        _ = (2 : ℝ) * ((q : ℝ) * (s : ℝ) - (s : ℝ) * L / 2) := by ring
    linarith
  -- 除以正数 (q+b)
  calc (s : ℝ) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ)
      ≤ (((q : ℝ) + (b : ℝ)) * (R : ℝ)) / ((q + b : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (by ring_nf; linarith) (le_of_lt hqbR)
    _ = (R : ℝ) := by
        push_cast at hqbR ⊢
        rw [div_eq_iff hqbR.ne']
        ring

/-! ## 3. 两界并陈：Feng §4.3 精化界与投影上界的 ATG 拼接 -/

/-- **两界并陈（可逆格点情形）**：给定格点分解 `Zr = Z/2^b`、`Gr = 2^q·Ki`
（能量预算 `C`、行列式非零、指数预算 `hexpo`），同时得到
（i）割秩下界的 log 精化形式 `s·(q − L/2)/(q+b) ≤ R`（其中
`L = log₂(C/s)` 是 Feng (arXiv:2612.21913) §4.3 的组合增益项）；
（ii）两误差预算下的投影秩下界 `(1 − ε²)·r ≤ rank(Zr + Gr)`（KernelBound 实例化）。
两界独立：前者来自行列式的整除结构，后者来自能量分配。 -/
theorem two_sided_rank_lower_of_grid {s b q R : ℕ} (ε C : ℝ)
    (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ s) (hexpo : b * R ≤ q * (s - R))
    (hF : ∑ i, ∑ j, (Zr + Gr) i j ^ 2 ≤ C) (hC : 0 < C) (hs : 0 < s)
    (hE : ∑ i, ∑ j, ((1 : Matrix (Fin s) (Fin s) ℝ) - (Zr + Gr)) i j ^ 2
      ≤ ε ^ 2 * (Fintype.card (Fin s)))
    (hqb : 0 < q + b) :
    ((s : ℝ) * ((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ)
      ∧ ((1 - ε ^ 2) * (Fintype.card (Fin s) : ℝ)) ≤ ((Zr + Gr).rank : ℝ)) := by
  constructor
  · exact rank_ge_of_log_bound q b R s (Real.logb 2 (C / (s : ℝ))) hqb
      (rank_lower_bound_of_grid C Zi Ki Zr Gr hZ hG hrank hdet hRs hexpo hF hC hs)
  · exact rank_ge_of_two_error_budget ε (Zr + Gr) hE

/-! ## 4. 显式精化比 -/

/-- **精化比（Feng §4.3 显式形式）**：核空间下界 `(1−ε²)·r ≤ s` 与 log 重排界
`s·c/(q+b) ≤ R`（增益项 `c = q − L/2 ≥ 0`）合并为
`(1−ε²)·r·c/(q+b) ≤ R`，即
`R/r ≥ (1−ε²)·(q − log₂(1+ε))/(q+b)` 的本地形态
（AM–GM 给 `log₂(1+ε) ≤ L/2` 时取 `L = log₂(C/s)`）。
注意 `ε > 1` 时左端为负、界平凡成立——不需要 `ε ≤ 1` 假设。 -/
theorem refined_ratio_bound {s r b q R : ℕ} (ε L : ℝ)
    (hker : ((1 - ε ^ 2) * (Fintype.card (Fin r) : ℝ)) ≤ (s : ℝ))
    (hR : (s : ℝ) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ))
    (hpos : 0 ≤ (q : ℝ) - L / 2) (hqb : 0 < q + b) :
    (1 - ε ^ 2) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ)
      * (Fintype.card (Fin r) : ℝ) ≤ (R : ℝ) := by
  have hqbR : (0 : ℝ) < ((q + b : ℕ) : ℝ) := Nat.cast_pos.mpr hqb
  calc (1 - ε ^ 2) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ)
        * (Fintype.card (Fin r) : ℝ)
      = ((1 - ε ^ 2) * (Fintype.card (Fin r) : ℝ))
          * (((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ)) := by ring
    _ ≤ (s : ℝ) * (((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hker (div_nonneg hpos hqbR.le)
    _ = (s : ℝ) * ((q : ℝ) - L / 2) / ((q + b : ℕ) : ℝ) := by ring
    _ ≤ (R : ℝ) := hR

/-! ## 5. 精化比与展平秩的耦合 -/

/-- **格点分解下的精化比-展平秩耦合**：在 `RankBound` 场景（格点分解
`Zr = Zi/2^b`、`Gr = 2^q·Ki`、和可逆、能量预算 `C`、`b·R ≤ q·(s−R)`）下，
把 Feng 精化比直接落到展平秩上：只要增益项非负
（`log₂(C/s) ≤ 2·q`）且展平秩不超过维数（`goldbachCount n ≤ s`），则
`(1−ε²)·goldbachCount·(q − L/2)/(q+b) ≤ R`，其中 `L = log₂(C/s)`。
机制：`rank_lower_bound_of_grid` 给 `s·c/(q+b) ≤ R`；`ε² ≥ 0` 使
`(1−ε²)·goldbachCount ≤ goldbachCount ≤ s`；两者乘非负增益因子 `c/(q+b)` 串联。
`ε > 1` 时左端为负、界平凡——同样不需要 `ε ≤ 1`。 -/
theorem goldbachCount_refined_ratio (n s : ℕ) {b q R : ℕ} (ε C : ℝ)
    (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ s) (hexpo : b * R ≤ q * (s - R))
    (hF : ∑ i, ∑ j, (Zr + Gr) i j ^ 2 ≤ C) (hC : 0 < C) (hs : 0 < s)
    (hqb : 0 < q + b)
    (hL : Real.logb 2 (C / (s : ℝ)) ≤ 2 * (q : ℝ))
    (hgc : goldbachCount n ≤ s) :
    (1 - ε ^ 2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  have hqbR : (0 : ℝ) < ((q + b : ℕ) : ℝ) := Nat.cast_pos.mpr hqb
  have hL2 : Real.logb 2 (C / (s : ℝ)) / 2 ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hc : 0 ≤ (q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2 := by linarith
  have hgcR : (0 : ℝ) ≤ (goldbachCount n : ℝ) := Nat.cast_nonneg _
  have hker : ((1 - ε ^ 2) * (goldbachCount n : ℝ)) ≤ (s : ℝ) := by
    have h2 : (0 : ℝ) ≤ ε ^ 2 * (goldbachCount n : ℝ) :=
      mul_nonneg (sq_nonneg ε) hgcR
    have h3 : (1 - ε ^ 2) * (goldbachCount n : ℝ)
        = (goldbachCount n : ℝ) - ε ^ 2 * (goldbachCount n : ℝ) := by ring
    rw [h3]
    have h4 : (goldbachCount n : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hgc
    linarith
  calc (1 - ε ^ 2) * (goldbachCount n : ℝ)
        * ((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ)
      = ((1 - ε ^ 2) * (goldbachCount n : ℝ))
          * (((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ)) := by ring
    _ ≤ (s : ℝ) * (((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hker (div_nonneg hc hqbR.le)
    _ = (s : ℝ) * ((q : ℝ) - Real.logb 2 (C / (s : ℝ)) / 2) / ((q + b : ℕ) : ℝ) := by ring
    _ ≤ (R : ℝ) :=
      rank_ge_of_log_bound q b R s (Real.logb 2 (C / (s : ℝ))) hqb
        (rank_lower_bound_of_grid C Zi Ki Zr Gr hZ hG hrank hdet hRs hexpo hF hC hs)

/-- 展平秩不超过维数：`goldbachCount n ≤ n + 1`。这是
`goldbachCount_refined_ratio` 在 `s = n + 1`（展平的自然维数）时
`hgc` 的无条件实例。 -/
theorem goldbachCount_le_card_succ (n : ℕ) : goldbachCount n ≤ n + 1 := by
  unfold goldbachCount
  have h := List.length_filter_le
    (fun p => decide (Nat.Prime p ∧ Nat.Prime (n - p) ∧ p ≤ n)) (List.range (n + 1))
  rw [List.length_range] at h
  exact h

/-- **精化比-展平秩耦合，自然维数实例**：`s = n + 1`（展平的行数）时
`goldbachCount_refined_ratio` 的 `hgc` 侧自动满足——只余增益非负与
RankBound 场景前提。 -/
theorem goldbachCount_refined_ratio_nat {n b q R : ℕ} (ε C : ℝ)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ n + 1) (hexpo : b * R ≤ q * ((n + 1) - R))
    (hF : ∑ i, ∑ j, (Zr + Gr) i j ^ 2 ≤ C) (hC : 0 < C)
    (hqb : 0 < q + b)
    (hL : Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) ≤ 2 * (q : ℝ)) :
    (1 - ε ^ 2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) / 2)
      / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  exact goldbachCount_refined_ratio n (n + 1) ε C Zi Ki Zr Gr hZ hG hrank hdet
    hRs hexpo hF hC (by simp) hqb hL (goldbachCount_le_card_succ n)

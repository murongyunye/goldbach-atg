/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 相图综合（PhaseMap）

把既有四条刚性链（ErrorTradeoff 的误差预算/纯格点刚性、GranularRigidity 的
粒度吸附刚性、ModRigidity 的模同余刚性）与 RefineBound 的精化界拼接到同一张
**相图**上：格点分解场景 `L = Zi/2^b + 2^q·Ki` 中，按场景前提落入不同相区，
各相区独立给出 `goldbachCount n` 的上/下界。

主结果：

* `grid_decomp_rat_of_real`：分解恒等式的系数层桥接——ℝ 层恒等式蕴含 ℚ 层
  恒等式（经 ℤ 层枢纽 `2^b·L = Zi + 2^{b+q}·Ki`）。相图两条主链使用不同
  系数层（GranularRigidity/ErrorTradeoff 用 ℝ 层、ModRigidity 用 ℚ 层），
  本引理统一分解前提。
* `goldbachCount_joint_bounds`（相图综合主定理）：同一分解 + 同一贴近假设
  同时给出吸附刚性下界 `goldbachCount n ≤ R`（无条件形态）与误差预算
  `goldbachCount n ≤ R + K`（较松形态，展示误差部分 K 的角色）。
* `goldbachCount_phase_partition`（相图分区）：纯格点相（`Ki = 0` 且吸附，
  无需 `q ≥ 1`）、同余相（模 `2^q` 同余，无需吸附）、一般吸附相
  （吸附 + `q ≥ 1`）三分支分别由纯格点刚性、模同余刚性、吸附刚性承接，
  各自蕴含 `goldbachCount n ≤ R`。
* `goldbachCount_refined_and_budget`（精化界 × 预算联合）：RankBound 场景
  （`s = n+1` 统一维数、能量预算 `C`、`b·R ≤ q·(s−R)`、增益非负）下，
  Feng 精化比 `(1−ε²)·r·(q−L/2)/(q+b) ≤ R` 与吸附刚性 `r ≤ R` 并陈。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.RefineBound
import GoldbachATG.ErrorTradeoff
import GoldbachATG.GranularRigidity
import GoldbachATG.ModRigidity

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 0. 分解恒等式的系数层桥接 -/

/-- **格点分解恒等式的 ℚ 层形式**：ℝ 层分解恒等式 `L = Zi/2^b + 2^q·Ki`
蕴含 ℚ 层恒等式。证明：两端同乘 `2^b` 得 ℤ 层恒等式
`2^b·L = Zi + 2^b·2^q·Ki`（ℝ 中由 `mul_div_cancel₀` 消去分母，再经
`Int.cast_injective` 落回 ℤ），ℤ 恒等式投入 ℚ 后用 `2^b ≠ 0` 消去除法。
相图两条主链（ℝ 层的 GranularRigidity/ErrorTradeoff 与 ℚ 层的 ModRigidity）
的分解前提由本引理统一。 -/
theorem grid_decomp_rat_of_real {n b q : ℕ}
    {L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hA : ∀ i j, (L i j : ℝ) = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ)
      + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ)) :
    ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ) := by
  intro i j
  -- ℝ 层：两端同乘 2^b
  have h2 : ((2 ^ b : ℕ) : ℝ) * ((L i j : ℤ) : ℝ)
      = ((Zi i j : ℤ) : ℝ)
        + ((2 ^ b : ℕ) : ℝ) * (((2 ^ q : ℕ) : ℝ) * ((Ki i j : ℤ) : ℝ)) := by
    rw [hA i j, mul_add, mul_div_cancel₀ _ (by positivity : ((2 ^ b : ℕ) : ℝ) ≠ 0)]
  -- ℤ 层枢纽
  have hint : ((2 ^ b : ℕ) : ℤ) * L i j
      = Zi i j + ((2 ^ b : ℕ) : ℤ) * (((2 ^ q : ℕ) : ℤ) * Ki i j) := by
    refine Int.cast_injective (α := ℝ) ?_
    rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul]
    exact h2
  -- ℤ 恒等式投入 ℚ
  have hcast : ((2 ^ b : ℕ) : ℚ) * ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ)
        + ((2 ^ b : ℕ) : ℚ) * (((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ)) := by
    have h3 := congrArg (fun z : ℤ => (z : ℚ)) hint
    rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul] at h3
    exact h3
  -- ℚ 层：乘 2^b 消去分母
  have hq0 : ((2 ^ b : ℕ) : ℚ) ≠ 0 := by positivity
  have hrhs : ((2 ^ b : ℕ) : ℚ) * (((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
      + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
      = ((Zi i j : ℤ) : ℚ)
        + ((2 ^ b : ℕ) : ℚ) * (((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ)) := by
    rw [mul_add, mul_div_cancel₀ _ hq0]
  rw [← hrhs] at hcast
  exact mul_left_cancel₀ hq0 hcast

/-! ## 1. 相图综合主定理：双界并陈 -/

/-- **相图综合主定理（双界并陈）**：格点分解 `L = Zi/2^b + 2^q·Ki`（`q ≥ 1`）
且 `L` 贴近展平（平方距离和 < 1）时，同时得到：
(i) 吸附刚性 `goldbachCount n ≤ R`（GranularRigidity 的无条件形态——吸附
本身就钉死全秩，不需要能量/秩/指数前提）；
(ii) 误差预算 `goldbachCount n ≤ R + K`（ErrorTradeoff 的较松形态——保留
K 的显式角色：展平的秩由格点部分与误差部分共同承担）。
两支使用同一分解恒等式与同一贴近假设；秩前提并列给出两层系数形态：
(i) 用 ℚ 层 `rank Zi ≤ R`，(ii) 用 ℝ 层 `rank Zi ≤ R`、`rank Ki ≤ K`。 -/
theorem goldbachCount_joint_bounds (n : ℕ) {b q R K : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ)
      + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hrankZ : Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ R)
    (hrankK : Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ K) :
    goldbachCount n ≤ R ∧ goldbachCount n ≤ R + K := by
  constructor
  · exact goldbachCount_le_grid_rank_of_close n hq L Zi Ki hA hclose hrank
  · exact goldbachCount_error_tradeoff (b := b) (q := q) n Zi Ki
      (L.map (fun z => (z : ℝ)))
      (fun i j => by simp only [Matrix.map_apply]; exact hA i j)
      hrankZ hrankK
      (by simp only [Matrix.map_apply]; exact hclose)

/-! ## 2. 相图分区：三刚性三分支 -/

/-- **相图分区**：格点分解场景下三种刚性覆盖三个相区，各自蕴含
`goldbachCount n ≤ R`：
1. **纯格点相**（`Ki = 0` 且吸附）：纯格点刚性
   （ErrorTradeoff——不需要 `q ≥ 1`）；
2. **同余相**（素数行子块模 `2^q` 同余于展平，`q ≥ 1`）：模同余刚性
   （ModRigidity——不需要吸附）；
3. **一般吸附相**（吸附 + `q ≥ 1`）：粒度吸附刚性（GranularRigidity）。
分支 2 的分解前提由 `grid_decomp_rat_of_real` 从 ℝ 层桥接到 ℚ 层。 -/
theorem goldbachCount_phase_partition (n : ℕ) {b q R : ℕ}
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ)
      + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hrankZ : Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ R)
    (hphase : (Ki = 0 ∧ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
      ∨ ((0 < q) ∧ ∀ i j : PIdx n,
          (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
      ∨ ((0 < q) ∧ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)) :
    goldbachCount n ≤ R := by
  rcases hphase with ⟨hKi, hclose⟩ | ⟨hq, hcong⟩ | ⟨hq, hclose⟩
  · -- 纯格点相：Ki = 0，吸附即可（无需 q ≥ 1）
    subst hKi
    refine goldbachCount_rank_ge_of_pure_grid (b := b) (q := q) n Zi
      (L.map (fun z => (z : ℝ))) ?_ hrankZ ?_
    · intro i j
      have h1 := hA i j
      simp only [Matrix.map_apply, Matrix.zero_apply, Int.cast_zero, mul_zero,
        add_zero] at h1 ⊢
      exact h1
    · simp only [Matrix.map_apply]
      exact hclose
  · -- 同余相：模同余刚性，无需吸附
    exact goldbachCount_le_grid_rank_of_modCongr n hq L Zi Ki
      (grid_decomp_rat_of_real hA) hcong hrank
  · -- 一般吸附相：吸附刚性
    exact goldbachCount_le_grid_rank_of_close n hq L Zi Ki hA hclose hrank

/-! ## 3. 精化界 × 预算联合 -/

/-- **精化界 × 预算联合**：在 RankBound 场景（格点分解 `Zr = Zi/2^b`、
`Gr = 2^q·Ki`、和可逆、能量预算 `C`、`b·R ≤ q·(s−R)`、增益非负
`log₂(C/s) ≤ 2q`，维数取 `s = n + 1` 与展平的自然维数统一）下，同时：
(i) Feng 精化比落到展平秩：`(1−ε²)·r·(q−L/2)/(q+b) ≤ R`（RefineBound 的
`goldbachCount_refined_ratio_nat`）；(ii) 吸附刚性 `goldbachCount n ≤ R`
（GranularRigidity，需要 `q ≥ 1` 与贴近假设）。两界来自互补机制：前者
行列式整除结构 + AM–GM，后者格点吸附。 -/
theorem goldbachCount_refined_and_budget (n : ℕ) {b q R : ℕ} (hq : 0 < q)
    (ε C : ℝ)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, (L i j : ℝ) = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ)
      + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ n + 1) (hexpo : b * R ≤ q * ((n + 1) - R))
    (hF : ∑ i, ∑ j, (Zr + Gr) i j ^ 2 ≤ C) (hC : 0 < C)
    (hqb : 0 < q + b)
    (hL : Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) ≤ 2 * (q : ℝ)) :
    ((1 - ε ^ 2) * (goldbachCount n : ℝ)
        * ((q : ℝ) - Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) / 2)
        / ((q + b : ℕ) : ℝ) ≤ (R : ℝ))
    ∧ goldbachCount n ≤ R := by
  constructor
  · exact goldbachCount_refined_ratio_nat ε C Zi Ki Zr Gr hZ hG hrank hdet
      hRs hexpo hF hC hqb hL
  · exact goldbachCount_le_grid_rank_of_close n hq L Zi Ki hA hclose hrank

end GoldbachATG

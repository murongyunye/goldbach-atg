/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# GoldbachATG.ThreeSiteBoundary

Feng《Arithmetic Tensor Geometry and the Cost of Sharing Information》§4.4 的三站点反例警示：
当站点数至少为三时，三个 site-vs-rest flattening 的秩相同并不决定张量的价格代理量。
本文件给出一个 `Fin 2 × Fin 2 × Fin 2` 上的最小有理张量对 `tensorY` 与 `tensorU`：
三个 flattening 秩都等于二，但支撑基数分别为四与五。

本地 Goldbach 展平只有行/列两个站点，故这条边界不属于本地主线；它只标记 ATG
价格理论在 ≥3 站点时不能只看 pairwise flattening 秩。
-/

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-- 三站点张量在 `A | (B,C)` 方向上的展平矩阵。 -/
def flatten_ab (T : Fin 2 → Fin 2 → Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℚ :=
  fun a bc => T a bc.1 bc.2

/-- 三站点张量在 `B | (A,C)` 方向上的展平矩阵。 -/
def flatten_ac (T : Fin 2 → Fin 2 → Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℚ :=
  fun b ac => T ac.1 b ac.2

/-- 三站点张量在 `C | (A,B)` 方向上的展平矩阵。 -/
def flatten_bc (T : Fin 2 → Fin 2 → Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℚ :=
  fun c ab => T ab.1 ab.2 c

/-- 用于抽取二阶非奇异子矩阵的两列 `(0,0)` 与 `(0,1)`。 -/
def firstTwoCols : Fin 2 → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (0, 1)

/-- Feng §4.4 三站点例中的偶校验张量 `Y`：四个非零项。 -/
def tensorY : Fin 2 → Fin 2 → Fin 2 → ℚ
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | _, _, _ => 0

/-- Feng §4.4 三站点例中的扰动张量 `U`：在 `Y` 上增加一个非零项。 -/
def tensorU : Fin 2 → Fin 2 → Fin 2 → ℚ
  | 0, 0, 0 => 1
  | 0, 0, 1 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | _, _, _ => 0

/-- 离散价格代理量：张量支撑基数。它单调反映 Feng §4.4 中几何/熵价格的支撑代价。 -/
def priceProxy (T : Fin 2 → Fin 2 → Fin 2 → ℚ) : ℕ :=
  (Finset.univ.filter (fun i : Fin 2 × Fin 2 × Fin 2 =>
    T i.1 i.2.1 i.2.2 ≠ 0)).card

/-- 行数为二且含二阶非奇异子矩阵时，三站点展平秩恰为二。 -/
lemma rank_eq_two_of_det_ne_zero (M : Matrix (Fin 2) (Fin 2 × Fin 2) ℚ)
    (hdet : (M.submatrix (fun i : Fin 2 => i) firstTwoCols).det ≠ 0) :
    Matrix.rank M = 2 := by
  apply le_antisymm
  · simpa using (Matrix.rank_le_card_height M)
  · have hsub : Matrix.rank (M.submatrix (fun i : Fin 2 => i) firstTwoCols) = 2 := by
      rw [Matrix.rank_of_det_ne_zero hdet]
      simp
    have hle : Matrix.rank (M.submatrix (fun i : Fin 2 => i) firstTwoCols) ≤ Matrix.rank M :=
      Matrix.rank_submatrix_le_of_finite_width M (fun i : Fin 2 => i) firstTwoCols
    simpa [hsub] using hle

lemma tensorY_flatten_ab_rank : Matrix.rank (flatten_ab tensorY) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_ab, firstTwoCols, tensorY]

lemma tensorU_flatten_ab_rank : Matrix.rank (flatten_ab tensorU) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_ab, firstTwoCols, tensorU]

lemma tensorY_flatten_ac_rank : Matrix.rank (flatten_ac tensorY) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_ac, firstTwoCols, tensorY]

lemma tensorU_flatten_ac_rank : Matrix.rank (flatten_ac tensorU) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_ac, firstTwoCols, tensorU]

lemma tensorY_flatten_bc_rank : Matrix.rank (flatten_bc tensorY) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_bc, firstTwoCols, tensorY]

lemma tensorU_flatten_bc_rank : Matrix.rank (flatten_bc tensorU) = 2 := by
  apply rank_eq_two_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [flatten_bc, firstTwoCols, tensorU]

lemma tensorY_price_proxy : priceProxy tensorY = 4 := by
  decide

lemma tensorU_price_proxy : priceProxy tensorU = 5 := by
  decide

/-- 三个 site-vs-rest flattening 秩逐项相同。 -/
theorem three_site_flatten_ranks_equal :
    Matrix.rank (flatten_ab tensorY) = Matrix.rank (flatten_ab tensorU) ∧
    Matrix.rank (flatten_ac tensorY) = Matrix.rank (flatten_ac tensorU) ∧
    Matrix.rank (flatten_bc tensorY) = Matrix.rank (flatten_bc tensorU) := by
  rw [tensorY_flatten_ab_rank, tensorU_flatten_ab_rank,
    tensorY_flatten_ac_rank, tensorU_flatten_ac_rank,
    tensorY_flatten_bc_rank, tensorU_flatten_bc_rank]
  norm_num

/-- 离散价格代理量严格不同：`U` 比 `Y` 多一个支撑点。 -/
theorem three_site_price_proxy_diff : priceProxy tensorY < priceProxy tensorU := by
  rw [tensorY_price_proxy, tensorU_price_proxy]
  norm_num

/-- ATG 三站点适用边界：三个 flattening 秩相等仍可能漏掉价格差。 -/
theorem flatten_rank_blind_to_price :
    Matrix.rank (flatten_ab tensorY) = Matrix.rank (flatten_ab tensorU) ∧
    Matrix.rank (flatten_ac tensorY) = Matrix.rank (flatten_ac tensorU) ∧
    Matrix.rank (flatten_bc tensorY) = Matrix.rank (flatten_bc tensorU) ∧
    priceProxy tensorY < priceProxy tensorU := by
  exact ⟨three_site_flatten_ranks_equal.1,
    three_site_flatten_ranks_equal.2.1,
    three_site_flatten_ranks_equal.2.2,
    three_site_price_proxy_diff⟩

end GoldbachATG

/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 误差预算定理：核空间步骤与秩次可加性的合流

把格点分解 `A = Zi/2^b + 2^q·Ki` 与「`A` 贴近展平」（核空间步骤
`goldbachCount_le_rank_of_close`）合流：秩的次可加性给出
`goldbachCount n ≤ rank Zi + rank Ki`，即**误差预算不等式**
`r ≤ R + K`——展平的秩既不能由格点部分单独承担（`Ki = 0` 时
`R ≥ r`，纯格点刚性），也不能由误差部分单独承担。

主结果：
* `rank_smul_le`：标量倍不增秩（任意标量，经对角矩阵右乘）；
* `rank_add_le'`：矩阵加法的秩次可加性（行空间路线）；
* `goldbachCount_error_tradeoff`：贴近展平 + 格点分解 ⇒ `goldbachCount n ≤ R + K`；
* `goldbachCount_rank_ge_of_pure_grid`：`Ki = 0`（纯格点，无乘性误差）时
  `goldbachCount n ≤ R` —— 误差为零的格点近似必须保留全部展平秩。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.RobustCutRank

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 秩的基本不等式 -/

/-- 标量倍不增秩：对任意标量 `c`，`(c • M).rank ≤ M.rank`。证明：`c • M` 是
标量对角矩阵左乘 `M`，用 `rank_mul_le_right`。不需要 `c ≠ 0`。 -/
theorem rank_smul_le {s : Type*} [Fintype s] [DecidableEq s] {α : Type*} [Field α]
    (c : α) (M : Matrix s s α) :
    (c • M).rank ≤ M.rank := by
  have h : (c • M) = (Matrix.diagonal (fun _ => c)) * M := by
    funext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

/-- 矩阵加法的秩次可加性：`(M + N).rank ≤ M.rank + N.rank`。证明：`M + N` 的行
是两矩阵行之和，行空间含于两个行空间之并（sup），再用维数的次可加性
（`Submodule.finrank_add_le_finrank_add_finrank`）。 -/
theorem rank_add_le' {s : Type*} [Fintype s] {α : Type*} [Field α]
    (M N : Matrix s s α) :
    (M + N).rank ≤ M.rank + N.rank := by
  have hsub : Set.range (fun i => (M + N).row i) ⊆
      ((Submodule.span α (Set.range M.row)) ⊔ (Submodule.span α (Set.range N.row)) :
        Submodule α (s → α)) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    have h1 : M.row i ∈ (Submodule.span α (Set.range M.row) : Submodule α (s → α)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h2 : N.row i ∈ (Submodule.span α (Set.range N.row) : Submodule α (s → α)) :=
      Submodule.subset_span ⟨i, rfl⟩
    show (M.row i + N.row i) ∈ ((Submodule.span α (Set.range M.row)) ⊔
      (Submodule.span α (Set.range N.row)) : Submodule α (s → α))
    exact Submodule.add_mem_sup h1 h2
  have hle : Submodule.span α (Set.range (fun i => (M + N).row i)) ≤
      (Submodule.span α (Set.range M.row)) ⊔ (Submodule.span α (Set.range N.row)) :=
    Submodule.span_le.mpr hsub
  calc Matrix.rank (M + N)
      = Module.finrank α ↥(Submodule.span α (Set.range (fun i => (M + N).row i))) :=
        (Matrix.finrank_span_range_row _).symm
    _ ≤ Module.finrank α ↥((Submodule.span α (Set.range M.row)) ⊔
        (Submodule.span α (Set.range N.row))) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank α ↥(Submodule.span α (Set.range M.row)) +
        Module.finrank α ↥(Submodule.span α (Set.range N.row)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = Matrix.rank M + Matrix.rank N := by
        rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row]

/-! ## 2. 误差预算定理 -/

/-- **误差预算定理**：若 `A` 与 `goldbachFlatten n` 的平方 Frobenius 距离小于 1
（核空间步骤的前提），且 `A` 有格点分解 `A i j = (Zi i j)/2^b + 2^q·(Ki i j)`，
格点部分与误差部分的秩分别不超过 `R` 与 `K`，则
**`goldbachCount n ≤ R + K`**——展平的秩被两部分共同承担，任何一方单独都
不足以承载。 -/
theorem goldbachCount_error_tradeoff (n : ℕ) {b q R K : ℕ}
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrankZ : Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ R)
    (hrankK : Matrix.rank (Ki.map (fun z => (z : ℝ))) ≤ K)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1) :
    goldbachCount n ≤ R + K := by
  have hAeq : A = (1 / ((2 ^ b : ℕ) : ℝ)) • (Zi.map (fun z => (z : ℝ))) +
      ((2 ^ q : ℕ) : ℝ) • (Ki.map (fun z => (z : ℝ))) := by
    funext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [hA i j]
    ring
  calc goldbachCount n ≤ Matrix.rank A := goldbachCount_le_rank_of_close A hclose
    _ = Matrix.rank ((1 / ((2 ^ b : ℕ) : ℝ)) • (Zi.map (fun z => (z : ℝ))) +
        ((2 ^ q : ℕ) : ℝ) • (Ki.map (fun z => (z : ℝ)))) := by rw [hAeq]
    _ ≤ Matrix.rank ((1 / ((2 ^ b : ℕ) : ℝ)) • (Zi.map (fun z => (z : ℝ)))) +
        Matrix.rank (((2 ^ q : ℕ) : ℝ) • (Ki.map (fun z => (z : ℝ)))) :=
        rank_add_le' _ _
    _ ≤ Matrix.rank (Zi.map (fun z => (z : ℝ))) + Matrix.rank (Ki.map (fun z => (z : ℝ))) :=
        Nat.add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
    _ ≤ R + K := Nat.add_le_add hrankZ hrankK

/-- **纯格点刚性**：`Ki = 0`（无乘性误差，`A` 纯为格点 `Zi/2^b` 加平凡 `2^q` 项）
时，贴近展平迫使 `R ≥ goldbachCount n`——格点部分必须独自保留展平的全部秩。
这是「精确展平相图」（`DivisibleRank`）在允许格点分母 `2^b` 后的推广：近似不
降低秩的必要量。 -/
theorem goldbachCount_rank_ge_of_pure_grid (n : ℕ) {b q R : ℕ}
    (Zi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) +
      ((2 ^ q : ℕ) : ℝ) * (((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j : ℤ) : ℝ))
    (hrankZ : Matrix.rank (Zi.map (fun z => (z : ℝ))) ≤ R)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1) :
    goldbachCount n ≤ R := by
  have hK : Matrix.rank (((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)).map
      (fun z => (z : ℝ))) ≤ 0 := by
    have h0 : ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)).map
      (fun z => (z : ℝ)) = 0 := by
      ext i j
      simp
    rw [h0]
    exact le_of_eq Matrix.rank_zero
  have h := goldbachCount_error_tradeoff (K := 0) n Zi 0 A hA hrankZ hK hclose
  simpa using h

end GoldbachATG

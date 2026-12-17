/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# Goldbach 紧预算链接（TightBudgetLink）

本模块把 `BudgetTightGeneral` 的逐点取等实例接到 `ForwardReduction` 的前向归约接口，
并补充误差秩正性与纯格端点的真实秩等式。

新增内容分三层：

* 秩线性代数补充：非零标量倍不改秩；非零矩阵实化后秩为正；
  整数矩阵非零 ⇒ 实化秩为正；
* 误差可分性：在 `q ≥ 1` 的误差预算假设下，`Ki ≠ 0` 迫使预算参数 `K ≥ 1`；
* 紧预算链接：`BudgetTightGeneral` 的纯格端点 `T = ∅` 满足
  `rank genZi = goldbachCount`、`rank genKi = 0`，给出真实秩取等
  `goldbachCount n = rank Zi + rank Ki`；再把该结构打包成
  `ForwardInput n`，经既有桥复原 `IsGoldbachSum n`。

`TightBudgetInput n` 是显式的格点/误差分解存在性条件，含分解式、贴近性、
预算参数与取等正性；它不是外部解析输入，而是 `ForwardReduction` 接口的
结构化链接点。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.BudgetTightGeneral
import GoldbachATG.ForwardReduction
import Mathlib.Tactic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 秩的线性代数补充 -/

/-- 非零标量倍不改变矩阵秩。正向由 `rank_smul_le` 给出，反向用同一引理作用于
逆标量并改写 `c⁻¹ • (c • M) = M`。 -/
theorem tight_rank_smul_eq_of_ne_zero {s : Type*} [Fintype s] [DecidableEq s]
    {α : Type*} [Field α] {c : α} (hc : c ≠ 0) (M : Matrix s s α) :
    Matrix.rank (c • M) = Matrix.rank M := by
  apply le_antisymm
  · exact rank_smul_le c M
  · have hM : M = c⁻¹ • (c • M) := by
      funext i j
      simp [smul_eq_mul, hc]
    calc
      Matrix.rank M = Matrix.rank (c⁻¹ • (c • M)) := congrArg Matrix.rank hM
      _ ≤ Matrix.rank (c • M) := rank_smul_le c⁻¹ (c • M)

/-- 域上非零矩阵秩为正：取一个非零行，它属于行张成子空间，故该子空间非底，
其有限维数非零；再用 `Matrix.finrank_span_range_row` 翻译为矩阵秩。 -/
theorem tight_matrix_rank_pos_of_ne_zero {s t : Type*} [Fintype s] [Fintype t]
    {α : Type*} [Field α] (M : Matrix s t α) (hM : M ≠ 0) :
    0 < Matrix.rank M := by
  classical
  have hex : ∃ i : s, M.row i ≠ 0 := by
    by_contra h
    apply hM
    ext i j
    have hi : M.row i = 0 := by
      by_contra hrow
      exact h ⟨i, hrow⟩
    simpa using congrFun hi j
  obtain ⟨i, hi⟩ := hex
  let W : Submodule α (t → α) := Submodule.span α (Set.range M.row)
  have hmem : M.row i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hzero : M.row i = 0 := by
      have : M.row i ∈ (⊥ : Submodule α (t → α)) := by
        simpa [W, hbot] using hmem
      simpa using this
    exact hi hzero
  have hfin_ne : Module.finrank α W ≠ 0 := by
    intro hfin
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hfin
    exact hWne hbot
  have hfin_pos : 0 < Module.finrank α W := Nat.pos_of_ne_zero hfin_ne
  simpa [W, Matrix.finrank_span_range_row] using hfin_pos

/-- 整数矩阵非零 ⇒ 其实化矩阵非零（整数到实数的嵌入单射），从而实化秩为正。 -/
theorem tight_rank_pos_of_int_matrix_ne_zero {s t : Type*} [Fintype s] [Fintype t]
    (M : Matrix s t ℤ) (hM : M ≠ 0) :
    0 < Matrix.rank (M.map (fun z : ℤ => (z : ℝ))) := by
  have hmap : M.map (fun z : ℤ => (z : ℝ)) ≠ 0 := by
    intro hzero
    apply hM
    exact (Matrix.map_injective (f := fun z : ℤ => (z : ℝ)) Int.cast_injective) (by
      simpa using hzero)
  exact tight_matrix_rank_pos_of_ne_zero (M.map (fun z : ℤ => (z : ℝ))) hmap

/-! ## 2. 误差预算的秩正性 -/

/-- **误差可分性**：在 `q ≥ 1` 的误差预算假设组中，若误差矩阵 `Ki` 非零，
则其秩预算参数满足 `1 ≤ K`。这里只使用 `Ki` 非零与 `rank Ki ≤ K`；
分解式、贴近性和格点预算作为接口假设一并保留。 -/
theorem tight_one_le_budgetK_of_nonzero_error (n : ℕ) {b q R K : ℕ} (_hq : 1 ≤ q)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (_hA : ∀ i j,
      A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (_hrankZ : Matrix.rank (Zi.map (fun z : ℤ => (z : ℝ))) ≤ R)
    (hrankK : Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) ≤ K)
    (_hclose : ∑ p : Fin (n + 1), ∑ q' : Fin (n + 1),
      (A p q' - goldbachFlatten n p q') ^ 2 < 1)
    (hKi : Ki ≠ 0) : 1 ≤ K := by
  have hrpos : 0 < Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) :=
    tight_rank_pos_of_int_matrix_ne_zero Ki hKi
  omega

/-! ## 3. `BudgetTightGeneral` 纯格端点的真实秩等式 -/

/-- `flattenInt n` 的实化秩等于 `goldbachCount n`。下界来自贴近核空间步骤，
上界来自实化行的支撑仍限于 `goldbachRowSet n`。 -/
theorem tight_rank_flattenInt_real_eq (n : ℕ) :
    Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℝ))) = goldbachCount n := by
  apply le_antisymm
  · rw [← goldbachRowSet_card_eq_goldbachCount n]
    refine Matrix.rank_le_card_of_support_subset _ (goldbachRowSet n) ?_
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hpS
    have hnotcond : ¬ (Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ))) := by
      have hpSset : p ∉ (goldbachRowSet n : Set (Fin (n + 1))) := by
        simpa using hpS
      simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_coe] using hpSset
    have hrow0 : (goldbachFlatten n).row p = 0 :=
      (goldbachFlatten_row_eq_zero_iff p).mpr hnotcond
    have hrow0' : ((flattenInt n).map (fun z : ℤ => (z : ℝ))) p = 0 := by
      funext q
      rw [Matrix.map_apply, flattenInt_cast]
      exact congrFun hrow0 q
    exact hp hrow0'
  · have hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (((flattenInt n).map (fun z : ℤ => (z : ℝ))) p q - goldbachFlatten n p q) ^ 2 < 1 := by
      have hzero : ∀ p q : Fin (n + 1),
          ((flattenInt n p q : ℤ) : ℝ) - goldbachFlatten n p q = 0 := by
        intro p q
        rw [flattenInt_cast]
        ring
      simp [Matrix.map_apply, hzero]
    exact goldbachCount_le_rank_of_close ((flattenInt n).map (fun z : ℤ => (z : ℝ))) hclose

/-- 纯格端点 `T = ∅` 的分解式：由 `genA`、`genZi`、`genKi` 的定义逐项成立。 -/
theorem tight_pure_grid_decomp (n : ℕ) :
    ∀ i j : Fin (n + 1),
      genA n ∅ i j =
        (genZi n ∅ i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
          ((2 ^ 0 : ℕ) : ℝ) * (genKi n ∅ i j : ℝ) := by
  intro i j
  simp only [genA, Matrix.map_apply, genZi, genKi]
  push_cast
  ring

/-- 纯格端点 `T = ∅` 的贴近性：`genA n ∅` 恰为实化展平矩阵。 -/
theorem tight_pure_grid_close (n : ℕ) :
    ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (genA n ∅ p q - goldbachFlatten n p q) ^ 2 < 1 := by
  have hzero : ∀ p q : Fin (n + 1), genA n ∅ p q - goldbachFlatten n p q = 0 := by
    intro p q
    simp only [genA, Matrix.map_apply, flattenInt_cast]
    ring
  simp [hzero]

/-- 纯格端点的格点矩阵是 `2 • flattenInt n` 的实化，因此真实秩为 `goldbachCount n`。 -/
theorem tight_pure_grid_z_rank (n : ℕ) :
    Matrix.rank ((genZi n ∅).map (fun z : ℤ => (z : ℝ))) = goldbachCount n := by
  have hmat : (genZi n ∅).map (fun z : ℤ => (z : ℝ)) =
      (2 : ℝ) • ((flattenInt n).map (fun z : ℤ => (z : ℝ))) := by
    funext i j
    simp [genZi, genKi, Matrix.map_apply, smul_eq_mul]
  rw [hmat, tight_rank_smul_eq_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    tight_rank_flattenInt_real_eq]

/-- 纯格端点的误差矩阵为零矩阵，因此真实秩为 0。 -/
theorem tight_pure_grid_k_rank (n : ℕ) :
    Matrix.rank ((genKi n ∅).map (fun z : ℤ => (z : ℝ))) = 0 := by
  have hmat : genKi n ∅ = (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := by
    ext i j
    simp [genKi]
  rw [hmat]
  simp

/-- **一般 `n` 的真实秩取等**：对任意 `n`（特别地，对任意有 Goldbach 表示的 `n`），
`BudgetTightGeneral` 的纯格端点给出分解式、贴近性，以及
`goldbachCount n = rank Zi + rank Ki`；这里使用的是矩阵真实秩而非仅预算上界。 -/
theorem tight_budget_rank_equality (n : ℕ) :
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∀ i j,
        A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
          ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (A p q - goldbachFlatten n p q) ^ 2 < 1) ∧
      goldbachCount n =
        Matrix.rank (Zi.map (fun z : ℤ => (z : ℝ))) +
          Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) := by
  refine ⟨genZi n ∅, genKi n ∅, genA n ∅, tight_pure_grid_decomp n,
    tight_pure_grid_close n, ?_⟩
  rw [tight_pure_grid_z_rank n, tight_pure_grid_k_rank n, add_zero]

/-! ## 4. 接入 `ForwardReduction` -/

/-- 紧预算输入：`ForwardInput` 的结构化链接条件。它断言存在整数格点矩阵 `Zi`、
误差矩阵 `Ki`、实矩阵 `A` 与预算参数 `R K`，满足 `b = 1, q = 0` 的分解式、
贴近性、秩预算、预算取等与正性。 -/
def TightBudgetInput (n : ℕ) : Prop :=
  ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (R K : ℕ),
    (∀ i j,
      A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
    Matrix.rank (Zi.map (fun z : ℤ => (z : ℝ))) ≤ R ∧
    Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) ≤ K ∧
    (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1) ∧
    goldbachCount n = R + K ∧
    0 < R + K

/-- 紧预算输入推出计数正性：取等恒等式与预算和正性经自然数算术转移。 -/
theorem goldbachCount_pos_of_tightBudgetInput (n : ℕ) (h : TightBudgetInput n) :
    0 < goldbachCount n := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hEq, hpos⟩
  omega

/-- 紧预算输入推出 `IsGoldbachSum n`：复用 `goldbachCount_pos_iff`。 -/
theorem isGoldbachSum_of_tightBudgetInput (n : ℕ) (h : TightBudgetInput n) :
    IsGoldbachSum n :=
  goldbachCount_pos_iff.mp (goldbachCount_pos_of_tightBudgetInput n h)

/-- **紧预算前向输入**：在已知 `0 < goldbachCount n` 时，把 `BudgetTightGeneral`
纯格端点的分解实例打包为 `ForwardInput n`。`input` 字段是 `TightBudgetInput n`，
`bridge` 字段复用 `ForwardReduction.goldbachCount_pos_iff_rank_pos`。 -/
def budget_tight_forwardInput (n : ℕ) (hg : 0 < goldbachCount n) : ForwardInput n where
  input := TightBudgetInput n
  hinput := by
    refine ⟨genZi n ∅, genKi n ∅, genA n ∅, goldbachCount n, 0,
      tight_pure_grid_decomp n, ?_, ?_, tight_pure_grid_close n, ?_, ?_⟩
    · rw [tight_pure_grid_z_rank n]
    · rw [tight_pure_grid_k_rank n]
    · simp
    · simpa using hg
  bridge := fun h =>
    (goldbachCount_pos_iff_rank_pos n).mp (goldbachCount_pos_of_tightBudgetInput n h)

/-- **强化链接复原**：由紧预算前向输入经既有前向归约主定理得到 `IsGoldbachSum n`。 -/
theorem isGoldbachSum_of_budget_tight_forwardInput (n : ℕ) (hg : 0 < goldbachCount n) :
    IsGoldbachSum n :=
  isGoldbachSum_of_forwardInput n (budget_tight_forwardInput n hg)

end GoldbachATG

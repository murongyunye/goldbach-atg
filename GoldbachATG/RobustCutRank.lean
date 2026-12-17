/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.LocalSupport
import GoldbachATG.RankBound
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# GoldbachATG.RobustCutRank

算术张量几何（ATG）教材第三章 §1 的「稳健割秩界」在 Goldbach 展平矩阵上的可形式化特例。

`goldbachFlatten n` 是部分置换矩阵（每个非零行恰有一个 1，且镜像 `p ↦ n - p` 是对合），
因此其非零奇异值全为 1，展平秩等于 `goldbachCount n`。本文件证明无整除（`G = 0`、`ε` 任意）
情形下 `thm:robust-cut-rank` 的核空间界：若实矩阵 `A` 与 `goldbachFlatten n` 的平方
Frobenius 距离小于 1，则 `rank A ≥ goldbachCount n`。

证明骨架（与教材定理 2.1 的核空间步骤一致，但完全自包含）：

* `mirror_mem_goldbachRowSet`：素数行集合 `S = goldbachRowSet n` 在镜像下封闭；
* `goldbachBlock_row_eq_indicator`：局部块 `P = goldbachBlock n S` 的每个素数行是指标向量；
* `goldbachBlock_rowSet_mulVec`、`goldbachBlock_rowSet_mulVec_sq_sum`：`P` 在 `S` 上是对合置换，
  乘以向量后平方和不变；
* `goldbachCount_le_rank_of_close`：令 `E = A|_S - P`，由 Cauchy–Schwarz 得
  `‖E v‖² ≤ ‖E‖_F² ‖v‖² < ‖v‖²`（当 `v ≠ 0`），故 `B = P + E` 无非零核向量、行列式非零，
  `rank B = |S| = goldbachCount n`，再由子矩阵秩单调性 `rank B ≤ rank A`。

本文件全部证明完整，不新增公理。
-/

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 素数行集合在镜像下的封闭性 -/

/-- 素数行集合 `goldbachRowSet n` 在镜像 `p ↦ n - p` 下封闭。 -/
theorem mirror_mem_goldbachRowSet {n : ℕ} {p : Fin (n + 1)}
    (hp : p ∈ goldbachRowSet n) : mirror n p ∈ goldbachRowSet n := by
  simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rw [mirror_val]
  have hsub : n - (n - (p : ℕ)) = (p : ℕ) := by have := p.2; omega
  exact ⟨hp.2, by rw [hsub]; exact hp.1⟩

/-! ## 2. 局部块的行是指标向量 -/

/-- 对素数行 `x`，局部块 `goldbachBlock n S` 的 `x` 行在 `y = mirror n x` 处为 1，其余为 0。 -/
theorem goldbachBlock_row_eq_indicator {n : ℕ} {S : Finset (Fin (n + 1))}
    (x : {p : Fin (n + 1) // p ∈ S}) (hx : x.val ∈ goldbachRowSet n)
    (y : {q : Fin (n + 1) // q ∈ S}) :
    goldbachBlock n S x y = if y.val = mirror n x.val then (1 : ℝ) else 0 := by
  have hx' := hx
  simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
  rw [goldbachBlock_apply, goldbachFlatten_apply_prime hx'.1 hx'.2 y.val]
  have hiff : ((y.val : ℕ) = n - (x.val : ℕ)) ↔ y.val = mirror n x.val := by
    constructor
    · intro h; apply Fin.ext; rw [mirror_val]; exact h
    · intro h; rw [h, mirror_val]
  by_cases h : y.val = mirror n x.val
  · simp [h]
  · have h' : ¬ ((y.val : ℕ) = n - (x.val : ℕ)) := fun hh => h (hiff.mp hh)
    simp [h, h']

/-! ## 3. 镜像置换与 `mulVec` -/

/-- 素数行集合作为指标类型。 -/
private abbrev RowIdx (n : ℕ) := {p : Fin (n + 1) // p ∈ goldbachRowSet n}

/-- 镜像给出的 `RowIdx n` 自同构（对合置换）。 -/
private def mirrorRowEquiv (n : ℕ) : RowIdx n ≃ RowIdx n where
  toFun x := ⟨mirror n x.val, mirror_mem_goldbachRowSet x.2⟩
  invFun x := ⟨mirror n x.val, mirror_mem_goldbachRowSet x.2⟩
  left_inv x := Subtype.ext (mirror_involutive n x.val)
  right_inv x := Subtype.ext (mirror_involutive n x.val)

/-- `goldbachBlock n (goldbachRowSet n)` 乘以向量就是按镜像置换坐标。 -/
theorem goldbachBlock_rowSet_mulVec (n : ℕ) (v : RowIdx n → ℝ) (x : RowIdx n) :
    (goldbachBlock n (goldbachRowSet n) *ᵥ v) x = v (mirrorRowEquiv n x) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ y : RowIdx n,
      goldbachBlock n (goldbachRowSet n) x y * v y =
        (if y = mirrorRowEquiv n x then (1 : ℝ) else 0) * v y := by
    intro y
    rw [goldbachBlock_row_eq_indicator (S := goldbachRowSet n) x x.2 y]
    have hiff : (y.val = mirror n x.val) ↔ y = mirrorRowEquiv n x := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; rw [h]; rfl
    by_cases hy : y = mirrorRowEquiv n x
    · subst hy
      have hval : ((mirrorRowEquiv n) x).val = mirror n x.val := rfl
      simp [hval]
    · have hne : ¬ (y.val = mirror n x.val) := fun hh => hy (hiff.mp hh)
      simp [hne, hy]
  simp only [hterm]
  rw [Finset.sum_eq_single (mirrorRowEquiv n x)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 对合置换保持平方和：`‖P v‖² = ‖v‖²`。 -/
theorem goldbachBlock_rowSet_mulVec_sq_sum (n : ℕ) (v : RowIdx n → ℝ) :
    (∑ x : RowIdx n, ((goldbachBlock n (goldbachRowSet n) *ᵥ v) x) ^ 2) =
      ∑ x : RowIdx n, (v x) ^ 2 := by
  simp only [goldbachBlock_rowSet_mulVec]
  exact Equiv.sum_comp (mirrorRowEquiv n) (fun x => (v x) ^ 2)

/-! ## 4. 稳健割秩界（无整除核空间版本） -/

/-- **稳健割秩界（Goldbach 特例）**：若实矩阵 `A` 与 `goldbachFlatten n` 的平方 Frobenius
距离小于 1，则 `rank A ≥ goldbachCount n`。 -/
theorem goldbachCount_le_rank_of_close {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1) :
    goldbachCount n ≤ Matrix.rank A := by
  classical
  -- 局部块 B = A|_S 与误差 E = B - P，P = goldbachFlatten n|_S。
  let P : Matrix (RowIdx n) (RowIdx n) ℝ := goldbachBlock n (goldbachRowSet n)
  let B : Matrix (RowIdx n) (RowIdx n) ℝ := A.submatrix Subtype.val Subtype.val
  let E : Matrix (RowIdx n) (RowIdx n) ℝ := B - P
  let Efull : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun p q => A p q - goldbachFlatten n p q
  have hEapply : ∀ x y : RowIdx n, E x y = Efull x.val y.val := by
    intro x y
    simp [E, B, P, Efull, goldbachBlock]
  -- (1) 误差平方和不超过全矩阵平方和。
  have hEsum : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) ≤
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), Efull p q ^ 2 := by
    have hinner : ∀ x : RowIdx n,
        (∑ y : RowIdx n, E x y ^ 2) =
          ∑ q ∈ goldbachRowSet n, Efull x.val q ^ 2 := by
      intro x
      have h := Finset.sum_coe_sort (goldbachRowSet n)
        (fun q : Fin (n + 1) => Efull x.val q ^ 2)
      simpa [hEapply] using h
    have houter : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) =
        ∑ p ∈ goldbachRowSet n, ∑ q ∈ goldbachRowSet n, Efull p q ^ 2 := by
      simp only [hinner]
      exact Finset.sum_coe_sort (goldbachRowSet n)
        (fun p : Fin (n + 1) => ∑ q ∈ goldbachRowSet n, Efull p q ^ 2)
    rw [houter]
    calc ∑ p ∈ goldbachRowSet n, ∑ q ∈ goldbachRowSet n, Efull p q ^ 2
        ≤ ∑ p ∈ goldbachRowSet n, ∑ q : Fin (n + 1), Efull p q ^ 2 :=
          Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun q _ _ => sq_nonneg _)
      _ ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), Efull p q ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
  have hElt : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) < 1 := lt_of_le_of_lt hEsum hclose
  -- (2) Cauchy–Schwarz：‖E v‖² ≤ ‖E‖_F² ‖v‖²。
  have hCS : ∀ v : RowIdx n → ℝ,
      (∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2) ≤
        (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
    intro v
    have hpt : ∀ x : RowIdx n,
        ((E *ᵥ v) x) ^ 2 ≤ (∑ y : RowIdx n, E x y ^ 2) * (∑ y : RowIdx n, (v y) ^ 2) := by
      intro x
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => E x y) v
      simpa [Matrix.mulVec, dotProduct] using h
    calc ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2
        ≤ ∑ x : RowIdx n, (∑ y : RowIdx n, E x y ^ 2) * (∑ y : RowIdx n, (v y) ^ 2) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
          rw [← Finset.sum_mul]
  -- (3) B 的核为零。
  have hkernel : ∀ v : RowIdx n → ℝ, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hvne
    have hex : ∃ x, v x ≠ 0 := by
      by_contra h
      apply hvne
      funext y
      by_contra hy
      exact h ⟨y, hy⟩
    obtain ⟨x0, hx0⟩ := hex
    have hsum_pos : 0 < ∑ x : RowIdx n, (v x) ^ 2 :=
      Finset.sum_pos' (fun y _ => sq_nonneg (v y))
        (by exact ⟨x0, Finset.mem_univ x0, sq_pos_of_ne_zero hx0⟩)
    have hBPE : B = P + E := by
      simp [E]
    have hPv : ∀ x : RowIdx n, (P *ᵥ v) x = -(E *ᵥ v) x := by
      intro x
      have hx0' : (B *ᵥ v) x = 0 := by rw [hv]; rfl
      rw [hBPE, Matrix.add_mulVec] at hx0'
      have hx1 : (P *ᵥ v) x + (E *ᵥ v) x = 0 := by simpa using hx0'
      linarith
    have hPnorm : (∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2) = ∑ x : RowIdx n, (v x) ^ 2 :=
      goldbachBlock_rowSet_mulVec_sq_sum n v
    have hEnorm : (∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2) = ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hPv x, neg_sq]
    have hle := hCS v
    have hlt : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) <
        1 * (∑ x : RowIdx n, (v x) ^ 2) :=
      mul_lt_mul_of_pos_right hElt hsum_pos
    rw [one_mul] at hlt
    have hle' : ∑ x : RowIdx n, (v x) ^ 2 ≤
        (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
      calc ∑ x : RowIdx n, (v x) ^ 2
          = ∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2 := hPnorm.symm
        _ = ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2 := hEnorm
        _ ≤ (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := hle
    exact lt_irrefl _ (lt_of_le_of_lt hle' hlt)
  -- (4) 行列式非零，秩等于 |S| = goldbachCount n。
  have hdet : B.det ≠ 0 := by
    intro hd
    obtain ⟨v, hvne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
    exact hvne (hkernel v hv)
  have hrankB : Matrix.rank B = (goldbachRowSet n).card := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
  have hle : Matrix.rank B ≤ Matrix.rank A := Matrix.rank_submatrix_le_of_finite_width A _ _
  rw [hrankB, goldbachRowSet_card_eq_goldbachCount] at hle
  exact hle

/-
## 5. 限制平方和引理与行列式非零引理
-/

/-- 非负二重和限制到 `RowIdx n` 上只会减小。 -/
theorem sum_rowIdx_sq_le (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf : ∀ p q, 0 ≤ f p q) :
    (∑ x : RowIdx n, ∑ y : RowIdx n, f x.val y.val) ≤
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q := by
  have hinner : ∀ x : RowIdx n, (∑ y : RowIdx n, f x.val y.val) =
      ∑ q ∈ goldbachRowSet n, f x.val q := fun x =>
    by
      have h := Finset.sum_coe_sort (goldbachRowSet n)
        (fun q : Fin (n + 1) => f x.val q)
      simpa using h
  have houter : (∑ x : RowIdx n, ∑ y : RowIdx n, f x.val y.val) =
      ∑ p ∈ goldbachRowSet n, ∑ q ∈ goldbachRowSet n, f p q := by
    simp only [hinner]
    exact Finset.sum_coe_sort (goldbachRowSet n)
      (fun p : Fin (n + 1) => ∑ q ∈ goldbachRowSet n, f p q)
  rw [houter]
  calc ∑ p ∈ goldbachRowSet n, ∑ q ∈ goldbachRowSet n, f p q
      ≤ ∑ p ∈ goldbachRowSet n, ∑ q : Fin (n + 1), f p q :=
        Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun q _ _ => hf p q)
    _ ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => Finset.sum_nonneg fun q _ => hf p q)

/-- 行列式形式的核空间结论：若 `A` 与 `goldbachFlatten n` 的平方 Frobenius 距离小于 1，
则 `A` 限制到素数行集合上的块可逆。 -/
theorem goldbachBlock_close_det_ne_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1) :
    ((A.submatrix Subtype.val Subtype.val :
        Matrix (RowIdx n) (RowIdx n) ℝ)).det ≠ 0 := by
  classical
  let P : Matrix (RowIdx n) (RowIdx n) ℝ := goldbachBlock n (goldbachRowSet n)
  let B : Matrix (RowIdx n) (RowIdx n) ℝ := A.submatrix Subtype.val Subtype.val
  let E : Matrix (RowIdx n) (RowIdx n) ℝ := B - P
  let Efull : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun p q => A p q - goldbachFlatten n p q
  have hEapply : ∀ x y : RowIdx n, E x y = Efull x.val y.val := by
    intro x y
    simp [E, B, P, Efull, goldbachBlock]
  have hEconvert : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2)
      = ∑ x : RowIdx n, ∑ y : RowIdx n, Efull x.val y.val ^ 2 := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; rw [hEapply x y]
  have hEsum := le_trans (le_of_eq hEconvert)
    (sum_rowIdx_sq_le n (fun p q => Efull p q ^ 2) (fun p q => sq_nonneg _))
  have hElt : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) < 1 :=
    lt_of_le_of_lt hEsum hclose
  -- Cauchy–Schwarz：‖E v‖² ≤ ‖E‖_F² ‖v‖²。
  have hCS : ∀ v : RowIdx n → ℝ,
      (∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2) ≤
        (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
    intro v
    have hpt : ∀ x : RowIdx n,
        ((E *ᵥ v) x) ^ 2 ≤ (∑ y : RowIdx n, E x y ^ 2) * (∑ y : RowIdx n, (v y) ^ 2) := by
      intro x
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => E x y) v
      simpa [Matrix.mulVec, dotProduct] using h
    calc ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2
        ≤ ∑ x : RowIdx n, (∑ y : RowIdx n, E x y ^ 2) * (∑ y : RowIdx n, (v y) ^ 2) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
          rw [← Finset.sum_mul]
  -- 核为零。
  have hkernel : ∀ v : RowIdx n → ℝ, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hvne
    have hex : ∃ x, v x ≠ 0 := by
      by_contra h
      apply hvne
      funext y
      by_contra hy
      exact h ⟨y, hy⟩
    obtain ⟨x0, hx0⟩ := hex
    have hsum_pos : 0 < ∑ x : RowIdx n, (v x) ^ 2 :=
      Finset.sum_pos' (fun y _ => sq_nonneg (v y))
        (by exact ⟨x0, Finset.mem_univ x0, sq_pos_of_ne_zero hx0⟩)
    have hBPE : B = P + E := by
      simp [E]
    have hPv : ∀ x : RowIdx n, (P *ᵥ v) x = -(E *ᵥ v) x := by
      intro x
      have hx0' : (B *ᵥ v) x = 0 := by rw [hv]; rfl
      rw [hBPE, Matrix.add_mulVec] at hx0'
      have hx1 : (P *ᵥ v) x + (E *ᵥ v) x = 0 := by simpa using hx0'
      linarith
    have hPnorm : (∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2) = ∑ x : RowIdx n, (v x) ^ 2 :=
      goldbachBlock_rowSet_mulVec_sq_sum n v
    have hEnorm : (∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2) = ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hPv x, neg_sq]
    have hle := hCS v
    have hlt : (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) <
        1 * (∑ x : RowIdx n, (v x) ^ 2) :=
      mul_lt_mul_of_pos_right hElt hsum_pos
    rw [one_mul] at hlt
    have hle' : ∑ x : RowIdx n, (v x) ^ 2 ≤
        (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := by
      calc ∑ x : RowIdx n, (v x) ^ 2
          = ∑ x : RowIdx n, ((P *ᵥ v) x) ^ 2 := hPnorm.symm
        _ = ∑ x : RowIdx n, ((E *ᵥ v) x) ^ 2 := hEnorm
        _ ≤ (∑ x : RowIdx n, ∑ y : RowIdx n, E x y ^ 2) * (∑ x : RowIdx n, (v x) ^ 2) := hle
    exact lt_irrefl _ (lt_of_le_of_lt hle' hlt)
  intro hd
  obtain ⟨v, hvne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
  exact hvne (hkernel v hv)

/-
## 6. Goldbach 版带格点整除的显式秩下界
-/

/-- **稳健割秩界（Goldbach 版，带二进格点与整除误差）**：设实矩阵 `A` 的每个条目可写成
`A i j = (Zi i j)/2^b + 2^q·(Ki i j)`（格点部分加整除误差），`A` 与 `goldbachFlatten n`
的平方 Frobenius 距离小于 1（保证块可逆），格点部分秩 ≤ `R`，且 `A` 自身的平方和 ≤ `C`，
则 `2·q·r ≤ 2·(q+b)·R + r·log₂(C/r)`，其中 `r = goldbachCount n`，
即 `R ≥ r·(q − (1/2)·log₂(C/r))/(q+b)`：整除格点结构迫使展平秩不能太小。 -/
theorem goldbachCount_grid_rank_lower_bound (n : ℕ) {b q R : ℕ} {C : ℝ}
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : ∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hclose : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (A p q - goldbachFlatten n p q) ^ 2 < 1)
    (hRs : R ≤ goldbachCount n) (hexpo : b * R ≤ q * (goldbachCount n - R))
    (hF : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (A p q) ^ 2 ≤ C)
    (hC : 0 < C) (hs : 0 < goldbachCount n) :
    ((2 * q * goldbachCount n : ℕ) : ℝ)
      ≤ ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ)
        + (goldbachCount n : ℝ) * Real.logb 2 (C / (goldbachCount n : ℝ)) := by
  classical
  have hcard : Fintype.card (RowIdx n) = goldbachCount n := by
    rw [Fintype.card_coe, goldbachRowSet_card_eq_goldbachCount]
  have e : RowIdx n ≃ Fin (goldbachCount n) := Fintype.equivFinOfCardEq hcard
  let ZiS : Matrix (RowIdx n) (RowIdx n) ℤ := Zi.submatrix Subtype.val Subtype.val
  let KiS : Matrix (RowIdx n) (RowIdx n) ℤ := Ki.submatrix Subtype.val Subtype.val
  let ZS : Matrix (RowIdx n) (RowIdx n) ℝ :=
    ZiS.map (fun z => (z : ℝ) / ((2 ^ b : ℕ) : ℝ))
  let GS : Matrix (RowIdx n) (RowIdx n) ℝ :=
    KiS.map (fun z => ((2 ^ q : ℕ) : ℝ) * (z : ℝ))
  -- 块和等于 A 的限制
  have hBeq : ZS + GS = A.submatrix Subtype.val Subtype.val := by
    funext i j
    simp [ZS, GS, ZiS, KiS]
    rw [hA i j]
    norm_num
  -- 块可逆
  have hdet : (ZS + GS).det ≠ 0 := by
    rw [hBeq]
    exact goldbachBlock_close_det_ne_zero A hclose
  -- 格点部分秩 ≤ R
  have hrankS : Matrix.rank (ZiS.map (fun z => (z : ℚ))) ≤ R := by
    refine le_trans ?_ hrank
    have hEq : (ZiS.map (fun z => (z : ℚ)))
        = (Zi.map (fun z => (z : ℚ))).submatrix Subtype.val Subtype.val := by
      funext i j; simp [ZiS]
    rw [hEq]
    exact Matrix.rank_submatrix_le_of_finite_width _ _ _
  -- 块平方和 ≤ C
  have hFb : ∑ x : RowIdx n, ∑ y : RowIdx n, (ZS + GS) x y ^ 2 ≤ C := by
    rw [hBeq]
    calc ∑ x : RowIdx n, ∑ y : RowIdx n, (A.submatrix Subtype.val Subtype.val) x y ^ 2
        = ∑ x : RowIdx n, ∑ y : RowIdx n, (A x.val y.val) ^ 2 := by
          simp only [Matrix.submatrix_apply]
      _ ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (A p q) ^ 2 :=
          sum_rowIdx_sq_le n (fun p q => (A p q) ^ 2) (fun p q => sq_nonneg _)
      _ ≤ C := hF
  -- 经 equiv 转移到 Fin (goldbachCount n) 后套用 rank_lower_bound_of_grid
  have hZ' : ∀ i j,
      (ZiS.map (fun z => (z : ℝ) / ((2 ^ b : ℕ) : ℝ))).submatrix ⇑e.symm ⇑e.symm i j
        = (((ZiS.submatrix ⇑e.symm ⇑e.symm) i j : ℤ) : ℝ) / ((2 ^ b : ℕ) : ℝ) :=
    fun i j => rfl
  have hG' : ∀ i j,
      (KiS.map (fun z => ((2 ^ q : ℕ) : ℝ) * (z : ℝ))).submatrix ⇑e.symm ⇑e.symm i j
        = ((2 ^ q : ℕ) : ℝ) * (((KiS.submatrix ⇑e.symm ⇑e.symm) i j : ℤ) : ℝ) :=
    fun i j => rfl
  have hsubdet : ((ZS + GS).submatrix ⇑e.symm ⇑e.symm).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self e.symm]
    exact hdet
  have hsubrank : Matrix.rank
      ((ZiS.submatrix ⇑e.symm ⇑e.symm).map (fun z => (z : ℚ))) ≤ R := by
    refine le_trans ?_ hrankS
    exact Matrix.rank_submatrix_le_of_finite_width (ZiS.map (fun z => (z : ℚ))) ⇑e.symm ⇑e.symm
  have hsubF : ∑ i : Fin (goldbachCount n), ∑ j : Fin (goldbachCount n),
      (ZS.submatrix ⇑e.symm ⇑e.symm + GS.submatrix ⇑e.symm ⇑e.symm) i j ^ 2 ≤ C := by
    have hentry : ∀ i j : Fin (goldbachCount n),
        (ZS.submatrix ⇑e.symm ⇑e.symm + GS.submatrix ⇑e.symm ⇑e.symm) i j
          = (ZS + GS) (e.symm i) (e.symm j) := by
      intro i j
      simp [ZS, GS, Matrix.add_apply, Matrix.submatrix_apply]
    calc ∑ i : Fin (goldbachCount n), ∑ j : Fin (goldbachCount n),
          (ZS.submatrix ⇑e.symm ⇑e.symm + GS.submatrix ⇑e.symm ⇑e.symm) i j ^ 2
        = ∑ i : Fin (goldbachCount n), ∑ j : Fin (goldbachCount n),
            ((ZS + GS) (e.symm i) (e.symm j)) ^ 2 := by
          simp only [hentry]
      _ = ∑ i : Fin (goldbachCount n), ∑ y : RowIdx n, ((ZS + GS) (e.symm i) y) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          exact Equiv.sum_comp e.symm
            (fun y : RowIdx n => ((ZS + GS) (e.symm i) y) ^ 2)
      _ = ∑ x : RowIdx n, ∑ y : RowIdx n, ((ZS + GS) x y) ^ 2 :=
          Equiv.sum_comp e.symm
            (fun x : RowIdx n => ∑ y : RowIdx n, ((ZS + GS) x y) ^ 2)
      _ ≤ C := hFb
  exact rank_lower_bound_of_grid (s := goldbachCount n) C
    (ZiS.submatrix ⇑e.symm ⇑e.symm) (KiS.submatrix ⇑e.symm ⇑e.symm)
    (ZS.submatrix ⇑e.symm ⇑e.symm) (GS.submatrix ⇑e.symm ⇑e.symm)
    hZ' hG' hsubrank hsubdet hRs hexpo hsubF hC hs

end GoldbachATG

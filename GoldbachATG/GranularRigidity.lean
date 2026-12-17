/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 粒度吸附刚性（GranularRigidity）

整数格点是离散的：一个整数矩阵与 `flattenInt n`（0/1 指标矩阵）的平方距离和小于
1 时，二者必然重合。把这一「粒度吸附」与格点分解 `L = Zi/2^b + 2^q·Ki` 结合，
得到比 `goldbachCount_grid_rank_ge` 更弱的假设组下的**无条件全秩下界**：
吸附（无能量上界、无秩上界假设、无指数条件）即可推出 `R ≥ goldbachCount n`。

主结果：
* `flattenInt_eq_of_close`：整数格点吸附——平方距离 < 1 的整数矩阵必为 `flattenInt`；
* `goldbachCount_le_grid_rank_of_close`：吸附 + 格点分解（`q ≥ 1`）⇒ `R ≥ r`。
  证明链：吸附 ⇒ `L = flattenInt` ⇒ `Zi = 2^b·(permBlockInt − 2^q·KiS)`
  ⇒ 素数子块行列式 `(2^b)^r·det(permBlockInt − 2^q·KiS) ≠ 0`
  ⇒ 子块满秩 ⇒ `r = rank Zi_sub ≤ rank Zi ≤ R`；
* `flattenInt_close_grid_consistency`：一致性实例，验证假设组非空。
-/

import GoldbachATG.DivisibleRank
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GoldbachATG

/-! ## 1. 整数格点吸附 -/

/-- **整数格点吸附**：整数矩阵 `L` 与 `flattenInt n` 的平方距离和小于 1 时，
`L` 必然就是 `flattenInt n`——两个不同的格点距离至少为 1，平方距离和至少为 1，
与严格不等式 `< 1` 矛盾。 -/
theorem flattenInt_eq_of_close (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1) :
    L = flattenInt n := by
  classical
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin (n + 1), (L i j : ℝ) ≠ goldbachFlatten n i j := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun i => funext fun j => Int.cast_injective (α := ℝ) (by
      rw [flattenInt_cast n i j]
      exact hcon i j))
  have hdeq : (L i j : ℝ) - goldbachFlatten n i j
      = ((L i j - flattenInt n i j : ℤ) : ℝ) := by
    rw [← flattenInt_cast n i j, ← Int.cast_sub]
  have hdne : (L i j - flattenInt n i j : ℤ) ≠ 0 := by
    intro h0
    apply hij
    rw [← flattenInt_cast n i j, eq_of_sub_eq_zero h0]
  have hterm : (1 : ℝ) ≤ ((L i j - flattenInt n i j : ℤ) : ℝ) ^ 2 := by
    have h1 := Int.one_le_abs hdne
    have hc : (1 : ℝ) ≤ |((L i j - flattenInt n i j : ℤ) : ℝ)| := by
      exact_mod_cast h1
    calc (1 : ℝ) = (1 : ℝ) ^ 2 := by norm_num
      _ ≤ |((L i j - flattenInt n i j : ℤ) : ℝ)| ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hc 2
      _ = ((L i j - flattenInt n i j : ℤ) : ℝ) ^ 2 := sq_abs _
  have hterm2 : (1 : ℝ) ≤ ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 := by
    rw [hdeq]
    exact hterm
  have h0 : ∀ a b : Fin (n + 1),
      0 ≤ ((L a b : ℝ) - goldbachFlatten n a b) ^ 2 := fun _ _ => sq_nonneg _
  have hinner : ((L i j : ℝ) - goldbachFlatten n i j) ^ 2
      ≤ ∑ b : Fin (n + 1), ((L i b : ℝ) - goldbachFlatten n i b) ^ 2 :=
    Finset.single_le_sum (fun b _ => h0 i b) (Finset.mem_univ j)
  have houter : (∑ b : Fin (n + 1), ((L i b : ℝ) - goldbachFlatten n i b) ^ 2)
      ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((L a b : ℝ) - goldbachFlatten n a b) ^ 2 :=
    Finset.single_le_sum
      (f := fun a : Fin (n + 1) =>
        ∑ b : Fin (n + 1), ((L a b : ℝ) - goldbachFlatten n a b) ^ 2)
      (fun a _ => Finset.sum_nonneg (fun b _ => h0 a b)) (Finset.mem_univ i)
  linarith

/-! ## 2. 吸附 + 格点分解 ⇒ 无条件全秩下界 -/

/-- **粒度吸附刚性（主定理）**：若格点矩阵 `L = Zi/2^b + 2^q·Ki`（`q ≥ 1`）被吸附
到展平（平方距离和 < 1），则 `goldbachCount n ≤ R`。与
`goldbachCount_grid_rank_ge` 相比，这里**不需要**能量上界 `hF`、秩上界 `hRs`
或指数条件 `hexpo`——吸附本身就足以钉死全秩。 -/
theorem goldbachCount_le_grid_rank_of_close (n : ℕ) {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    goldbachCount n ≤ R := by
  classical
  have hLf : L = flattenInt n := flattenInt_eq_of_close n L hclose
  have hgold : ∀ i j : Fin (n + 1), goldbachFlatten n i j = (L i j : ℝ) := by
    intro i j
    rw [← flattenInt_cast n i j, hLf]
  -- ℤ 恒等式：Zi = 2^b·flattenInt − 2^{q+b}·Ki
  have hzi : ∀ i j : Fin (n + 1), Zi i j =
      ((2 ^ b : ℕ) : ℤ) * flattenInt n i j
        - ((2 ^ b : ℕ) : ℤ) * ((2 ^ q : ℕ) : ℤ) * Ki i j := by
    intro i j
    have h2 : ((Zi i j : ℤ) : ℝ)
        = ((2 ^ b : ℕ) : ℝ) * (((flattenInt n i j : ℤ) : ℝ)
          - ((2 ^ q : ℕ) : ℝ) * ((Ki i j : ℤ) : ℝ)) := by
      rw [flattenInt_cast n i j, hgold i j, hA i j]
      field_simp
      ring
    refine Int.cast_injective (α := ℝ) ?_
    rw [h2]
    push_cast
    ring
  -- 素数子块：ZiS = 2^b·(permBlockInt − 2^q·KiS)
  have hsub : Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))
      = ((2 ^ b : ℕ) : ℤ) • (permBlockInt n
        - ((2 ^ q : ℤ)) • (Ki.submatrix (Subtype.val : PIdx n → Fin (n + 1))
          (Subtype.val : PIdx n → Fin (n + 1)))) := by
    funext p j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    rw [hzi ↑p ↑j,
      show permBlockInt n ↑p ↑j = flattenInt n ↑p ↑j by
        rw [← flattenInt_submatrix_eq_perm]; rfl]
    push_cast
    ring
  -- 子块行列式 ≠ 0
  have hbase : ((2 ^ b : ℕ) : ℤ) ≠ 0 := by positivity
  have hdet : (Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    rw [hsub, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hbase)
      (permBlockInt_perturb_det_ne_zero n hq
        (Ki.submatrix (Subtype.val : PIdx n → Fin (n + 1))
          (Subtype.val : PIdx n → Fin (n + 1))))
  have hmap : Int.castRingHom ℚ ((Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).det)
      = ((Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ))).det :=
    RingHom.map_det _ _
  have hrankS : Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      = Fintype.card (PIdx n) := by
    simp only [Matrix.submatrix_map]
    refine Matrix.rank_of_det_ne_zero ?_
    rw [← hmap]
    exact Int.cast_ne_zero.mpr hdet
  calc goldbachCount n = Fintype.card (PIdx n) := by
        rw [← goldbachRowSet_card_eq_goldbachCount]
        exact (Fintype.card_coe _).symm
    _ = Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
          (Subtype.val : PIdx n → Fin (n + 1))
          (Subtype.val : PIdx n → Fin (n + 1))) := hrankS.symm
    _ ≤ Matrix.rank (Zi.map (fun z => (z : ℚ))) := Matrix.rank_submatrix_le _ _ _
    _ ≤ R := hrank

/-! ## 3. 一致性实例 -/

/-- **一致性检验**：`flattenInt` 自身满足主定理的全部假设（`b = 0`、`Ki = 0`、
`R = goldbachCount n`、吸附距离为 0），结论退化为 `r ≤ r`。验证假设组非空、
框架自洽。 -/
theorem flattenInt_close_grid_consistency (n : ℕ) {q : ℕ} (hq : 0 < q) :
    goldbachCount n ≤ goldbachCount n := by
  refine goldbachCount_le_grid_rank_of_close n (b := 0) (q := q) (R := goldbachCount n)
    hq (flattenInt n) (flattenInt n) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      ?_ ?_ ?_
  · intro i j
    simp only [Matrix.zero_apply, Int.cast_zero, mul_zero]
    norm_num
  · simp [flattenInt_cast]
  · rw [rank_flattenInt_eq n]

end GoldbachATG

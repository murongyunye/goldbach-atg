/-
Copyright (c) 2026 GoldbachATG. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Divisibility rigidity of integer determinants (DetLower)

The algebraic core of step ③ of the ATG robust cut-rank bound (Chapter 3 §1,
Theorem 2.1): if every entry of `H` is divisible by `2^N` and the low-rank part
`Z` has rational rank at most `R`, then the determinant of `Z + H` is divisible
by `2^(N * (s - R))`, and in absolute value at least `2^(N * (s - R))` whenever
it does not vanish.

This file is deliberately self-contained (it depends only on Mathlib): it sits
at the bottom of the module dependency chain, feeding `RankBound`, which
upgrades it to the dyadic-grid form, and then `RobustCutRank`, which
instantiates the bound on the Goldbach flattening.

证明四步（见 `GOLDBACH-ATG-RESEARCH.md` §6.7）：
(1) `MultilinearMap.map_sum`（`detRowAlternating.toMultilinearMap`）按行分裂
    `det (Z+H)` 为 `∑ r : Fin s → Fin 2, det(行选择矩阵)`；
(2) 每个分裂项 = `(2^N)^j × 整数行列式`（`j = |{i | r i ≠ 0}|` 取自 H 的行数，
    用 `Matrix.diagonal` 左乘实现行放大，`det_mul + det_diagonal`）；
(3) 若 `s−R > j`（即取自 Z 的行数 `s−j > R`），令 `F = Tᶜ`，该分裂项为零：
    否则映射到 ℚ 后 `det ≠ 0 ⇒ 行线性无关`（`linearIndependent_rows_of_det_ne_zero`），
    经 `LinearIndependent.comp` 与行族转换得 `F` 上的行无关，
    `LinearIndependent.rank_matrix` 给 `rank = |F|`，而它是 `(Z.map cast).submatrix`
    的秩 ≤ `R`（`Matrix.rank_submatrix_le`），矛盾；
(4) 剩余项都含因子 `2^{N(s−R)}`，求和即得。

本文件全部证明完整，不新增公理。
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
### Divisibility of `det (Z + H)` when `H` is `2^N`-divisible and `Z` is low-rank
-/

namespace GoldbachATG

open scoped BigOperators Matrix

/-- 行选择函数：按 `r` 取 Z 行（`r i = 0`）或 H 行（`r i ≠ 0`）。 -/
private def rowPick (Z H : Matrix (Fin s) (Fin s) ℤ) (r : Fin s → Fin 2) :
    Fin s → Fin s → ℤ :=
  fun i j => if r i = 0 then Z i j else H i j

/-- 行分裂：`det (Z + H)` 等于对 `r : Fin s → Fin 2` 求和的行选择行列式。 -/
private theorem det_row_split (s : ℕ) (Z H : Matrix (Fin s) (Fin s) ℤ) :
    (Z + H).det = ∑ r : Fin s → Fin 2, (Matrix.of (rowPick Z H r)).det := by
  have h := Matrix.detRowAlternating.toMultilinearMap.map_sum
    (fun (i : Fin s) (b : Fin 2) =>
      if b = 0 then (fun j => Z i j : Fin s → ℤ)
      else (fun j => H i j : Fin s → ℤ))
  -- h : detRowAlternating (fun i => ∑ j, 行族 j) = ∑ r, detRowAlternating (fun i => 行族 (r i))
  have hf : (fun (i : Fin s) => (Z i) + (H i)) = (fun (i : Fin s) =>
      ∑ j : Fin 2, ((fun (b : Fin 2) =>
        if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
        else (fun j' => H i j' : Fin s → ℤ)) j)) := by
    funext i
    show Z i + H i = _
    simp [Fin.sum_univ_two]
  have step1 : (Z + H).det = Matrix.detRowAlternating (fun i => (Z i) + (H i)) := rfl
  have step2 : Matrix.detRowAlternating (fun i => (Z i) + (H i))
      = ∑ r : Fin s → Fin 2,
        Matrix.detRowAlternating (fun i =>
          ((fun (b : Fin 2) =>
            if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
            else (fun j' => H i j' : Fin s → ℤ)) (r i))) := by
    have h' : (fun (i : Fin s) => ∑ j : Fin 2, ((fun (b : Fin 2) =>
        if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
        else (fun j' => H i j' : Fin s → ℤ)) j))
      = (fun (i : Fin s) => (Z i) + (H i)) := hf.symm
    rw [← h']
    exact h
  have step3 : ∀ (r : Fin s → Fin 2),
      Matrix.detRowAlternating (fun i =>
        ((fun (b : Fin 2) =>
          if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
          else (fun j' => H i j' : Fin s → ℤ)) (r i)))
      = (Matrix.of (rowPick Z H r)).det := by
    intro r
    have hfe : (fun i =>
        ((fun (b : Fin 2) =>
          if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
          else (fun j' => H i j' : Fin s → ℤ)) (r i)))
      = (fun i j => if r i = 0 then Z i j else H i j) := by
      funext i j
      by_cases h0 : r i = 0 <;> simp [h0]
    have hof : (Matrix.of fun i j => if r i = 0 then Z i j else H i j)
        = Matrix.of (rowPick Z H r) := rfl
    rw [← hof]
    exact congrArg Matrix.detRowAlternating hfe
  calc (Z + H).det = Matrix.detRowAlternating (fun i => (Z i) + (H i)) := step1
    _ = ∑ r : Fin s → Fin 2,
        Matrix.detRowAlternating (fun i =>
          ((fun (b : Fin 2) =>
            if b = 0 then (fun j' => Z i j' : Fin s → ℤ)
            else (fun j' => H i j' : Fin s → ℤ)) (r i))) := step2
    _ = ∑ r : Fin s → Fin 2, (Matrix.of (rowPick Z H r)).det :=
        Finset.sum_congr rfl fun r _ => step3 r

/-- **整除刚性（格点下界）**：若 `H` 的每个元素被 `2^N` 整除，且 `Z` 的 ℚ-秩
至多为 `R`，则 `det (Z + H)` 被 `2^(N * (s - R))` 整除。 -/
theorem det_add_divisible_of_rank_le {s : ℕ} (Z H : Matrix (Fin s) (Fin s) ℤ) (N R : ℕ)
    (hH : ∀ i j, (2 ^ N : ℤ) ∣ H i j)
    (hrank : Matrix.rank (Z.map (fun z => (z : ℚ))) ≤ R) :
    (2 ^ (N * (s - R)) : ℤ) ∣ (Z + H).det := by
  classical
  choose kf hk using hH
  rw [det_row_split s Z H]
  refine Finset.dvd_sum ?_
  intro r _
  -- T : rows taken from H (r i ≠ 0)
  set T : Finset (Fin s) := Finset.univ.filter (fun i => r i ≠ 0) with hT
  -- diagonal row-scaling factor and reduced matrix
  set d : Fin s → ℤ := fun i => if r i ≠ 0 then (2 : ℤ) ^ N else 1 with hd
  set M : Matrix (Fin s) (Fin s) ℤ :=
    Matrix.of (fun i j => if r i = 0 then Z i j else kf i j) with hM
  have hA : Matrix.of (rowPick Z H r) = Matrix.diagonal d * M := by
    funext i j
    rw [Matrix.of_apply, Matrix.diagonal_mul, hM, Matrix.of_apply, hd]
    by_cases h0 : r i = 0
    · simp [rowPick, h0]
    · simp [rowPick, h0, hk i j]
  have hterm : (Matrix.of (rowPick Z H r)).det = (2 ^ N) ^ T.card * M.det := by
    rw [hA, Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    have hprod : ∏ i : Fin s, d i = (2 ^ N) ^ T.card := by
      simp only [hd]
      rw [← Finset.prod_filter (fun i => r i ≠ 0) (fun _ => (2 : ℤ) ^ N)]
      rw [hT]
      exact Finset.prod_const _
    exact hprod
  by_cases hTR : s - R ≤ T.card
  · -- generic term: extract the factor 2^(N*(s-R))
    have hdiv : (2 ^ (N * (s - R)) : ℤ) ∣ (2 ^ N) ^ T.card := by
      rw [← pow_mul]
      have hexp : N * T.card = N * (s - R) + N * (T.card - (s - R)) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rw [hexp, pow_add]
      exact dvd_mul_right _ _
    rw [hterm]
    exact dvd_mul_of_dvd_left hdiv _
  · -- vanishing term: T.card < s - R, so M is singular by the rank bound
    have hzero : M.det = 0 := by
      by_contra hMdet
      -- cast to ℚ: det is nonzero there too
      have hdetQ : (M.map (fun z => (z : ℚ))).det ≠ 0 := by
        intro h0
        apply hMdet
        have h2 : (Int.castRingHom ℚ).mapMatrix M = M.map (fun z => (z : ℚ)) := rfl
        have h3 := (Int.castRingHom ℚ).map_det M
        rw [h2] at h3
        have h4 : (M.det : ℚ) = 0 := by
          have h5 : (M.det : ℚ) = (M.map (fun z => (z : ℚ))).det := by
            rw [← h3]
            simp [Int.castRingHom]
          rw [h5]
          exact h0
        exact_mod_cast h4
      -- rows of M over ℚ are linearly independent
      have hli : LinearIndependent ℚ (M.map (fun z => (z : ℚ))).row :=
        Matrix.linearIndependent_rows_of_det_ne_zero hdetQ
      set F : Finset (Fin s) := Tᶜ with hF
      -- restrict to rows indexed by F
      have hliF : LinearIndependent ℚ
          (((M.map (fun z => (z : ℚ))).submatrix
            (Subtype.val : F → Fin s) (id : Fin s → Fin s)).row) := by
        have h1 : LinearIndependent ℚ
            ((M.map (fun z => (z : ℚ))).row ∘ (Subtype.val : F → Fin s)) :=
          hli.comp (Subtype.val : F → Fin s) Subtype.val_injective
        exact h1
      have hrankF : ((M.map (fun z => (z : ℚ))).submatrix
          (Subtype.val : F → Fin s) (id : Fin s → Fin s)).rank = Fintype.card F :=
        LinearIndependent.rank_matrix hliF
      -- on rows in F, M agrees with Z
      have hsub_eq : (M.map (fun z => (z : ℚ))).submatrix
            (Subtype.val : F → Fin s) (id : Fin s → Fin s)
          = (Z.map (fun z => (z : ℚ))).submatrix
            (Subtype.val : F → Fin s) (id : Fin s → Fin s) := by
        funext i j
        simp only [Matrix.submatrix_apply, Matrix.map_apply, id_eq, hM, Matrix.of_apply]
        have hmem : r (i : Fin s) = 0 := by
          have hi : (i : Fin s) ∈ F := i.property
          simp only [hF, Finset.mem_compl, hT, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi
          push Not at hi
          exact hi
        simp [hmem]
      have hle : ((M.map (fun z => (z : ℚ))).submatrix
          (Subtype.val : F → Fin s) (id : Fin s → Fin s)).rank ≤ R := by
        rw [hsub_eq]
        exact le_trans (Matrix.rank_submatrix_le (Z.map (fun z => (z : ℚ)))
          (Subtype.val : F → Fin s) (id : Fin s → Fin s)) hrank
      rw [hrankF] at hle
      have hcardF : Fintype.card F = s - T.card := by
        rw [hF, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      rw [hcardF] at hle
      omega
    rw [hterm, hzero, mul_zero]
    exact dvd_zero _

/-- **整除刚性的绝对值推论**：在 `det (Z + H) ≠ 0` 时，
`2^(N * (s - R)) ≤ |det (Z + H)|`。 -/
theorem natAbs_det_ge_of_rank_le {s : ℕ} (Z H : Matrix (Fin s) (Fin s) ℤ) (N R : ℕ)
    (hH : ∀ i j, (2 ^ N : ℤ) ∣ H i j)
    (hrank : Matrix.rank (Z.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Z + H).det ≠ 0) :
    (2 ^ (N * (s - R)) : ℕ) ≤ (Z + H).det.natAbs := by
  have hd := det_add_divisible_of_rank_le Z H N R hH hrank
  have hpos : (0 : ℤ) < (2 ^ (N * (s - R)) : ℤ) := by positivity
  have hm : ((2 ^ (N * (s - R)) : ℤ)).natAbs = 2 ^ (N * (s - R)) := by
    exact_mod_cast Int.natAbs_of_nonneg hpos.le
  rw [← hm]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) ((Int.natAbs_dvd_natAbs).mpr hd)

end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.TightBudgetLink
import Mathlib.Tactic

namespace GoldbachATG

noncomputable section

/-!
# Goldbach 非零误差紧性（NonzeroErrorTight）

本模块闭合研究文档中的「开放前沿 2」：给出一个显式格点实例，误差矩阵非零、
格点秩严格小于总秩，并且真实秩预算取等。

取 `n = 4`，唯一的 Goldbach 行是 `p = 2`。把该行从格点部分转移到误差部分：
`T = {2}`，`Zi = genZi 4 T = 0`，`Ki = genKi 4 T` 是第 2 行的单位向量，
`A = genA 4 T = flattenInt 4` 的实化，`b = 1`、`q = 0`。于是贴近误差为 0；
由误差预算不等式与行支撑上界夹出 `goldbachCount 4 = 1`、`rank Ki = 1`，
从而 `rank Zi = 0 < 1` 且 `rank Zi + rank Ki = goldbachCount 4`。

本文件全部证明完整，不新增公理。
-/

/-- `n = 4` 的唯一 Goldbach 行下标 `p = 2`。 -/
def nonzero_error_row4 : Fin (4 + 1) := ⟨2, by norm_num⟩

/-- 从格点部分转移到误差部分的切分集 `{2}`。 -/
def nonzero_error_t4 : Finset (Fin (4 + 1)) := {nonzero_error_row4}

/-- **开放前沿 2 的非零误差紧实例**：在 `n = 4` 处构造 `Zi, Ki, A` 与
预算参数 `R = 0, K = 1`。误差矩阵 `Ki` 非零，格点秩 `R < goldbachCount 4`，
分解式与贴近性成立，并且真实秩满足 `rank Zi = R`、`rank Ki = K`、
`goldbachCount 4 = R + K`。 -/
theorem nonzero_error_tight_instance :
    ∃ (Zi Ki : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℤ)
      (A : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ) (R K : ℕ),
      Ki ≠ 0 ∧
      R < goldbachCount 4 ∧
      (∀ i j,
        A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
          ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p : Fin (4 + 1), ∑ q : Fin (4 + 1),
        (A p q - goldbachFlatten 4 p q) ^ 2 < 1) ∧
      Matrix.rank (Zi.map (fun z : ℤ => (z : ℝ))) = R ∧
      Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) = K ∧
      goldbachCount 4 = R + K := by
  classical
  let T : Finset (Fin (4 + 1)) := nonzero_error_t4
  let i0 : Fin (4 + 1) := nonzero_error_row4
  have hT : (T : Set (Fin (4 + 1))) ⊆ goldbachRowSet 4 := by
    intro p hp
    have hp_eq : p = i0 := by
      simpa [T, nonzero_error_t4] using hp
    subst p
    norm_num [goldbachRowSet, i0, nonzero_error_row4]
  have hTcard : T.card = 1 := by
    simp [T, nonzero_error_t4]
  have hgpos : 0 < goldbachCount 4 := by
    have hsubFin : T ⊆ goldbachRowSet 4 := Finset.coe_subset.mp hT
    have hcardle : T.card ≤ (goldbachRowSet 4).card := Finset.card_le_card hsubFin
    have hOneLe : 1 ≤ goldbachCount 4 := by
      rw [← goldbachRowSet_card_eq_goldbachCount 4]
      simpa [hTcard] using hcardle
    omega
  have hZzero : genZi 4 T = 0 := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      norm_num [T, genZi, genKi, nonzero_error_t4, nonzero_error_row4,
        flattenInt, goldbachFlatten, primeIndicator, mirror]
  have hZrank : Matrix.rank ((genZi 4 T).map (fun z : ℤ => (z : ℝ))) = 0 := by
    rw [hZzero]
    simp
  have hKne : genKi 4 T ≠ 0 := by
    intro hzero
    have hiT : i0 ∈ T := by
      simp [T, i0, nonzero_error_t4]
    have himirror : i0 = mirror 4 i0 := by
      apply Fin.ext
      norm_num [i0, nonzero_error_row4, mirror]
    have hentry : genKi 4 T i0 i0 = (1 : ℤ) := by
      unfold genKi
      rw [ite_eq_left ⟨hiT, himirror⟩]
    have hentry0 : genKi 4 T i0 i0 = 0 := by
      rw [hzero]
      simp
    rw [hentry] at hentry0
    norm_num at hentry0
  have hKle : Matrix.rank ((genKi 4 T).map (fun z : ℤ => (z : ℝ))) ≤ 1 := by
    calc
      Matrix.rank ((genKi 4 T).map (fun z : ℤ => (z : ℝ))) ≤ T.card := by
        refine Matrix.rank_le_card_of_support_subset _ T ?_
        intro p hp
        rw [Function.mem_support] at hp
        by_cases hpT : p ∈ T
        · exact Finset.mem_coe.mpr hpT
        · have hrow : ((genKi 4 T).map (fun z : ℤ => (z : ℝ))) p = 0 := by
            funext q
            simp [Matrix.map_apply, genKi, hpT]
          exact (hp hrow).elim
      _ = 1 := hTcard
  have hKpos : 0 < Matrix.rank ((genKi 4 T).map (fun z : ℤ => (z : ℝ))) :=
    tight_rank_pos_of_int_matrix_ne_zero (genKi 4 T) hKne
  have hKrank : Matrix.rank ((genKi 4 T).map (fun z : ℤ => (z : ℝ))) = 1 := by
    omega
  have hdecomp :
      ∀ i j : Fin (4 + 1),
        genA 4 T i j =
          ((genZi 4 T i j : ℤ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
            ((2 ^ 0 : ℕ) : ℝ) * ((genKi 4 T i j : ℤ) : ℝ) := by
    intro i j
    simp only [genA, Matrix.map_apply, genZi, genKi]
    push_cast
    ring
  have hclose :
      ∑ p : Fin (4 + 1), ∑ q : Fin (4 + 1),
        (genA 4 T p q - goldbachFlatten 4 p q) ^ 2 < 1 := by
    have hzero : ∀ p q : Fin (4 + 1), genA 4 T p q - goldbachFlatten 4 p q = 0 := by
      intro p q
      simp [genA, Matrix.map_apply, flattenInt_cast]
    simp [hzero]
  have hZle : Matrix.rank ((genZi 4 T).map (fun z : ℤ => (z : ℝ))) ≤ 0 := by
    rw [hZrank]
  have hg_le_one : goldbachCount 4 ≤ 1 := by
    have h := goldbachCount_error_tradeoff (n := 4) (b := 1) (q := 0)
      (R := 0) (K := 1) (genZi 4 T) (genKi 4 T) (genA 4 T)
      hdecomp hZle hKle hclose
    simpa using h
  have hg_one : goldbachCount 4 = 1 := by
    omega
  refine ⟨genZi 4 T, genKi 4 T, genA 4 T, 0, 1, hKne, ?_, hdecomp, hclose,
    hZrank, hKrank, hg_one⟩
  simpa using hgpos

end
end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Unordered
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# GoldbachATG.Spectral

矩阵不变量与 Goldbach 计数：对展平矩阵 `goldbachFlatten n`：

* `goldbachFlatten_apply_eq_one_iff`：矩阵元为 1 ⇔ `p + q = n` 且 `p, q` 均为素数；
* `goldbachFlatten_sq_entry`：矩阵元平方等于自身（0/1 值）；
* `goldbachSqSum_eq_goldbachCount`：所有矩阵元平方和等于 `goldbachCount n`；
* `goldbachFlatten_mul_self_diag`：`goldbachFlatten n * goldbachFlatten n` 的对角元为 `primeIndicator p * primeIndicator (n - p)`；
* `goldbachFlatten_mul_self_offdiag`：非对角元为 0（`M * M` 是对角矩阵）；
* `goldbachFlatten_mul_self_trace`：`trace (M * M) = goldbachCount n`；
* `goldbachCount_add_diag_eq_two_mul_unordered`：循环回无序计数。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Classical BigOperators

/-! ## 1. 矩阵元取值 -/

/-- `p + q = n` 且两者均为素数时矩阵元为 1，其余为 0。 -/
theorem goldbachFlatten_apply_eq_one_iff {n : ℕ} {p q : Fin (n + 1)} :
    goldbachFlatten n p q = 1 ↔
      (p : ℕ) + (q : ℕ) = n ∧ Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) := by
  unfold goldbachFlatten primeIndicator
  by_cases h : (p : ℕ) + (q : ℕ) = n
  · by_cases hp : Nat.Prime (p : ℕ) <;> by_cases hq : Nat.Prime (q : ℕ) <;>
      simp [h, hp, hq]
  · simp [h]

/-- 矩阵元只能是 0 或 1。 -/
theorem goldbachFlatten_entry_zero_or_one (n : ℕ) (p q : Fin (n + 1)) :
    goldbachFlatten n p q = 0 ∨ goldbachFlatten n p q = 1 := by
  unfold goldbachFlatten primeIndicator
  split_ifs <;> simp

/-- 0/1 值的平方等于自身。 -/
theorem goldbachFlatten_sq_entry (n : ℕ) (p q : Fin (n + 1)) :
    (goldbachFlatten n p q) ^ 2 = goldbachFlatten n p q := by
  rcases goldbachFlatten_entry_zero_or_one n p q with h | h <;> simp [h]

/-! ## 2. 行和 / 平方和 -/

/-- 行和：当 `p` 与 `n - p` 同为素数时等于 1，否则为 0。 -/
theorem goldbachFlatten_row_sum (n : ℕ) (p : Fin (n + 1)) :
    (∑ q : Fin (n + 1), goldbachFlatten n p q) =
      if Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) then (1 : ℝ) else 0 := by
  set q0 : Fin (n + 1) := ⟨n - (p : ℕ), by have h := p.2; omega⟩ with hq0
  have hsum : (∑ q : Fin (n + 1), goldbachFlatten n p q) = goldbachFlatten n p q0 := by
    apply Finset.sum_eq_single q0
    · intro q _ hq
      have hne : (q : ℕ) ≠ n - (p : ℕ) := by
        intro h; apply hq; exact Fin.ext h
      have hpq : (p : ℕ) + (q : ℕ) ≠ n := by omega
      simp [goldbachFlatten, hpq]
    · intro h; exact absurd (Finset.mem_univ q0) h
  rw [hsum, hq0]
  unfold goldbachFlatten primeIndicator
  have hpadd : (p : ℕ) + (n - (p : ℕ)) = n := by have h := p.2; omega
  by_cases hprime : Nat.Prime (p : ℕ) <;> by_cases hcomp : Nat.Prime (n - (p : ℕ)) <;>
    simp [hpadd, hprime, hcomp]

/-- 行和的求和等于 `goldbachCount n`（行和为 0 或 1 的实数）。 -/
theorem sum_goldbachFlatten_row_sum (n : ℕ) :
    (∑ p : Fin (n + 1),
      (if Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) then (1 : ℝ) else 0)) =
      (goldbachCount n : ℝ) := by
  have hrows : (∑ p : Fin (n + 1),
      (if Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) then (1 : ℝ) else 0)) =
      ∑ p : Fin (n + 1), if p ∈ goldbachRowSet n then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    have hmem : p ∈ goldbachRowSet n ↔
        Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) := by
      simp [goldbachRowSet]
    by_cases h : p ∈ goldbachRowSet n
    · simp [h, hmem.mp h]
    · have h' : ¬ (Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ))) := fun hh => h (hmem.mpr hh)
      simp [h, h']
  rw [hrows, Finset.sum_boole]
  simp [goldbachCount_eq_goldbachRowSet_card n]

/-- 所有矩阵元平方之和等于有序 Goldbach 计数。 -/
theorem goldbachSqSum_eq_goldbachCount (n : ℕ) :
    (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (goldbachFlatten n p q) ^ 2) =
      (goldbachCount n : ℝ) := by
  calc (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (goldbachFlatten n p q) ^ 2)
      = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), goldbachFlatten n p q := by
        simp only [goldbachFlatten_sq_entry]
    _ = ∑ p : Fin (n + 1),
          (if Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) then (1 : ℝ) else 0) := by
        simp only [goldbachFlatten_row_sum]
    _ = (goldbachCount n : ℝ) := sum_goldbachFlatten_row_sum n

/-! ## 3. 平方矩阵 `M * M` 的对角线与迹 -/

/-- `M * M` 的 `(p, p)` 对角元：当 `p` 与 `n - p` 同为素数时为 1，否则为 0。 -/
theorem goldbachFlatten_mul_self_diag (n : ℕ) (p : Fin (n + 1)) :
    (goldbachFlatten n * goldbachFlatten n) p p =
      primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) := by
  rw [Matrix.mul_apply]
  set r0 : Fin (n + 1) := ⟨n - (p : ℕ), by have h := p.2; omega⟩ with hr0
  have hsum : (∑ r : Fin (n + 1), goldbachFlatten n p r * goldbachFlatten n r p) =
      goldbachFlatten n p r0 * goldbachFlatten n r0 p := by
    apply Finset.sum_eq_single r0
    · intro r _ hr
      have hne : (r : ℕ) ≠ n - (p : ℕ) := by
        intro h; apply hr; exact Fin.ext h
      have h1 : (p : ℕ) + (r : ℕ) ≠ n := by omega
      simp [goldbachFlatten, h1]
    · intro h; exact absurd (Finset.mem_univ r0) h
  rw [hsum]
  have hpadd : (p : ℕ) + (n - (p : ℕ)) = n := by have h := p.2; omega
  have h2add : (n - (p : ℕ)) + (p : ℕ) = n := by omega
  have h1 : goldbachFlatten n p r0 = primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) := by
    unfold goldbachFlatten
    simp only [hpadd, hr0]
    simp
  have h2 : goldbachFlatten n r0 p = primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) := by
    unfold goldbachFlatten
    simp only [h2add, hr0]
    simp [mul_comm]
  rw [h1, h2]
  have h01 : primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) = 0 ∨
      primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) = 1 := by
    unfold primeIndicator
    split_ifs <;> simp
  rcases h01 with h | h <;> simp [h]

/-- 非对角元为 0：`M * M` 是对角矩阵。 -/
theorem goldbachFlatten_mul_self_offdiag {n : ℕ} {p q : Fin (n + 1)} (hpq : p ≠ q) :
    (goldbachFlatten n * goldbachFlatten n) p q = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h1 : (p : ℕ) + (r : ℕ) = n
  · by_cases h2 : (r : ℕ) + (q : ℕ) = n
    · have hp : (p : ℕ) = n - (r : ℕ) := by omega
      have hq : (q : ℕ) = n - (r : ℕ) := by omega
      have hpq' : (p : ℕ) = (q : ℕ) := by omega
      exact absurd (Fin.ext hpq') hpq
    · simp [goldbachFlatten, h2]
  · simp [goldbachFlatten, h1]

/-- `M * M` 的迹等于 `goldbachCount n`。 -/
theorem goldbachFlatten_mul_self_trace (n : ℕ) :
    Matrix.trace (goldbachFlatten n * goldbachFlatten n) = (goldbachCount n : ℝ) := by
  rw [Matrix.trace]
  have hdiag : ∀ p : Fin (n + 1),
      Matrix.diag (goldbachFlatten n * goldbachFlatten n) p =
        primeIndicator (p : ℕ) * primeIndicator (n - (p : ℕ)) := by
    intro p
    simp only [Matrix.diag_apply]
    exact goldbachFlatten_mul_self_diag n p
  calc (∑ p : Fin (n + 1), Matrix.diag (goldbachFlatten n * goldbachFlatten n) p)
      = ∑ p : Fin (n + 1),
          (if Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hdiag p]
        unfold primeIndicator
        by_cases hp : Nat.Prime (p : ℕ) <;> by_cases hq : Nat.Prime (n - (p : ℕ)) <;>
          simp [hp, hq]
    _ = (goldbachCount n : ℝ) := sum_goldbachFlatten_row_sum n

/-! ## 4. 迹与对角计数 -/

/-- 有限集指示函数的 `Fin` 求和公式：若 `S ⊆ {0,…,n}`，则指示函数之和等于 `S.card`。 -/
theorem sum_fin_indicator_le {n : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, m ≤ n) :
    (∑ p : Fin (n + 1), (if (p : ℕ) ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => if m ∈ S then (1 : ℝ) else 0) (n + 1)]
  rw [Finset.sum_boole]
  have hfilt : (Finset.range (n + 1)).filter (fun m : ℕ => m ∈ S) = S := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨Nat.lt_succ_of_le (hS m h), h⟩
  rw [hfilt]

/-- 对角集成员刻画：`p` 与 `n - p` 同为素数且 `p = n - p`。 -/
theorem mem_goldbachDiagIndexSet {n m : ℕ} :
    m ∈ goldbachDiagIndexSet n ↔
      Nat.Prime m ∧ Nat.Prime (n - m) ∧ m = n - m := by
  unfold goldbachDiagIndexSet
  rw [Finset.mem_filter]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩
    rcases mem_goldbachIndexSet.mp h1 with ⟨_, hp, hq⟩
    exact ⟨hp, hq, h2⟩
  · intro h
    refine ⟨(mem_goldbachIndexSet).mpr ?_, h.2.2⟩
    refine ⟨?_, h.1, h.2.1⟩
    omega

/-- 展平矩阵的迹等于对角表示数（至多 1，即 `n = 2p` 且 `p` 素数的情形）。 -/
theorem goldbachFlatten_trace (n : ℕ) :
    Matrix.trace (goldbachFlatten n) = (goldbachDiagCount n : ℝ) := by
  rw [Matrix.trace]
  have hdiag : ∀ p : Fin (n + 1), Matrix.diag (goldbachFlatten n) p =
      if Nat.Prime (p : ℕ) ∧ (p : ℕ) = n - (p : ℕ) then (1 : ℝ) else 0 := by
    intro p
    simp only [Matrix.diag_apply]
    unfold goldbachFlatten primeIndicator
    have heq : ((p : ℕ) = n - (p : ℕ)) ↔ ((p : ℕ) + (p : ℕ) = n) := by omega
    by_cases h : (p : ℕ) + (p : ℕ) = n
    · have he : n - (p : ℕ) = (p : ℕ) := by omega
      rw [ite_eq_left h, he]
      by_cases hp : Nat.Prime (p : ℕ)
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, rfl⟩]
        norm_num
      · rw [ite_eq_right hp, ite_eq_right (fun hh => hp hh.1)]
        norm_num
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (heq.mp hh.2))]
  calc (∑ p : Fin (n + 1), Matrix.diag (goldbachFlatten n) p)
      = ∑ p : Fin (n + 1),
          (if Nat.Prime (p : ℕ) ∧ (p : ℕ) = n - (p : ℕ) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hdiag p]
    _ = ∑ p : Fin (n + 1),
          (if (p : ℕ) ∈ goldbachDiagIndexSet n then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        have hmem : (p : ℕ) ∈ goldbachDiagIndexSet n ↔
            Nat.Prime (p : ℕ) ∧ (p : ℕ) = n - (p : ℕ) := by
          rw [mem_goldbachDiagIndexSet]
          constructor
          · intro h; exact ⟨h.1, h.2.2⟩
          · intro h
            have hprime : Nat.Prime (n - (p : ℕ)) := by
              rw [← h.2]; exact h.1
            exact ⟨h.1, hprime, h.2⟩
        by_cases h : Nat.Prime (p : ℕ) ∧ (p : ℕ) = n - (p : ℕ)
        · rw [ite_eq_left h, ite_eq_left (hmem.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun hh => h (hmem.mp hh))]
    _ = (goldbachDiagCount n : ℝ) := by
        rw [sum_fin_indicator_le]
        · rfl
        · intro m hm
          have h := mem_goldbachDiagIndexSet.mp hm
          rw [h.2.2]
          exact Nat.sub_le n m

/-- 迹的链式恒等式：`有序计数 + 对角计数 = 2 * 无序计数`。 -/
theorem goldbachCount_add_diag_eq_two_mul_unordered (n : ℕ) :
    goldbachCount n + goldbachDiagCount n = 2 * goldbachUnorderedCount n :=
  goldbachCount_add_diag n

/-- 迹恒等式的实数形式：`trace M + trace (M*M) = 2 * 无序计数`。 -/
theorem goldbachFlatten_trace_add_mul_self_trace (n : ℕ) :
    Matrix.trace (goldbachFlatten n) + Matrix.trace (goldbachFlatten n * goldbachFlatten n) =
      (2 * goldbachUnorderedCount n : ℝ) := by
  rw [goldbachFlatten_trace, goldbachFlatten_mul_self_trace]
  have h : (goldbachCount n : ℝ) + (goldbachDiagCount n : ℝ) =
      (2 * goldbachUnorderedCount n : ℝ) := by
    exact_mod_cast (goldbachCount_add_diag n)
  linarith

/-! ## 5. 展平矩阵的整数版本（`flattenInt`）

这三个结果原先放在 `GridGoldbach`，为了让 `DivisibleRank`（格点相图）只依赖
`Spectral` 而不形成 import 环，挪到本模块（只依赖展平矩阵的 0/1 值与素数行集合）。 -/

/-- 展平矩阵的 ℤ 版本：与 `goldbachFlatten n` 同构 0/1 指标的整数矩阵。 -/
noncomputable def flattenInt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j => if goldbachFlatten n i j = 1 then (1 : ℤ) else 0

/-- `flattenInt` 的实数化就是展平矩阵。 -/
theorem flattenInt_cast (n : ℕ) (i j : Fin (n + 1)) :
    ((flattenInt n i j : ℤ) : ℝ) = goldbachFlatten n i j := by
  classical
  rcases goldbachFlatten_entry_zero_or_one n i j with h0 | h1
  · simp [flattenInt, h0]
  · simp [flattenInt, h1]

/-- `flattenInt` 的 ℚ 化秩不超过 `goldbachCount n`：非零行都落在素数行集合里
（与 `rank_le_card_goldbachRowSet` 同一论证，域换成 ℚ）。 -/
theorem rank_flattenInt_le (n : ℕ) :
    Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) ≤ goldbachCount n := by
  classical
  rw [← goldbachRowSet_card_eq_goldbachCount]
  refine Matrix.rank_le_card_of_support_subset
    ((flattenInt n).map (fun z => (z : ℚ))) (goldbachRowSet n) ?_
  intro p hp
  rw [Function.mem_support] at hp
  simp only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnot
  apply hp
  funext q
  show (((if goldbachFlatten n p q = 1 then (1 : ℤ) else 0) : ℤ) : ℚ) = 0
  by_cases heq : goldbachFlatten n p q = 1
  · exfalso
    have hmem := goldbachFlatten_apply_eq_one_iff.mp heq
    have hnpeq : n - (p : ℕ) = (q : ℕ) := by omega
    exact hnot ⟨hmem.2.1, hnpeq ▸ hmem.2.2⟩
  · simp [heq]

end GoldbachATG

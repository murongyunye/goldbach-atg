/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Convolution

/-!
# GoldbachATG.Rank

Goldbach 展平矩阵 `goldbachFlatten n` 的秩定理：

* 展平矩阵关于转置对称：`goldbachFlatten_transpose`；
* 非零行恰好是 `p` 与 `n - p` 同为素数的下标 `p`：
  `goldbachFlatten_row_eq_zero_iff`；
* 每一条非零行恰是一个标准基向量，因此非零行线性无关；
* 非零行指标集 `goldbachRowSet n` 的基数等于 `goldbachCount n`；
* 核心等式：`Matrix.rank (goldbachFlatten n) = goldbachCount n`；
* 正性、零性与 Goldbach 表示的等价刻画，以及列秩=行秩。

本文件全部定理均已闭合证明，不新增公理。
-/

namespace GoldbachATG

open scoped Classical

/-! ## 1. 非零行指标集 -/

/-- 非零行指标集：`p ∈ 0..n` 且 `p` 与 `n - p` 均为素数。 -/
def goldbachRowSet (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun p : Fin (n + 1) =>
    Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)))

/-- 按自然数下标的 Goldbach 素数对集合（来自卷积计数）。 -/
def goldbachIndexSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))

/-- `goldbachRowSet n` 与自然数下标集合等势。 -/
theorem goldbachRowSet_card_eq_indexSet (n : ℕ) :
    (goldbachRowSet n).card = (goldbachIndexSet n).card := by
  classical
  symm
  refine Finset.card_bij
    (fun (p : ℕ) (hp : p ∈ goldbachIndexSet n) => (⟨p, ?_⟩ : Fin (n + 1))) ?_ ?_ ?_
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  · intro p hp
    have hcond := (Finset.mem_filter.mp hp).2
    simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcond
  · intro p₁ _ p₂ _ h
    exact congrArg Fin.val h
  · intro q hq
    have hq_cond := (Finset.mem_filter.mp hq).2
    have hq_range : (q : ℕ) < n + 1 := q.2
    refine ⟨(q : ℕ), ?_, ?_⟩
    · simp only [goldbachIndexSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨hq_range, hq_cond⟩
    · exact Fin.ext rfl

/-- 非零行指标集的基数等于 `goldbachCount n`。 -/
theorem goldbachRowSet_card_eq_goldbachCount (n : ℕ) :
    (goldbachRowSet n).card = goldbachCount n := by
  rw [goldbachRowSet_card_eq_indexSet]
  unfold goldbachIndexSet
  rw [← goldbachConv_eq_card_filter, goldbachConv_eq_goldbachCount]

/-- 别名：有序 Goldbach 表示数等于非零行指标集的大小。 -/
theorem goldbachCount_eq_goldbachRowSet_card (n : ℕ) :
    goldbachCount n = (goldbachRowSet n).card :=
  (goldbachRowSet_card_eq_goldbachCount n).symm

/-! ## 2. 行刻画 -/

/-- 对素数对 `(p, n - p)`，行 `p` 仅在列 `n - p` 处为 1，其余为 0。 -/
theorem goldbachFlatten_apply_prime {n : ℕ} {p : Fin (n + 1)}
    (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (n - (p : ℕ))) (q : Fin (n + 1)) :
    goldbachFlatten n p q = if (q : ℕ) = n - (p : ℕ) then (1 : ℝ) else 0 := by
  have hp_le : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
  unfold goldbachFlatten
  by_cases h : (q : ℕ) = n - (p : ℕ)
  · have hsum : (p : ℕ) + (q : ℕ) = n := by omega
    have hpadd : (p : ℕ) + (n - (p : ℕ)) = n := by omega
    simp only [↓reduceIte, h, hpadd,
      primeIndicator_eq_one_iff.mpr hp, primeIndicator_eq_one_iff.mpr hq, mul_one]
  · have hsum : ¬ ((p : ℕ) + (q : ℕ) = n) := by omega
    simp only [↓reduceIte, hsum, h]

/-- 行形式：对素数对 `(p, n - p)`，行 `p` 仅在列 `n - p` 处为 1，其余为 0。 -/
theorem goldbachFlatten_row_apply_prime {n : ℕ} {p : Fin (n + 1)}
    (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (n - (p : ℕ))) (q : Fin (n + 1)) :
    (goldbachFlatten n).row p q = if (q : ℕ) = n - (p : ℕ) then (1 : ℝ) else 0 :=
  goldbachFlatten_apply_prime hp hq q

/-- 第 `p` 行全零当且仅当 `p` 与 `n - p` 不全为素数。 -/
theorem goldbachFlatten_row_eq_zero_iff {n : ℕ} (p : Fin (n + 1)) :
    (goldbachFlatten n).row p = 0 ↔
      ¬ (Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ))) := by
  classical
  constructor
  · rintro hrow ⟨hp, hq⟩
    have hp_le : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
    let q : Fin (n + 1) := ⟨n - (p : ℕ), by omega⟩
    have h : (goldbachFlatten n).row p q = 0 := congrFun hrow q
    have h1 : (goldbachFlatten n).row p q = 1 := by
      rw [goldbachFlatten_row_apply_prime hp hq q]
      simp [q]
    rw [h1] at h
    norm_num at h
  · intro hnot
    funext q
    by_contra hne
    have hpr := goldbachFlatten_apply_ne_zero hne
    have hq_eq : (q : ℕ) = n - (p : ℕ) := by omega
    exact hnot ⟨hpr.1, by rw [← hq_eq]; exact hpr.2.1⟩

/-- 若 `p` 与 `n - p` 同为素数，则第 `p` 行是列 `n - p` 处的标准基向量。 -/
theorem goldbachFlatten_row_eq_single {n : ℕ} {p : Fin (n + 1)}
    (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (n - (p : ℕ))) :
    (goldbachFlatten n).row p =
      Pi.single (⟨n - (p : ℕ), by omega⟩ : Fin (n + 1)) (1 : ℝ) := by
  funext q
  rw [goldbachFlatten_row_apply_prime hp hq q]
  by_cases h : q = (⟨n - (p : ℕ), by omega⟩ : Fin (n + 1))
  · subst h
    simp
  · have hne : (q : ℕ) ≠ n - (p : ℕ) := fun hh => h (Fin.ext hh)
    simp [hne, h]

/-! ## 3. 非零行的线性无关性与秩下界 -/

/-- 非零行指标集上的行族线性无关：每条非零行是互异的标准基向量。 -/
theorem goldbachRowSet_rows_linearIndependent (n : ℕ) :
    LinearIndependent ℝ
      (fun p : {p : Fin (n + 1) // p ∈ goldbachRowSet n} =>
        (goldbachFlatten n).row p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : Nat.Prime (i.1 : ℕ) ∧ Nat.Prime (n - (i.1 : ℕ)) :=
    (Finset.mem_filter.mp i.2).2
  let q0 : Fin (n + 1) := ⟨n - (i.1 : ℕ), by
    have hle : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.mp i.1.2
    omega⟩
  have heval := congrFun hg q0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hrow_i : (goldbachFlatten n).row i.1 q0 = 1 := by
    rw [goldbachFlatten_row_apply_prime hi.1 hi.2 q0]
    simp [q0]
  have hrow_ne : ∀ j : {p : Fin (n + 1) // p ∈ goldbachRowSet n}, j ≠ i →
      (goldbachFlatten n).row j.1 q0 = 0 := by
    intro j hji
    have hj : Nat.Prime (j.1 : ℕ) ∧ Nat.Prime (n - (j.1 : ℕ)) :=
      (Finset.mem_filter.mp j.2).2
    rw [goldbachFlatten_row_apply_prime hj.1 hj.2 q0]
    have hne : ¬ ((q0 : ℕ) = n - (j.1 : ℕ)) := by
      intro h
      have hi_le : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.mp i.1.2
      have hj_le : (j.1 : ℕ) ≤ n := Nat.lt_succ_iff.mp j.1.2
      simp only [q0] at h
      have hv : (i.1 : ℕ) = (j.1 : ℕ) := by omega
      exact hji (Subtype.ext (Fin.ext hv.symm))
    simp [hne]
  have hsum : ∑ j : {p : Fin (n + 1) // p ∈ goldbachRowSet n},
      g j * (goldbachFlatten n).row j.1 q0 = g i := by
    rw [Finset.sum_eq_single i]
    · simp only [hrow_i, mul_one]
    · intro j _ hji
      simp only [hrow_ne j hji, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [hsum] at heval
  exact heval

/-- 非零行数量给出秩下界。 -/
theorem card_goldbachRowSet_le_rank (n : ℕ) :
    (goldbachRowSet n).card ≤ Matrix.rank (goldbachFlatten n) := by
  classical
  let v : {p : Fin (n + 1) // p ∈ goldbachRowSet n} → (Fin (n + 1) → ℝ) :=
    fun p => (goldbachFlatten n).row p.1
  have hli : LinearIndependent ℝ v := goldbachRowSet_rows_linearIndependent n
  have hspan : Submodule.span ℝ (Set.range v) ≤
      Submodule.span ℝ (Set.range (goldbachFlatten n).row) := by
    apply Submodule.span_mono
    rintro x ⟨p, rfl⟩
    exact ⟨p.1, rfl⟩
  have hfin_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
      (goldbachRowSet n).card := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_coe (goldbachRowSet n)
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (goldbachFlatten n).row)) :=
    Submodule.finrank_mono hspan
  have hrank : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (goldbachFlatten n).row)) =
      Matrix.rank (goldbachFlatten n) := Matrix.finrank_span_range_row _
  rw [hfin_v, hrank] at hle
  exact hle

/-! ## 4. 秩上界与精确秩 -/

/-- 所有非零行都落在 `goldbachRowSet n` 中，故秩不超过其基数。 -/
theorem rank_le_card_goldbachRowSet (n : ℕ) :
    Matrix.rank (goldbachFlatten n) ≤ (goldbachRowSet n).card := by
  classical
  refine Matrix.rank_le_card_of_support_subset (goldbachFlatten n) (goldbachRowSet n) ?_
  intro p hp
  rw [Function.mem_support] at hp
  simp only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnot
  exact hp ((goldbachFlatten_row_eq_zero_iff p).mpr hnot)

/-- 秩等于非零行指标集的基数。 -/
theorem rank_goldbachFlatten_eq_card (n : ℕ) :
    Matrix.rank (goldbachFlatten n) = (goldbachRowSet n).card :=
  le_antisymm (rank_le_card_goldbachRowSet n) (card_goldbachRowSet_le_rank n)

/-- 核心定理：`goldbachFlatten n` 的秩等于有序 Goldbach 表示数 `goldbachCount n`。 -/
theorem rank_goldbachFlatten (n : ℕ) :
    Matrix.rank (goldbachFlatten n) = goldbachCount n := by
  rw [rank_goldbachFlatten_eq_card, goldbachRowSet_card_eq_goldbachCount]

/-- `goldbachCount` 与秩的别名（反向陈述）。 -/
theorem goldbachCount_eq_rank (n : ℕ) :
    goldbachCount n = Matrix.rank (goldbachFlatten n) :=
  (rank_goldbachFlatten n).symm

/-! ## 5. 转置对称性与正性/零性刻画 -/

/-- 展平矩阵关于转置对称。 -/
theorem goldbachFlatten_transpose (n : ℕ) :
    (goldbachFlatten n).transpose = goldbachFlatten n := by
  ext p q
  simp only [Matrix.transpose_apply, goldbachFlatten]
  by_cases h : (p : ℕ) + (q : ℕ) = n
  · have h' : (q : ℕ) + (p : ℕ) = n := by omega
    simp [h, h', mul_comm]
  · have h' : ¬ ((q : ℕ) + (p : ℕ) = n) := by omega
    simp [h, h']

/-- 秩为正 ⇔ `n` 是 Goldbach 和。 -/
theorem goldbachFlatten_rank_pos_iff {n : ℕ} :
    0 < Matrix.rank (goldbachFlatten n) ↔ IsGoldbachSum n := by
  rw [rank_goldbachFlatten, goldbachCount_pos_iff]

/-- `rank_goldbachFlatten_pos_iff` 别名。 -/
theorem rank_goldbachFlatten_pos_iff {n : ℕ} :
    0 < Matrix.rank (goldbachFlatten n) ↔ IsGoldbachSum n :=
  goldbachFlatten_rank_pos_iff

/-- 秩为零 ⇔ `n` 不是 Goldbach 和。 -/
theorem goldbachFlatten_rank_zero_iff_not {n : ℕ} :
    Matrix.rank (goldbachFlatten n) = 0 ↔ ¬ IsGoldbachSum n := by
  constructor
  · intro h hass
    have hpos : 0 < Matrix.rank (goldbachFlatten n) :=
      goldbachFlatten_rank_pos_iff.mpr hass
    omega
  · intro hnot
    by_contra hne
    exact hnot (goldbachFlatten_rank_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- 列秩等于行秩（转置不改变矩阵秩）。 -/
theorem goldbachFlatten_col_rank_eq_row_rank (n : ℕ) :
    Matrix.rank (goldbachFlatten n).transpose = Matrix.rank (goldbachFlatten n) :=
  Matrix.rank_transpose _

end GoldbachATG

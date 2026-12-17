/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Rank

/-!
# GoldbachATG.LocalSupport

ATG「局部限制」接口：把 Goldbach 展平矩阵限制到任意行/列集合 `S ⊆ Fin (n+1)` 上，
证明局部子矩阵 `goldbachBlock n S` 的秩恰好等于 `S` 内「自身与镜像 `n - p` 同在 `S`
且同为素数」的行数。

主要结果：
* `mirror`（`p ↦ n - p`）是 `Fin (n+1)` 上的对合，`mirror_involutive`；
* `goldbachBlock_row_eq_zero_of_not_mem`：不在局部素数行集合中的行在子矩阵上全零；
* `goldbachBlock_row_apply_prime`：局部素数行的子矩阵行是标准基向量；
* `localPrimeRows_rows_linearIndependent`：局部素数行两两线性无关；
* `rank_goldbachBlock_local`：局部限制的精确秩公式
  `Matrix.rank (goldbachBlock n S) = (localPrimeRows n S).card`；
* `localPrimeRows_univ` 与 `rank_goldbachBlock_univ`：取 `S = univ` 时回到全矩阵秩公式。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Classical

/-! ## 1. 镜像对合 -/

/-- 镜像：`p ↦ n - p`，把 `Fin (n+1)` 中下标映射到其补数。 -/
def mirror (n : ℕ) (p : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - (p : ℕ), by have h := p.2; omega⟩

@[simp]
theorem mirror_val (n : ℕ) (p : Fin (n + 1)) : (mirror n p : ℕ) = n - (p : ℕ) := rfl

/-- 镜像是对合。 -/
theorem mirror_involutive (n : ℕ) : Function.Involutive (mirror n) := by
  intro p
  apply Fin.ext
  simp only [mirror_val]
  have h := p.2
  omega

/-- `q = mirror n p` 与数论等式 `q = n - p` 等价。 -/
theorem eq_mirror_iff (n : ℕ) (p q : Fin (n + 1)) :
    q = mirror n p ↔ (q : ℕ) = n - (p : ℕ) := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Fin.ext
    simp only [mirror_val]
    exact h

/-- 镜像不动点恰是 `2 * p = n`。 -/
theorem mirror_fixed_iff (n : ℕ) (p : Fin (n + 1)) :
    mirror n p = p ↔ 2 * (p : ℕ) = n := by
  constructor
  · intro h
    have hv : (mirror n p : ℕ) = (p : ℕ) := congrArg Fin.val h
    simp only [mirror_val] at hv
    have hp := p.2
    omega
  · intro h
    apply Fin.ext
    simp only [mirror_val]
    have hp := p.2
    omega

/-! ## 2. 局部素数行集合 -/

/-- 局部素数行集合：`p ∈ S`、`p` 与 `n - p` 均为素数、且镜像 `n - p` 也在 `S` 中。 -/
def localPrimeRows (n : ℕ) (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  S.filter (fun p => Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) ∧ mirror n p ∈ S)

theorem mem_localPrimeRows {n : ℕ} {S : Finset (Fin (n + 1))} {p : Fin (n + 1)} :
    p ∈ localPrimeRows n S ↔
      p ∈ S ∧ Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) ∧ mirror n p ∈ S := by
  simp only [localPrimeRows, Finset.mem_filter]

/-- 局部素数行集合对镜像封闭。 -/
theorem mirror_mem_localPrimeRows {n : ℕ} {S : Finset (Fin (n + 1))}
    {p : Fin (n + 1)} (hp : p ∈ localPrimeRows n S) :
    mirror n p ∈ localPrimeRows n S := by
  have h := mem_localPrimeRows.mp hp
  have hreturn : mirror n (mirror n p) = p := mirror_involutive n p
  rw [mem_localPrimeRows]
  refine ⟨h.2.2.2, h.2.2.1, ?_, ?_⟩
  · -- `n - (mirror n p : ℕ) = p`
    have hsub : (n - (mirror n p : ℕ)) = (p : ℕ) := by
      rw [mirror_val]
      have hp := p.2
      omega
    rw [hsub]
    exact h.2.1
  · rw [hreturn]; exact h.1

/-! ## 3. 局部子矩阵 -/

/-- 将 Goldbach 展平矩阵限制到行集合 `S`、列集合 `S` 上的子矩阵。 -/
noncomputable def goldbachBlock (n : ℕ) (S : Finset (Fin (n + 1))) :
    Matrix {p : Fin (n + 1) // p ∈ S} {q : Fin (n + 1) // q ∈ S} ℝ :=
  (goldbachFlatten n).submatrix (fun x => x.1) (fun y => y.1)

@[simp]
theorem goldbachBlock_apply (n : ℕ) (S : Finset (Fin (n + 1)))
    (x : {p : Fin (n + 1) // p ∈ S}) (y : {q : Fin (n + 1) // q ∈ S}) :
    goldbachBlock n S x y = goldbachFlatten n x.val y.val := rfl

/-- 不在局部素数行集合中的行，在子矩阵上全零。 -/
theorem goldbachBlock_row_eq_zero_of_not_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    {x : {p : Fin (n + 1) // p ∈ S}} (hx : x.val ∉ localPrimeRows n S) :
    (goldbachBlock n S).row x = 0 := by
  funext y
  rw [Matrix.row_apply]
  by_contra hne
  have hne' : goldbachFlatten n x.val y.val ≠ 0 := hne
  obtain ⟨hp, hq, hsum⟩ := goldbachFlatten_apply_ne_zero hne'
  have hq' : Nat.Prime (n - (x.val : ℕ)) := by
    have hxle : (x.val : ℕ) ≤ n := Nat.lt_succ_iff.mp x.val.2
    have : (n - (x.val : ℕ)) = (y.val : ℕ) := by omega
    rw [this]; exact hq
  have hmirror : mirror n x.val = y.val := by
    apply Fin.ext
    simp only [mirror_val]
    have hxle : (x.val : ℕ) ≤ n := Nat.lt_succ_iff.mp x.val.2
    omega
  have hmem : x.val ∈ localPrimeRows n S := by
    rw [mem_localPrimeRows]
    refine ⟨x.2, hp, hq', ?_⟩
    rw [hmirror]; exact y.2
  exact hx hmem

/-- 局部素数行的子矩阵行是镜像列上的标准基向量。 -/
theorem goldbachBlock_row_apply_prime {n : ℕ} {S : Finset (Fin (n + 1))}
    {x : {p : Fin (n + 1) // p ∈ S}}
    (hp : Nat.Prime (x.val : ℕ)) (hq : Nat.Prime (n - (x.val : ℕ)))
    (y : {q : Fin (n + 1) // q ∈ S}) :
    (goldbachBlock n S).row x y =
      if y.val = mirror n x.val then (1 : ℝ) else 0 := by
  rw [Matrix.row_apply, goldbachBlock_apply,
    goldbachFlatten_apply_prime hp hq y.val]
  by_cases h : y.val = mirror n x.val
  · simp [h]
  · have hv : ¬ ((y.val : ℕ)) = n - (x.val : ℕ) := fun hv =>
      h ((eq_mirror_iff n x.val y.val).mpr hv)
    simp [h, hv]

/-! ## 4. 局部素数行的线性无关性 -/

/-- 局部素数行族线性无关：每行在镜像列上的取值构成单位矩阵。 -/
theorem localPrimeRows_rows_linearIndependent (n : ℕ) (S : Finset (Fin (n + 1))) :
    LinearIndependent ℝ
      (fun p : {p : Fin (n + 1) // p ∈ localPrimeRows n S} =>
        (goldbachBlock n S).row ⟨p.1, (mem_localPrimeRows.mp p.2).1⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : i.1 ∈ localPrimeRows n S := i.2
  have hi_cond := mem_localPrimeRows.mp hi
  let col : {q : Fin (n + 1) // q ∈ S} := ⟨mirror n i.1, hi_cond.2.2.2⟩
  have heval := congrFun hg col
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hrow_i :
      (goldbachBlock n S).row ⟨i.1, hi_cond.1⟩ col = 1 := by
    rw [goldbachBlock_row_apply_prime (S := S) hi_cond.2.1 hi_cond.2.2.1 col]
    simp [col]
  have hrow_ne :
      ∀ j : {p : Fin (n + 1) // p ∈ localPrimeRows n S}, j ≠ i →
        (goldbachBlock n S).row ⟨j.1, (mem_localPrimeRows.mp j.2).1⟩ col = 0 := by
    intro j hji
    have hj := mem_localPrimeRows.mp j.2
    rw [goldbachBlock_row_apply_prime (S := S) hj.2.1 hj.2.2.1 col]
    have hne : ¬ (col.val = mirror n j.1) := by
      intro h
      have hji_val : (i.1 : ℕ) = (j.1 : ℕ) := by
        have hval : (mirror n i.1 : ℕ) = (mirror n j.1 : ℕ) :=
          congrArg Fin.val h
        simp only [mirror_val] at hval
        have hi_le := Nat.lt_succ_iff.mp i.1.2
        have hj_le := Nat.lt_succ_iff.mp j.1.2
        omega
      have hidx : i = j := Subtype.ext (Fin.ext hji_val)
      exact hji hidx.symm
    simp [hne]
  have hsum :
      ∑ j : {p : Fin (n + 1) // p ∈ localPrimeRows n S},
        g j * (goldbachBlock n S).row ⟨j.1, (mem_localPrimeRows.mp j.2).1⟩ col = g i := by
    rw [Finset.sum_eq_single i]
    · simp only [hrow_i, mul_one]
    · intro j _ hji
      simp only [hrow_ne j hji, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [hsum] at heval
  exact heval

/-- 局部素数行数给出局部秩下界。 -/
theorem card_localPrimeRows_le_rank (n : ℕ) (S : Finset (Fin (n + 1))) :
    (localPrimeRows n S).card ≤ Matrix.rank (goldbachBlock n S) := by
  classical
  let v : {p : Fin (n + 1) // p ∈ localPrimeRows n S} →
      ({q : Fin (n + 1) // q ∈ S} → ℝ) :=
    fun p => (goldbachBlock n S).row ⟨p.1, (mem_localPrimeRows.mp p.2).1⟩
  have hli : LinearIndependent ℝ v := localPrimeRows_rows_linearIndependent n S
  have hspan : Submodule.span ℝ (Set.range v) ≤
      Submodule.span ℝ (Set.range (goldbachBlock n S).row) := by
    apply Submodule.span_mono
    rintro x ⟨p, rfl⟩
    exact ⟨⟨p.1, (mem_localPrimeRows.mp p.2).1⟩, rfl⟩
  have hfin_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
      (localPrimeRows n S).card := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_coe (localPrimeRows n S)
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (goldbachBlock n S).row)) :=
    Submodule.finrank_mono hspan
  have hrank : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (goldbachBlock n S).row)) =
      Matrix.rank (goldbachBlock n S) := Matrix.finrank_span_range_row _
  rw [hfin_v, hrank] at hle
  exact hle

/-! ## 5. 局部秩上界与精确秩公式 -/

/-- 在行指标类型 `{p // p ∈ S}` 中的局部素数行下标集合。 -/
def localRowIndex (n : ℕ) (S : Finset (Fin (n + 1))) :
    Finset {p : Fin (n + 1) // p ∈ S} :=
  Finset.univ.filter (fun x : {p : Fin (n + 1) // p ∈ S} => x.val ∈ localPrimeRows n S)

/-- 该下标集合的基数等于 `localPrimeRows` 的基数。 -/
theorem localRowIndex_card (n : ℕ) (S : Finset (Fin (n + 1))) :
    (localRowIndex n S).card = (localPrimeRows n S).card := by
  classical
  symm
  refine Finset.card_bij
    (fun (p : Fin (n + 1)) (hp : p ∈ localPrimeRows n S) =>
      (⟨p, (mem_localPrimeRows.mp hp).1⟩ : {p : Fin (n + 1) // p ∈ S})) ?_ ?_ ?_
  · intro p hp
    simp only [localRowIndex, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp
  · intro p₁ _ p₂ _ h
    exact congrArg Subtype.val h
  · intro x hx
    have hx' : x.val ∈ localPrimeRows n S := by
      have h := hx
      simp only [localRowIndex, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine ⟨x.val, hx', ?_⟩
    exact Subtype.ext rfl

/-- 局部秩上界：局部子矩阵的秩不超过 `localPrimeRows` 的基数。 -/
theorem rank_le_card_localPrimeRows (n : ℕ) (S : Finset (Fin (n + 1))) :
    Matrix.rank (goldbachBlock n S) ≤ (localPrimeRows n S).card := by
  classical
  have h := Matrix.rank_le_card_of_support_subset (goldbachBlock n S)
    (localRowIndex n S) ?_
  · rwa [localRowIndex_card] at h
  · intro x hx
    rw [Function.mem_support] at hx
    simp only [Finset.mem_coe, localRowIndex, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    exact hx (goldbachBlock_row_eq_zero_of_not_mem hnot)

/-- 局部限制的精确秩公式。 -/
theorem rank_goldbachBlock_local (n : ℕ) (S : Finset (Fin (n + 1))) :
    Matrix.rank (goldbachBlock n S) = (localPrimeRows n S).card :=
  le_antisymm (rank_le_card_localPrimeRows n S) (card_localPrimeRows_le_rank n S)

/-! ## 6. 与全矩阵秩公式的一致性 -/

/-- `S = univ` 时局部素数行集合就是全矩阵的非零行集合。 -/
theorem localPrimeRows_univ (n : ℕ) :
    localPrimeRows n Finset.univ = goldbachRowSet n := by
  ext p
  simp only [mem_localPrimeRows, goldbachRowSet, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true]

/-- 全矩阵情形：`S = univ` 时局部秩公式回到有序表示数。 -/
theorem rank_goldbachBlock_univ (n : ℕ) :
    Matrix.rank (goldbachBlock n Finset.univ) = goldbachCount n := by
  rw [rank_goldbachBlock_local, localPrimeRows_univ, goldbachRowSet_card_eq_goldbachCount]

end GoldbachATG

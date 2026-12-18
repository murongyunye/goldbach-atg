/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.LocalSupport
import GoldbachATG.Unordered
import GoldbachATG.Rank

/-!
# GoldbachATG.ShortIntervalWitness

短窗口内的表示存在接口：把 ATG「局部限制」的精确秩公式与无序计数拼接起来，
给出「窗口 `S` 内局部秩正 ⇒ `n` 是 Goldbach 和」的有限充分条件（第四章方向 (i)）。

本模块只做**从存在到存在**的重言式拼接，不产生任何新的数论下界：
- `localPrimeRows n S` 的元素本身就是一个 Goldbach 表示（两端素数、和为 `n`）；
- `rank_goldbachBlock_local` 已给局部秩 = 局部素数行基数。
因此「局部秩正」⇒「局部素数行非空」⇒「取一行即表示」；无序版同理。

主要结果：
* `isGoldbachSum_of_localPrimeRows_nonempty`：局部素数行非空 ⇒ `IsGoldbachSum n`；
* `rank_goldbachBlock_pos_iff`：局部秩正 ⇔ 局部素数行非空；
* `isGoldbachSum_of_rank_goldbachBlock_pos`：ATG 局部秩正 ⇒ 表示存在（核心有限充分条件）；
* `isGoldbachSum_of_localUnorderedCount_pos`：局部无序计数正 ⇒ 表示存在；
* `localPrimeRows_nonempty_iff_unordered`：局部有序非空 ⇔ 局部无序非空（镜像封闭）。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Classical

/-! ## 1. 局部素数行非空 ⇒ 表示存在 -/

/-- 局部素数行的每个元素都直接编码一个 Goldbach 表示。 -/
theorem isGoldbachSum_of_mem_localPrimeRows {n : ℕ} {S : Finset (Fin (n + 1))}
    {p : Fin (n + 1)} (hp : p ∈ localPrimeRows n S) : IsGoldbachSum n := by
  have h := mem_localPrimeRows.mp hp
  refine ⟨(p : ℕ), n - (p : ℕ), h.2.1, h.2.2.1, ?_⟩
  have hple : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
  omega

/-- 局部素数行集合非空 ⇒ `n` 是 Goldbach 和。 -/
theorem isGoldbachSum_of_localPrimeRows_nonempty {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : (localPrimeRows n S).Nonempty) : IsGoldbachSum n := by
  obtain ⟨p, hp⟩ := h
  exact isGoldbachSum_of_mem_localPrimeRows hp

/-! ## 2. 局部秩正 ⇔ 局部素数行非空 -/

/-- 局部子矩阵秩正 ⇔ 局部素数行集合非空（经精确秩公式 + `Finset.card_pos`）。 -/
theorem rank_goldbachBlock_pos_iff {n : ℕ} {S : Finset (Fin (n + 1))} :
    0 < Matrix.rank (goldbachBlock n S) ↔ (localPrimeRows n S).Nonempty := by
  rw [rank_goldbachBlock_local, Finset.card_pos]

/-- **核心有限充分条件**：ATG 局部秩正 ⇒ `n` 是 Goldbach 和。 -/
theorem isGoldbachSum_of_rank_goldbachBlock_pos {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : 0 < Matrix.rank (goldbachBlock n S)) : IsGoldbachSum n := by
  exact isGoldbachSum_of_localPrimeRows_nonempty (rank_goldbachBlock_pos_iff.mp h)

/-! ## 3. 局部无序计数 -/

/-- 局部无序代表集合：`localPrimeRows n S` 中取 `p ≤ n - p` 的一半（含对角线）。 -/
def localUnorderedIndexSet (n : ℕ) (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  (localPrimeRows n S).filter (fun p => (p : ℕ) ≤ n - (p : ℕ))

/-- 局部无序表示数。 -/
def localUnorderedCount (n : ℕ) (S : Finset (Fin (n + 1))) : ℕ :=
  (localUnorderedIndexSet n S).card

/-- 局部无序计数正 ⇔ 局部无序代表集合非空。 -/
theorem localUnorderedCount_pos_iff {n : ℕ} {S : Finset (Fin (n + 1))} :
    0 < localUnorderedCount n S ↔ (localUnorderedIndexSet n S).Nonempty := by
  rw [localUnorderedCount, Finset.card_pos]

/-- 局部无序代表元素编码 Goldbach 表示。 -/
theorem isGoldbachSum_of_mem_localUnorderedIndexSet {n : ℕ} {S : Finset (Fin (n + 1))}
    {p : Fin (n + 1)} (hp : p ∈ localUnorderedIndexSet n S) : IsGoldbachSum n := by
  exact isGoldbachSum_of_mem_localPrimeRows ((Finset.mem_filter.mp hp).1)

/-- 局部无序计数正 ⇒ `n` 是 Goldbach 和。 -/
theorem isGoldbachSum_of_localUnorderedCount_pos {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : 0 < localUnorderedCount n S) : IsGoldbachSum n := by
  obtain ⟨p, hp⟩ := localUnorderedCount_pos_iff.mp h
  exact isGoldbachSum_of_mem_localUnorderedIndexSet hp

/-! ## 4. 有序 / 无序局部非空等价（镜像封闭性） -/

/-- 局部无序非空 ⇒ 局部素数行非空（无序代表 ⊂ 局部素数行）。 -/
theorem localPrimeRows_nonempty_of_localUnordered {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : (localUnorderedIndexSet n S).Nonempty) : (localPrimeRows n S).Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, (Finset.mem_filter.mp hp).1⟩

/-- 局部素数行非空 ⇒ 局部无序非空：由镜像封闭性，任取一行 `p`，`p ≤ n-p` 与
    `n-p ≤ p` 必居其一，前者直接是代表，后者由 `mirror_mem_localPrimeRows` 给出镜像代表。 -/
theorem localUnordered_nonempty_of_localPrimeRows {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : (localPrimeRows n S).Nonempty) : (localUnorderedIndexSet n S).Nonempty := by
  obtain ⟨p, hp⟩ := h
  by_cases hle : (p : ℕ) ≤ n - (p : ℕ)
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hle⟩⟩
  · have hge : n - (p : ℕ) ≤ (p : ℕ) := by
      have hple : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
      omega
    let q := mirror n p
    have hqmem : q ∈ localPrimeRows n S := mirror_mem_localPrimeRows hp
    have hqle : (q : ℕ) ≤ n - (q : ℕ) := by
      change n - (p : ℕ) ≤ n - (n - (p : ℕ))
      have hple : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
      omega
    exact ⟨q, Finset.mem_filter.mpr ⟨hqmem, hqle⟩⟩

/-- 局部有序非空 ⇔ 局部无序非空。 -/
theorem localPrimeRows_nonempty_iff_unordered {n : ℕ} {S : Finset (Fin (n + 1))} :
    (localPrimeRows n S).Nonempty ↔ (localUnorderedIndexSet n S).Nonempty :=
  ⟨localUnordered_nonempty_of_localPrimeRows, localPrimeRows_nonempty_of_localUnordered⟩

end GoldbachATG

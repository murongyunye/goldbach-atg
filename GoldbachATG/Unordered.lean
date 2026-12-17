/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Rank

/-!
# GoldbachATG.Unordered

Goldbach 计数的奇偶归约：把「有序表示数 `goldbachCount n`（= 展平矩阵的秩）」
写成「无序表示数 `goldbachUnorderedCount n` 的两倍减去对角线项」。

* `goldbachUnorderedIndexSet n`：`goldbachIndexSet n` 中满足 `p ≤ n - p` 的无序代表；
* `goldbachStrictIndexSet n`：满足 `p < n - p` 的严格代表；
* `goldbachDiagIndexSet n`：对角线 `p = n - p`（至多一个元素）；
* `goldbachIndexSet_eq_strict_union_image_union_diag`：集合分解
  `A = A' ∪ mirror(A') ∪ D`；
* `goldbachCount_eq_two_mul_strict_add_diag`：`goldbachCount n = 2|A'| + |D|`；
* `goldbachCount_add_diag`：`goldbachCount n + goldbachDiagCount n = 2 * goldbachUnorderedCount n`；
* `goldbachCount_eq_two_mul_unordered_of_odd`：`n` 为奇数时 `goldbachCount n = 2 * goldbachUnorderedCount n`；
* `goldbachUnorderedCount_pos_iff`：无序计数为正 ⇔ `IsGoldbachSum n`；
* `strongGoldbach_iff_unordered_count_pos`。

本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

open scoped Classical

/-! ## 1. 集合定义 -/

/-- 有序 Goldbach 下标集的自然数形式：`p ≤ n`，`p` 与 `n - p` 同为素数。 -/
theorem mem_goldbachIndexSet {n p : ℕ} :
    p ∈ goldbachIndexSet n ↔ p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
  simp [goldbachIndexSet, Finset.mem_filter, Finset.mem_range]

/-- 有序下标集合的基数等于 `goldbachCount n`。 -/
theorem goldbachIndexSet_card_eq_goldbachCount (n : ℕ) :
    (goldbachIndexSet n).card = goldbachCount n := by
  rw [← goldbachRowSet_card_eq_indexSet]
  exact goldbachRowSet_card_eq_goldbachCount n

/-- 无序 Goldbach 下标集：每个镜像对取较小者（含对角线 `p = n - p`）。 -/
def goldbachUnorderedIndexSet (n : ℕ) : Finset ℕ :=
  (goldbachIndexSet n).filter (fun p => p ≤ n - p)

/-- 严格代表集合：`p < n - p`，即非对角镜像对的较小一端。 -/
def goldbachStrictIndexSet (n : ℕ) : Finset ℕ :=
  (goldbachIndexSet n).filter (fun p => p < n - p)

/-- 对角线集合：`p = n - p`。 -/
def goldbachDiagIndexSet (n : ℕ) : Finset ℕ :=
  (goldbachIndexSet n).filter (fun p => p = n - p)

/-- 无序表示数。 -/
def goldbachUnorderedCount (n : ℕ) : ℕ :=
  (goldbachUnorderedIndexSet n).card

/-- 对角线项（0 或 1）。 -/
def goldbachDiagCount (n : ℕ) : ℕ :=
  (goldbachDiagIndexSet n).card

/-! ## 2. 镜像封闭 -/

/-- 有序下标集合在镜像 `p ↦ n - p` 下封闭。 -/
theorem goldbachIndexSet_mirror_mem {n p : ℕ} (hp : p ∈ goldbachIndexSet n) :
    n - p ∈ goldbachIndexSet n := by
  rw [mem_goldbachIndexSet] at hp ⊢
  have hsub : n - (n - p) = p := by omega
  exact ⟨Nat.sub_le n p, hp.2.2, by rw [hsub]; exact hp.2.1⟩

/-! ## 3. 集合分解 -/

/-- 有序下标集合分解为严格代表、其镜像、对角线三部分。 -/
theorem goldbachIndexSet_eq_strict_union_image_union_diag (n : ℕ) :
    goldbachIndexSet n =
      goldbachStrictIndexSet n ∪
        ((goldbachStrictIndexSet n).image (fun p => n - p)) ∪
        goldbachDiagIndexSet n := by
  ext p
  simp only [Finset.mem_union, Finset.mem_image, goldbachStrictIndexSet,
    goldbachDiagIndexSet, Finset.mem_filter]
  constructor
  · intro hp
    have hle : p ≤ n := (mem_goldbachIndexSet.mp hp).1
    by_cases hlt : p < n - p
    · exact Or.inl (Or.inl ⟨hp, hlt⟩)
    · by_cases heq : p = n - p
      · exact Or.inr ⟨hp, heq⟩
      · have hgt : n - p < p := by omega
        have hsub : n - (n - p) = p := by omega
        exact Or.inl (Or.inr ⟨n - p, ⟨goldbachIndexSet_mirror_mem hp, by omega⟩, by omega⟩)
  · rintro ((⟨hp, _⟩ | ⟨q, ⟨hq, hlt⟩, rfl⟩) | ⟨hp, _⟩)
    · exact hp
    · exact goldbachIndexSet_mirror_mem hq
    · exact hp

/-- 严格代表集合的镜像像与原集合等势。 -/
theorem strict_image_card (n : ℕ) :
    ((goldbachStrictIndexSet n).image (fun p => n - p)).card =
      (goldbachStrictIndexSet n).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  have hple : p ≤ n := (mem_goldbachIndexSet.mp (Finset.mem_filter.mp hp).1).1
  have hqle : q ≤ n := (mem_goldbachIndexSet.mp (Finset.mem_filter.mp hq).1).1
  change n - p = n - q at hpq
  omega

/-- 严格代表与其镜像不交。 -/
theorem strict_disjoint_image (n : ℕ) :
    Disjoint (goldbachStrictIndexSet n)
      ((goldbachStrictIndexSet n).image (fun p => n - p)) := by
  rw [Finset.disjoint_left]
  intro p hp hpm
  rw [Finset.mem_image] at hpm
  obtain ⟨q, hq, rfl⟩ := hpm
  have hq' := Finset.mem_filter.mp hq
  have hqle : q ≤ n := (mem_goldbachIndexSet.mp hq'.1).1
  have hp' := Finset.mem_filter.mp hp
  have hsub : n - (n - q) = q := by omega
  have hlt1 : n - q < q := by omega
  have hlt2 : q < n - q := hq'.2
  omega

/-- 严格代表与镜像的并集与对角线集合不交。 -/
theorem strict_image_disjoint_diag (n : ℕ) :
    Disjoint
      (goldbachStrictIndexSet n ∪
        (goldbachStrictIndexSet n).image (fun p => n - p))
      (goldbachDiagIndexSet n) := by
  rw [Finset.disjoint_left]
  intro p hp hpd
  have hpd' := Finset.mem_filter.mp hpd
  have heq : p = n - p := hpd'.2
  have hple : p ≤ n := (mem_goldbachIndexSet.mp hpd'.1).1
  rcases Finset.mem_union.mp hp with h1 | h2
  · have h1' := Finset.mem_filter.mp h1
    have hlt : p < n - p := h1'.2
    omega
  · rw [Finset.mem_image] at h2
    obtain ⟨q, hq, rfl⟩ := h2
    have hq' := Finset.mem_filter.mp hq
    have hqle : q ≤ n := (mem_goldbachIndexSet.mp hq'.1).1
    have hsub : n - (n - q) = q := by omega
    have hlt : q < n - q := hq'.2
    omega

/-! ## 4. 计数公式 -/

/-- 有序计数 = 2 × 严格代表数 + 对角线数。 -/
theorem goldbachCount_eq_two_mul_strict_add_diag (n : ℕ) :
    goldbachCount n = 2 * (goldbachStrictIndexSet n).card + goldbachDiagCount n := by
  rw [← goldbachIndexSet_card_eq_goldbachCount,
    goldbachIndexSet_eq_strict_union_image_union_diag n]
  rw [Finset.card_union_of_disjoint (strict_image_disjoint_diag n),
    Finset.card_union_of_disjoint (strict_disjoint_image n),
    strict_image_card n]
  unfold goldbachDiagCount
  omega

/-- 无序集合 = 严格代表 ∪ 对角线。 -/
theorem goldbachUnorderedIndexSet_eq (n : ℕ) :
    goldbachUnorderedIndexSet n = goldbachStrictIndexSet n ∪ goldbachDiagIndexSet n := by
  ext p
  simp only [goldbachUnorderedIndexSet, goldbachStrictIndexSet, goldbachDiagIndexSet,
    Finset.mem_filter, Finset.mem_union]
  constructor
  · intro h
    by_cases heq : p = n - p
    · exact Or.inr ⟨h.1, heq⟩
    · exact Or.inl ⟨h.1, by have := h.2; omega⟩
  · rintro (⟨h, hlt⟩ | ⟨h, heq⟩)
    · exact ⟨h, le_of_lt hlt⟩
    · exact ⟨h, le_of_eq heq⟩

/-- 严格代表与对角线不交。 -/
theorem disjoint_strict_diag (n : ℕ) :
    Disjoint (goldbachStrictIndexSet n) (goldbachDiagIndexSet n) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [goldbachStrictIndexSet, goldbachDiagIndexSet, Finset.mem_filter] at h1 h2
  omega

/-- 无序计数 = 严格代表数 + 对角线数。 -/
theorem goldbachUnorderedCount_eq (n : ℕ) :
    goldbachUnorderedCount n = (goldbachStrictIndexSet n).card + goldbachDiagCount n := by
  unfold goldbachUnorderedCount goldbachDiagCount
  rw [goldbachUnorderedIndexSet_eq,
    Finset.card_union_of_disjoint (disjoint_strict_diag n)]

/-- 核心奇偶公式：`goldbachCount n + goldbachDiagCount n = 2 * goldbachUnorderedCount n`。 -/
theorem goldbachCount_add_diag (n : ℕ) :
    goldbachCount n + goldbachDiagCount n = 2 * goldbachUnorderedCount n := by
  rw [goldbachCount_eq_two_mul_strict_add_diag, goldbachUnorderedCount_eq]
  ring

/-- 对角线集合至多一个元素（`p = n - p` 至多一个解）。 -/
theorem goldbachDiagIndexSet_card_le_one (n : ℕ) :
    (goldbachDiagIndexSet n).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hale : a ≤ n := (mem_goldbachIndexSet.mp ha'.1).1
  have hble : b ≤ n := (mem_goldbachIndexSet.mp hb'.1).1
  omega

/-- 对角线计数至多 1。 -/
theorem goldbachDiagCount_le_one (n : ℕ) : goldbachDiagCount n ≤ 1 :=
  goldbachDiagIndexSet_card_le_one n

/-! ## 5. 奇偶归约的推论 -/

/-- `n` 为奇数时，对角项为零，有序计数是偶数：`goldbachCount n = 2 * goldbachUnorderedCount n`。 -/
theorem goldbachCount_eq_two_mul_unordered_of_odd {n : ℕ} (hn : Odd n) :
    goldbachCount n = 2 * goldbachUnorderedCount n := by
  have hd : goldbachDiagCount n = 0 := by
    by_contra hne
    have hpos : 0 < goldbachDiagCount n := Nat.pos_of_ne_zero hne
    unfold goldbachDiagCount at hpos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp' := Finset.mem_filter.mp hp
    have hple : p ≤ n := (mem_goldbachIndexSet.mp hp'.1).1
    have h2 : n = 2 * p := by have := hp'.2; omega
    rcases hn with ⟨k, hk⟩
    omega
  have h := goldbachCount_add_diag n
  rw [hd, add_zero] at h
  exact h

/-- 无序计数为正 ⇔ `n` 是 Goldbach 和。 -/
theorem goldbachUnorderedCount_pos_iff {n : ℕ} :
    0 < goldbachUnorderedCount n ↔ IsGoldbachSum n := by
  rw [← goldbachCount_pos_iff]
  have h := goldbachCount_add_diag n
  have hd := goldbachDiagCount_le_one n
  constructor <;> intro hpos <;> omega

/-- 强哥德巴赫猜想等价于「每个偶数 `n ≥ 4` 的无序表示数都为正」。 -/
theorem strongGoldbach_iff_unordered_count_pos :
    StrongGoldbach ↔
      ∀ n : ℕ, 4 ≤ n → Even n → 0 < goldbachUnorderedCount n := by
  constructor
  · intro h n hn1 hn2
    rw [goldbachUnorderedCount_pos_iff]
    exact h n hn1 hn2
  · intro h n hn1 hn2
    rw [← goldbachUnorderedCount_pos_iff]
    exact h n hn1 hn2

end GoldbachATG

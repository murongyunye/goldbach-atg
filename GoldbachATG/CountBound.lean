/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Rank
import GoldbachATG.LocalSupport
import Mathlib.NumberTheory.PrimeCounting

/-!
# GoldbachATG.CountBound

`goldbachCount n` 的组合计数上界与奇偶性，连接到 Mathlib 的素数计数函数：

* `goldbachCount_le_primeCounting`：`goldbachCount n ≤ Nat.primeCounting n`——
  素行集（自然数下标版 `goldbachIndexSet n`）含于 `Nat.primesLE n`
  （素数且 `p ≤ n`），其基数即 `Nat.primeCounting n`；
* `goldbachCount_le_double_primeCounting_half`：
  `goldbachCount n ≤ 2 * Nat.primeCounting (n / 2)`——素行集按 `p ≤ n/2` 分成两半，
  高半（`p > n/2`）经镜像 `p ↦ n - p` 单射入低半，低半元素是素数且 `≤ n/2`；
* `selfMirror_card_le_one` / `selfMirrorNat_card_le_one`：自镜像素行（`mirror p = p`，
  即 `2 * p = n`）至多一个；
* `goldbachRowSet_mirror_image`：镜像在素行集上的像等于素行集本身（对合性）；
* `goldbachCount_mod_two_eq`：`goldbachCount n % 2` 等于自镜像素行的个数——
  非自镜像素行经镜像两两配对；
* `goldbachCount_odd_iff`：`goldbachCount n % 2 = 1` 当且仅当存在素数 `k` 使 `2 * k = n`。

这里 `Nat.primeCounting n` 计数不超过 `n` 的素数个数。

本文件全部定理均已闭合证明，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. 基础引理 -/

/-- `p ∈ goldbachRowSet n` 的定义展开：`p` 与 `n - p` 均为素数。 -/
theorem mem_goldbachRowSet {n : ℕ} {p : Fin (n + 1)} :
    p ∈ goldbachRowSet n ↔ Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) := by
  simp only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `p ∈ goldbachIndexSet n` 的定义展开。 -/
theorem mem_goldbachIndexSet {n p : ℕ} :
    p ∈ goldbachIndexSet n ↔ p < n + 1 ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
  simp only [goldbachIndexSet, Finset.mem_filter, Finset.mem_range]

/-- 镜像的自然数值：`mirror n p = n - p`。 -/
theorem mirror_nat (n : ℕ) (p : Fin (n + 1)) : (mirror n p : ℕ) = n - (p : ℕ) := rfl

/-- 镜像是对合：`mirror n (mirror n p) = p`。 -/
theorem mirror_apply_mirror (n : ℕ) (p : Fin (n + 1)) : mirror n (mirror n p) = p := by
  apply Fin.ext
  rw [mirror_nat, mirror_nat]
  have := p.2
  omega

/-- 素行集在镜像下封闭。 -/
theorem mirror_mem_goldbachRowSet' {n : ℕ} {p : Fin (n + 1)} (hp : p ∈ goldbachRowSet n) :
    mirror n p ∈ goldbachRowSet n := by
  have hp2 := mem_goldbachRowSet.mp hp
  rw [mem_goldbachRowSet, mirror_nat]
  refine ⟨hp2.2, ?_⟩
  have hEq : n - (n - (p : ℕ)) = (p : ℕ) := by have := p.2; omega
  rw [hEq]
  exact hp2.1

/-- 互补谓词二分的基数和：`p a ↔ ¬ q a` 时两半基数之和等于全集基数。 -/
theorem card_filter_partition {α : Type*} (s : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ ¬ q a) :
    (s.filter p).card + (s.filter q).card = s.card := by
  classical
  have hunion : s.filter p ∪ s.filter q = s := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩)
      · exact hs
      · exact hs
    · intro hs
      by_cases hpa : p a
      · exact Or.inl ⟨hs, hpa⟩
      · exact Or.inr ⟨hs, Classical.byContradiction fun hqa => hpa ((h a).mpr hqa)⟩
  have hdisj : Disjoint (s.filter p) (s.filter q) := by
    rw [Finset.disjoint_iff_ne]
    rintro a ha b hb hEq
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hqb⟩ := Finset.mem_filter.mp hb
    rw [hEq] at hpa
    exact (h b).mp hpa hqb
  have hcu := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcu
  exact hcu.symm

/-- `goldbachIndexSet n` 的基数等于 `goldbachCount n`。 -/
theorem goldbachIndexSet_card_eq_goldbachCount (n : ℕ) :
    (goldbachIndexSet n).card = goldbachCount n :=
  (goldbachRowSet_card_eq_indexSet n).symm.trans (goldbachRowSet_card_eq_goldbachCount n)

/-! ## 2. 基本上界 -/

/-- **基本上界**：`goldbachCount n` 不超过不超过 `n` 的素数个数 `Nat.primeCounting n`。 -/
theorem goldbachCount_le_primeCounting (n : ℕ) :
    goldbachCount n ≤ Nat.primeCounting n := by
  have hsub : goldbachIndexSet n ⊆ Nat.primesLE n := by
    intro q hq
    have h := mem_goldbachIndexSet.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega, h.2.1⟩
  calc goldbachCount n = (goldbachIndexSet n).card :=
        (goldbachIndexSet_card_eq_goldbachCount n).symm
    _ ≤ (Nat.primesLE n).card := Finset.card_le_card hsub
    _ = Nat.primeCounting n := Nat.primesLE_card_eq_primeCounting n

/-! ## 3. 折半上界 -/

/-- **折半上界**：素行集按 `p ≤ n/2` 分成两半，高半经镜像 `p ↦ n - p`
单射入低半，故 `goldbachCount n ≤ 2 * Nat.primeCounting (n / 2)`。 -/
theorem goldbachCount_le_double_primeCounting_half (n : ℕ) :
    goldbachCount n ≤ 2 * Nat.primeCounting (n / 2) := by
  classical
  have hsplit : ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card
      + ((goldbachIndexSet n).filter (fun p => n / 2 < p)).card
      = (goldbachIndexSet n).card :=
    card_filter_partition (goldbachIndexSet n) (fun p => p ≤ n / 2) (fun p => n / 2 < p)
      (fun a => by constructor <;> intro hh <;> omega)
  have hLcard : ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card
      ≤ Nat.primeCounting (n / 2) := by
    have hsub : (goldbachIndexSet n).filter (fun p => p ≤ n / 2)
        ⊆ Nat.primesLE (n / 2) := by
      intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      have hI := mem_goldbachIndexSet.mp (Finset.mem_filter.mp hq).1
      exact Nat.mem_primesLE.mpr ⟨hle, hI.2.1⟩
    calc ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card
        ≤ (Nat.primesLE (n / 2)).card := Finset.card_le_card hsub
      _ = Nat.primeCounting (n / 2) := Nat.primesLE_card_eq_primeCounting _
  have hinj : Set.InjOn (fun p => n - p)
      ↑((goldbachIndexSet n).filter (fun p => n / 2 < p)) := by
    intro a ha b hb h
    have hga := (Finset.mem_filter.mp ha).2
    have hgb := (Finset.mem_filter.mp hb).2
    have hale := mem_goldbachIndexSet.mp (Finset.mem_filter.mp ha).1
    have hble := mem_goldbachIndexSet.mp (Finset.mem_filter.mp hb).1
    have h' : n - a = n - b := h
    omega
  have hHcard : ((goldbachIndexSet n).filter (fun p => n / 2 < p)).card
      ≤ ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card := by
    have himg : ((goldbachIndexSet n).filter (fun p => n / 2 < p)).image (fun p => n - p)
        ⊆ (goldbachIndexSet n).filter (fun p => p ≤ n / 2) := by
      rw [Finset.image_subset_iff]
      intro x hx
      have hxI := (Finset.mem_filter.mp hx).1
      have hxgt := (Finset.mem_filter.mp hx).2
      have hle := mem_goldbachIndexSet.mp (Finset.mem_filter.mp hx).1
      have hxlt := hle.1
      have hmem : n - x ∈ goldbachIndexSet n := by
        rw [mem_goldbachIndexSet]
        refine ⟨by omega, hle.2.2, ?_⟩
        have hEq : n - (n - x) = x := by omega
        rw [hEq]
        exact hle.2.1
      rw [Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      omega
    have hIcard : ((goldbachIndexSet n).filter (fun p => n / 2 < p)).card
        = (((goldbachIndexSet n).filter (fun p => n / 2 < p)).image
            (fun p => n - p)).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hIcard]
    exact Finset.card_le_card himg
  calc goldbachCount n = (goldbachIndexSet n).card :=
        (goldbachIndexSet_card_eq_goldbachCount n).symm
    _ = ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card
        + ((goldbachIndexSet n).filter (fun p => n / 2 < p)).card := hsplit.symm
    _ ≤ ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card
        + ((goldbachIndexSet n).filter (fun p => p ≤ n / 2)).card := by omega
    _ ≤ 2 * Nat.primeCounting (n / 2) := by omega

/-! ## 4. 自镜像与镜像像 -/

/-- 自镜像素行（`mirror p = p` 的素行）至多一个（`Fin` 下标版）。 -/
theorem selfMirror_card_le_one (n : ℕ) :
    ((goldbachRowSet n).filter (fun p => mirror n p = p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨_, hfixa⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hfixb⟩ := Finset.mem_filter.mp hb
  have ha2 : 2 * (a : ℕ) = n := by
    have h1 : (mirror n a : ℕ) = n - (a : ℕ) := rfl
    rw [hfixa] at h1
    omega
  have hb2 : 2 * (b : ℕ) = n := by
    have h1 : (mirror n b : ℕ) = n - (b : ℕ) := rfl
    rw [hfixb] at h1
    omega
  exact Fin.ext (by omega)

/-- 自镜像素行至多一个（自然数下标版：`n - p = p` 的素行）。 -/
theorem selfMirrorNat_card_le_one (n : ℕ) :
    ((goldbachIndexSet n).filter (fun p => n - p = p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨_, hfixa⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hfixb⟩ := Finset.mem_filter.mp hb
  omega

/-- 镜像 `p ↦ n - p` 在素行集上的像等于素行集本身（对合性）。 -/
theorem goldbachRowSet_mirror_image (n : ℕ) :
    (goldbachRowSet n).image (mirror n) = goldbachRowSet n := by
  have h1 : (goldbachRowSet n).image (mirror n) ⊆ goldbachRowSet n := by
    rw [Finset.image_subset_iff]
    exact fun p hp => mirror_mem_goldbachRowSet' hp
  have h2 : goldbachRowSet n ⊆ (goldbachRowSet n).image (mirror n) := by
    intro q hq
    exact Finset.mem_image.mpr ⟨mirror n q, mirror_mem_goldbachRowSet' hq,
      mirror_apply_mirror n q⟩
  exact le_antisymm h1 h2

/-! ## 5. 奇偶性 -/

/-- 一般镜像对合计数引理：有限集 `I ⊆ [0, n]` 在镜像 `p ↦ n - p` 下封闭时，
`I.card % 2` 等于 `I` 中不动点（`n - p = p`）个数的奇偶性：非不动点元素两两成对。 -/
theorem card_mod_two_of_mirror_closed {n : ℕ} (I : Finset ℕ)
    (hI_le : ∀ p ∈ I, p ≤ n) (hclosed : ∀ p ∈ I, n - p ∈ I) :
    I.card % 2 = (I.filter (fun p => n - p = p)).card % 2 := by
  classical
  have hsplit : ((I.filter (fun p => p ≤ n / 2)).card
      + (I.filter (fun p => n / 2 < p)).card) = I.card :=
    card_filter_partition I (fun p => p ≤ n / 2) (fun p => n / 2 < p)
      (fun a => by constructor <;> intro hh <;> omega)
  have hinj : Set.InjOn (fun p => n - p) ↑(I.filter (fun p => n / 2 < p)) := by
    intro a ha b hb h
    have hga := (Finset.mem_filter.mp ha).2
    have hgb := (Finset.mem_filter.mp hb).2
    have hale := hI_le a (Finset.mem_filter.mp ha).1
    have hble := hI_le b (Finset.mem_filter.mp hb).1
    have h' : n - a = n - b := h
    omega
  have h1 : (I.filter (fun p => n / 2 < p)).image (fun p => n - p)
      ⊆ (I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p)) := by
    rw [Finset.image_subset_iff]
    intro x hx
    have hxI := (Finset.mem_filter.mp hx).1
    have hxgt := (Finset.mem_filter.mp hx).2
    have hle := hI_le x hxI
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨hclosed x hxI, by omega⟩, ?_⟩
    intro hcontra
    have hEq : n - (n - x) = x := by omega
    rw [hEq] at hcontra
    omega
  have h2 : (I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))
      ⊆ (I.filter (fun p => n / 2 < p)).image (fun p => n - p) := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨⟨hqI, hqle⟩, hqne⟩ := hq
    have hq_le := hI_le q hqI
    refine Finset.mem_image.mpr ⟨n - q, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hclosed q hqI, ?_⟩
      omega
    · have hEq : n - (n - q) = q := by omega
      exact hEq
  have hHcard : (I.filter (fun p => n / 2 < p)).card
      = ((I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))).card := by
    have hIcard : (I.filter (fun p => n / 2 < p)).card
        = ((I.filter (fun p => n / 2 < p)).image (fun p => n - p)).card :=
      (Finset.card_image_of_injOn hinj).symm
    have hle1 := Finset.card_le_card h1
    have hle2 := Finset.card_le_card h2
    rw [hIcard]
    exact le_antisymm hle1 hle2
  have hFeq : (I.filter (fun p => p ≤ n / 2)).filter (fun p => n - p = p)
      = I.filter (fun p => n - p = p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, _⟩, hfix⟩
      exact ⟨hI, hfix⟩
    · rintro ⟨hI, hfix⟩
      have hle := hI_le p hI
      exact ⟨⟨hI, by omega⟩, hfix⟩
  have hLsplit : ((I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))).card
      + (I.filter (fun p => n - p = p)).card
      = (I.filter (fun p => p ≤ n / 2)).card :=
    by
      have h := card_filter_partition (I.filter (fun p => p ≤ n / 2))
        (fun p => ¬ (n - p = p)) (fun p => n - p = p) (fun _ => Iff.rfl)
      rw [hFeq] at h
      exact h
  calc I.card % 2
      = ((I.filter (fun p => p ≤ n / 2)).card
          + (I.filter (fun p => n / 2 < p)).card) % 2 := by rw [hsplit]
    _ = (((I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))).card
          + (I.filter (fun p => n - p = p)).card
          + (I.filter (fun p => n / 2 < p)).card) % 2 := by rw [← hLsplit]
    _ = (((I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))).card
          + (I.filter (fun p => n - p = p)).card
          + ((I.filter (fun p => p ≤ n / 2)).filter (fun p => ¬ (n - p = p))).card) % 2 := by
        rw [hHcard]
    _ = (I.filter (fun p => n - p = p)).card % 2 := by omega

/-- **奇偶性**：`goldbachCount n % 2` 等于自镜像素行（`n - p = p`）的个数。 -/
theorem goldbachCount_mod_two_eq (n : ℕ) :
    goldbachCount n % 2 =
      ((goldbachIndexSet n).filter (fun p => n - p = p)).card % 2 := by
  have hle : ∀ p ∈ goldbachIndexSet n, p ≤ n := by
    intro p hp
    have h := mem_goldbachIndexSet.mp hp
    omega
  have hclosed : ∀ p ∈ goldbachIndexSet n, n - p ∈ goldbachIndexSet n := by
    intro p hp
    have h := mem_goldbachIndexSet.mp hp
    rw [mem_goldbachIndexSet]
    refine ⟨by omega, h.2.2, ?_⟩
    have hEq : n - (n - p) = p := by omega
    rw [hEq]
    exact h.2.1
  rw [← goldbachIndexSet_card_eq_goldbachCount n]
  exact card_mod_two_of_mirror_closed (goldbachIndexSet n) hle hclosed

/-- `goldbachCount n` 为奇当且仅当存在素数 `k` 满足 `2 * k = n`
（即 `n` 为偶数且 `n / 2` 为素数）。 -/
theorem goldbachCount_odd_iff (n : ℕ) :
    goldbachCount n % 2 = 1 ↔ ∃ k : ℕ, 2 * k = n ∧ Nat.Prime k := by
  classical
  have hmod := goldbachCount_mod_two_eq n
  have hcardle := selfMirrorNat_card_le_one n
  constructor
  · intro h
    have hF : ((goldbachIndexSet n).filter (fun p => n - p = p)).card = 1 := by omega
    have hne : ((goldbachIndexSet n).filter (fun p => n - p = p)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨k, hk⟩ := hne
    have hkF := Finset.mem_filter.mp hk
    have hI := mem_goldbachIndexSet.mp hkF.1
    have hfix : n - k = k := hkF.2
    exact ⟨k, by omega, hI.2.1⟩
  · rintro ⟨k, hk2, hkP⟩
    have hk1 : 0 < k := hkP.pos
    have hkI : k ∈ goldbachIndexSet n := by
      rw [mem_goldbachIndexSet]
      refine ⟨by omega, hkP, ?_⟩
      have hEq : n - k = k := by omega
      rw [hEq]
      exact hkP
    have hkF : k ∈ (goldbachIndexSet n).filter (fun p => n - p = p) :=
      Finset.mem_filter.mpr ⟨hkI, by omega⟩
    have hpos : 0 < ((goldbachIndexSet n).filter (fun p => n - p = p)).card :=
      Finset.card_pos.mpr ⟨k, hkF⟩
    rw [hmod]
    omega

end GoldbachATG

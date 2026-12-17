/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Unordered

/-!
# Residue-class structure of Goldbach representations modulo 6

Self-contained structural lemmas about the ordered Goldbach representation
count `goldbachCount n` and its decomposition by residue classes modulo 6.

Main results:

* `prime_mod_six`: every prime is `2`, `3`, or congruent to `1` or `5` mod 6.
* `goldbachDiagCount_eq_of_even`: for even `n`, the diagonal count is `1`
  iff `n / 2` is prime, and `0` otherwise.
* `goldbachCount_parity_eq_diag`: `goldbachCount n` and `goldbachDiagCount n`
  have the same parity.
* `goldbachCount_even_of_mod6_zero`: if `n > 6` is even and `n ≡ 0 (mod 6)`,
  then `goldbachCount n` is even.
* `goldbachCount_odd_iff_half_prime`: if `n` is even and `n ≡ 2` or `4`
  modulo 6, then `goldbachCount n` is odd iff `n / 2` is prime.
* `goldbachCount_eq_sum_residue`: the ordered count splits as a sum of the
  counts over the six residue classes modulo 6.
* `goldbachResidue_one_card_eq_five`: when `n ≡ 0 (mod 6)`, the mirror map
  `p ↦ n - p` gives a bijection between the class-1 and class-5 pairs.
-/

namespace GoldbachATG
open scoped Classical

/-! ### Primes modulo 6 -/

theorem prime_mod_six {p : ℕ} (hp : Nat.Prime p) :
    p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
  rcases hp.eq_two_or_odd with rfl | h2
  · left; rfl
  · have h3lt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    have h3cases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3cases with h0 | h1 | h2'
    · right; left
      have hdvd : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd
    · right; right; left
      omega
    · right; right; right
      omega

/-! ### Diagonal entries -/

theorem goldbachDiagCount_eq_of_even {n : ℕ} (hn : Even n) :
    goldbachDiagCount n = if Nat.Prime (n / 2) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have hdiag : goldbachDiagIndexSet (k + k) = if Nat.Prime k then {k} else ∅ := by
    ext p
    rw [goldbachDiagIndexSet, Finset.mem_filter]
    by_cases hpk : Nat.Prime k
    · rw [ite_eq_left hpk]
      constructor
      · rintro ⟨hp, heq⟩
        rw [mem_goldbachIndexSet] at hp
        exact Finset.mem_singleton.mpr (by omega)
      · intro h
        have hp : p = k := Finset.mem_singleton.mp h
        rw [hp]
        refine ⟨?_, by omega⟩
        rw [mem_goldbachIndexSet]
        refine ⟨by omega, hpk, ?_⟩
        rw [show k + k - k = k by omega]
        exact hpk
    · rw [ite_eq_right (fun hh => hpk hh)]
      constructor
      · rintro ⟨hp, heq⟩
        exfalso
        apply hpk
        rw [mem_goldbachIndexSet] at hp
        have hpk_eq : p = k := by omega
        rw [hpk_eq] at hp
        exact hp.2.1
      · intro h
        exact absurd h (Finset.notMem_empty p)
  unfold goldbachDiagCount
  rw [hdiag]
  split_ifs <;> simp

/-! ### Parity -/

theorem goldbachCount_parity_eq_diag (n : ℕ) :
    goldbachCount n % 2 = goldbachDiagCount n % 2 := by
  have h := goldbachCount_add_diag n
  omega

theorem goldbachCount_even_of_mod6_zero {n : ℕ} (hn : Even n) (hmod : n % 6 = 0)
    (hgt : 6 < n) : Even (goldbachCount n) := by
  have hdiag : goldbachDiagCount n = 0 := by
    rw [goldbachDiagCount_eq_of_even hn, ite_eq_right]
    intro hp
    obtain ⟨k, rfl⟩ := hn
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv] at hp
    have hdvd : (3 : ℕ) ∣ k := by omega
    have hk3 : k = 3 := (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd
    omega
  have h := goldbachCount_parity_eq_diag n
  rw [hdiag] at h
  exact Nat.even_iff.mpr h

theorem goldbachCount_odd_iff_half_prime {n : ℕ} (hn : Even n)
    (_hmod : n % 6 = 2 ∨ n % 6 = 4) : Odd (goldbachCount n) ↔ Nat.Prime (n / 2) := by
  have hdiag : goldbachDiagCount n = if Nat.Prime (n / 2) then 1 else 0 :=
    goldbachDiagCount_eq_of_even hn
  have hpar := goldbachCount_parity_eq_diag n
  rw [hdiag] at hpar
  constructor
  · intro hodd
    by_contra hp
    rw [ite_eq_right (fun h => hp h)] at hpar
    rw [Nat.odd_iff] at hodd
    omega
  · intro hp
    rw [ite_eq_left hp] at hpar
    exact Nat.odd_iff.mpr (by omega)

/-! ### Residue-class decomposition -/

theorem goldbachCount_eq_sum_residue (n : ℕ) :
    goldbachCount n =
      ∑ r ∈ Finset.range 6,
        ((goldbachIndexSet n).filter (fun p => p % 6 = r)).card := by
  rw [← goldbachIndexSet_card_eq_goldbachCount,
    ← Finset.card_eq_sum_card_fiberwise (s := goldbachIndexSet n) (t := Finset.range 6)
      (f := fun p => p % 6)]
  intro p _
  exact Finset.mem_range.mpr (Nat.mod_lt p (by norm_num))

theorem goldbachResidue_one_card_eq_five {n : ℕ} (hmod : n % 6 = 0) :
    ((goldbachIndexSet n).filter (fun p => p % 6 = 1)).card =
      ((goldbachIndexSet n).filter (fun p => p % 6 = 5)).card := by
  refine Finset.card_bij (fun p _ => n - p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rw [mem_goldbachIndexSet] at hp
    obtain ⟨hle, hp2, hp3⟩ := hp.1
    refine ⟨mem_goldbachIndexSet.mpr ⟨by omega, hp3, ?_⟩, ?_⟩
    · rw [show n - (n - p) = p by omega]
      exact hp2
    · omega
  · intro a ha b hb heq
    rw [Finset.mem_filter, mem_goldbachIndexSet] at ha hb
    omega
  · intro p hp
    rw [Finset.mem_filter, mem_goldbachIndexSet] at hp
    have hle : p ≤ n := hp.1.1
    refine ⟨n - p, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_goldbachIndexSet]
      obtain ⟨hl, hp2, hp3⟩ := hp.1
      refine ⟨⟨?_, hp3, ?_⟩, ?_⟩
      · omega
      · rw [show n - (n - p) = p by omega]
        exact hp2
      · omega
    · omega

/-! ### Only classes 1 and 5 occur when `n ≡ 0 (mod 6)` -/

theorem residue_of_mod6_zero {n p : ℕ} (hmod : n % 6 = 0) (hgt : 6 < n)
    (hp2 : Nat.Prime p) (hp3 : Nat.Prime (n - p)) (hle : p ≤ n) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  rcases prime_mod_six hp2 with rfl | rfl | h1 | h5
  · rcases hp3.eq_two_or_odd with h2 | hodd <;> omega
  · rcases hp3.eq_two_or_odd with h2 | hodd
    · omega
    · have h3 : (n - 3) % 3 = 0 := by omega
      have hdvd : (3 : ℕ) ∣ n - 3 := Nat.dvd_of_mod_eq_zero h3
      have heq : n - 3 = 3 := (hp3.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd
      omega
  · exact Or.inl h1
  · exact Or.inr h5

theorem goldbachResidue_other_empty {n : ℕ} (_hn : Even n) (hmod : n % 6 = 0)
    (hgt : 6 < n) :
    ((goldbachIndexSet n).filter (fun p => p % 6 = 0)).card = 0 ∧
      ((goldbachIndexSet n).filter (fun p => p % 6 = 2)).card = 0 ∧
      ((goldbachIndexSet n).filter (fun p => p % 6 = 3)).card = 0 ∧
      ((goldbachIndexSet n).filter (fun p => p % 6 = 4)).card = 0 := by
  have hclass : ∀ r ∈ ({0, 2, 3, 4} : Finset ℕ),
      ((goldbachIndexSet n).filter (fun p => p % 6 = r)).card = 0 := by
    intro r hr
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rw [Finset.mem_filter, mem_goldbachIndexSet] at hp
    obtain ⟨hle, hp2, hp3⟩ := hp.1
    have hpr : p % 6 = r := hp.2
    have := residue_of_mod6_zero hmod hgt hp2 hp3 hle
    have hmem : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by simpa using hr
    omega
  exact ⟨hclass 0 (by simp), hclass 2 (by simp), hclass 3 (by simp), hclass 4 (by simp)⟩

theorem goldbachCount_eq_two_mul_residue_one {n : ℕ} (hn : Even n) (hmod : n % 6 = 0)
    (hgt : 6 < n) :
    goldbachCount n = 2 * ((goldbachIndexSet n).filter (fun p => p % 6 = 1)).card := by
  rw [goldbachCount_eq_sum_residue n]
  obtain ⟨h0, h2, h3, h4⟩ := goldbachResidue_other_empty hn hmod hgt
  have h5 := goldbachResidue_one_card_eq_five hmod
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero]
  rw [h0, h2, h3, h4, h5]
  omega

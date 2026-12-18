/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.Residue

/-!
# Sieve residue classes for Goldbach indices modulo 30

This module records the residue restrictions forced on a Goldbach index by the
small primes `2`, `3` and `5`.  The reduced residue classes modulo `30` are the
eight classes coprime to `30`; for `n ≡ 0 (mod 30)` and `n > 30`, no Goldbach
index can be one of `2`, `3`, `5`, hence every index lies in those eight classes.
The ordered count splits fiberwise over all thirty residue classes.
-/

namespace GoldbachATG
open scoped Classical BigOperators

/-- Every prime is either `2` or congruent to `1` modulo `2`. -/
theorem prime_mod_two {p : ℕ} (hp : Nat.Prime p) : p = 2 ∨ p % 2 = 1 := by
  have hlt : p % 2 < 2 := Nat.mod_lt p (by norm_num)
  have hcases : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · left
    have hdvd : (2 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hdvd
  · exact Or.inr h1

/-- Every prime is either `3`, `1` modulo `3`, or `2` modulo `3`. -/
theorem prime_mod_three {p : ℕ} (hp : Nat.Prime p) :
    p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
  have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    have hdvd : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- Every prime is `5` or one of the four nonzero residue classes modulo `5`. -/
theorem prime_mod_five {p : ℕ} (hp : Nat.Prime p) :
    p = 5 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
  have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
  have hcases : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · left
    have hdvd : (5 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact (hp.dvd_iff_eq (by norm_num : (5 : ℕ) ≠ 1)).mp hdvd
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

/-- The eight residue classes below `30` that are coprime to `30`. -/
def reducedResidueThirty : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

/-- A residue below `30` is coprime to `30` exactly when it is a reduced class. -/
theorem residue_thirty_coprime_iff_mem (r : ℕ) (hr : r < 30) :
    Nat.Coprime r 30 ↔ r ∈ reducedResidueThirty := by
  interval_cases r
  all_goals decide

/-- A prime larger than `5` lies in one of the reduced residue classes modulo `30`. -/
theorem prime_gt_five_residue_thirty {p : ℕ} (hp : Nat.Prime p) (hgt : 5 < p) :
    p % 30 ∈ reducedResidueThirty := by
  have hpne2 : p ≠ 2 := by omega
  have hpne3 : p ≠ 3 := by omega
  have hpne5 : p ≠ 5 := by omega
  have hp2 : p % 2 = 1 := by
    rcases prime_mod_two hp with h | h
    · exact (hpne2 h).elim
    · exact h
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    rcases prime_mod_three hp with h | h | h
    · exact (hpne3 h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hp5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    rcases prime_mod_five hp with h | h | h | h | h
    · exact (hpne5 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  let r := p % 30
  have hr : r < 30 := by
    dsimp [r]
    exact Nat.mod_lt p (by norm_num)
  have hr2 : r % 2 = 1 := by
    dsimp [r]
    omega
  have hr3 : r % 3 = 1 ∨ r % 3 = 2 := by
    dsimp [r]
    rcases hp3 with h | h
    · left; omega
    · right; omega
  have hr5 : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by
    dsimp [r]
    rcases hp5 with h | h | h | h
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
  change r ∈ reducedResidueThirty
  interval_cases r
  all_goals simp_all [reducedResidueThirty]

/-- The ordered Goldbach count splits over the thirty residue classes. -/
theorem goldbachCount_eq_sum_residue_mod30 (n : ℕ) :
    goldbachCount n =
      ∑ r ∈ Finset.range 30,
        ((goldbachIndexSet n).filter (fun p => p % 30 = r)).card := by
  rw [← goldbachIndexSet_card_eq_goldbachCount,
    ← Finset.card_eq_sum_card_fiberwise (s := goldbachIndexSet n) (t := Finset.range 30)
      (f := fun p => p % 30)]
  intro p _
  exact Finset.mem_range.mpr (Nat.mod_lt p (by norm_num))

/-- When `n ≡ 0 (mod 30)` and `n > 30`, a Goldbach index is never `2`. -/
theorem goldbachIndexSet_ne_two {n p : ℕ} (hn : 30 < n) (hmod : n % 30 = 0)
    (hp : p ∈ goldbachIndexSet n) : p ≠ 2 := by
  intro hp_eq
  subst p
  rw [mem_goldbachIndexSet] at hp
  obtain ⟨_hle, _hpprime, hprime⟩ := hp
  have hmod2 : (n - 2) % 2 = 0 := by omega
  have hdvd : (2 : ℕ) ∣ n - 2 := Nat.dvd_of_mod_eq_zero hmod2
  have heq : n - 2 = 2 := (hprime.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hdvd
  omega

/-- When `n ≡ 0 (mod 30)` and `n > 30`, a Goldbach index is never `3`. -/
theorem goldbachIndexSet_ne_three {n p : ℕ} (hn : 30 < n) (hmod : n % 30 = 0)
    (hp : p ∈ goldbachIndexSet n) : p ≠ 3 := by
  intro hp_eq
  subst p
  rw [mem_goldbachIndexSet] at hp
  obtain ⟨_hle, _hpprime, hprime⟩ := hp
  have hmod3 : (n - 3) % 3 = 0 := by omega
  have hdvd : (3 : ℕ) ∣ n - 3 := Nat.dvd_of_mod_eq_zero hmod3
  have heq : n - 3 = 3 := (hprime.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp hdvd
  omega

/-- When `n ≡ 0 (mod 30)` and `n > 30`, a Goldbach index is never `5`. -/
theorem goldbachIndexSet_ne_five {n p : ℕ} (hn : 30 < n) (hmod : n % 30 = 0)
    (hp : p ∈ goldbachIndexSet n) : p ≠ 5 := by
  intro hp_eq
  subst p
  rw [mem_goldbachIndexSet] at hp
  obtain ⟨_hle, _hpprime, hprime⟩ := hp
  have hmod5 : (n - 5) % 5 = 0 := by omega
  have hdvd : (5 : ℕ) ∣ n - 5 := Nat.dvd_of_mod_eq_zero hmod5
  have heq : n - 5 = 5 := (hprime.dvd_iff_eq (by norm_num : (5 : ℕ) ≠ 1)).mp hdvd
  omega

/-- Every Goldbach index for `n ≡ 0 (mod 30)`, `n > 30`, is a reduced class modulo `30`. -/
theorem goldbachIndexSet_residue_thirty {n p : ℕ} (hn : 30 < n) (hmod : n % 30 = 0)
    (hp : p ∈ goldbachIndexSet n) : p % 30 ∈ reducedResidueThirty := by
  have hpprime : Nat.Prime p := (mem_goldbachIndexSet.mp hp).2.1
  have hpne2 : p ≠ 2 := goldbachIndexSet_ne_two hn hmod hp
  have hpne3 : p ≠ 3 := goldbachIndexSet_ne_three hn hmod hp
  have hpne5 : p ≠ 5 := goldbachIndexSet_ne_five hn hmod hp
  have hpne4 : p ≠ 4 := by
    intro hp_eq
    subst p
    norm_num at hpprime
  have hpge2 : 2 ≤ p := hpprime.two_le
  have hgt : 5 < p := by omega
  exact prime_gt_five_residue_thirty hpprime hgt

end GoldbachATG

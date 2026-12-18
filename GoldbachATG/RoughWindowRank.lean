import GoldbachATG.LocalSupport
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-! ATG central block version of the rough-fifth parity identity.
Inspiration: goldbach-work/research/rough-reflected-primes.md and its finite
bridge. Here the target is the actual matrix rank, with integer weights. -/
namespace GoldbachATG
open ArithmeticFunction Finset

def centralWindow (n : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun p => n < 3*p.val ∧ 3*p.val < 2*n

def roughWindow (n : ℕ) : Finset (Fin (n+1)) :=
  (centralWindow n).filter fun p => p.val.Prime ∧ 1 < n-p.val ∧ n < (n-p.val).minFac^5

theorem centralRows_eq_rough_primes (n : ℕ) :
    localPrimeRows n (centralWindow n) = (roughWindow n).filter (fun p => (n-p.val).Prime) := by
  ext p
  simp only [mem_localPrimeRows, roughWindow, centralWindow, mem_filter, mem_univ, true_and,
    mirror_val]
  constructor
  · rintro ⟨hw,hp,hq,hmir⟩
    refine ⟨⟨hw,hp,hq.one_lt,?_⟩,hq⟩
    rw [hq.minFac_eq]
    have h := Nat.pow_le_pow_left hq.two_le 4
    have hh := Nat.mul_le_mul_left (n-p.val) h
    rw [show (n-p.val)^5 = (n-p.val)*(n-p.val)^4 by ring]
    omega
  · rintro ⟨⟨hw,hp,_,_⟩,hq⟩
    exact ⟨hw,hp,hq,by omega⟩

private theorem factors_lt_five {n m : ℕ} (hm : 1 < m) (hle : m ≤ n)
    (hr : n < m.minFac^5) : cardFactors m < 5 := by
  have h := List.pow_length_le_prod m.primeFactorsList m.minFac fun _ hx =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
      (Nat.dvd_of_mem_primeFactorsList hx)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at h
  rw [cardFactors_apply]
  by_contra! h5
  exact hr.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m) h5).trans (h.trans hle))

/-- No asymptotic assumption: this is the exact rank of the central ATG block. -/
theorem central_rank_parity (n : ℕ) :
    2 * ((goldbachBlock n (centralWindow n)).rank : ℤ) = (roughWindow n).card -
      (∑ p ∈ roughWindow n, liouville (n-p.val)) -
      2 * (((roughWindow n).filter fun p => cardFactors (n-p.val) = 3).card : ℤ) := by
  rw [rank_goldbachBlock_local, centralRows_eq_rough_primes]
  have h := sum_congr (rfl : roughWindow n = roughWindow n) (f := fun p =>
      2 * (if (n-p.val).Prime then (1:ℤ) else 0)) (g := fun p =>
      1 - liouville (n-p.val) - 2 * (if cardFactors (n-p.val) = 3 then (1:ℤ) else 0)) (by
    intro p hp
    obtain ⟨_,_,hm,hr⟩ := mem_filter.mp hp
    have hu := factors_lt_five hm (Nat.sub_le n p.val) hr
    have hl := cardFactors_pos_iff_one_lt.mpr hm
    simp only [liouville_apply (by omega : n-p.val ≠ 0), ← cardFactors_eq_one_iff_prime]
    interval_cases cardFactors (n-p.val) <;> norm_num)
  simpa only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] using h

/-- Additive factor count, with multiplicity, truncated at n^(2/5). -/
def smallMultiplicity (n m : ℕ) : ℕ :=
  m.primeFactorsList.countP fun q => decide (q^5 ≤ n^2)

/-- A rough triple has two factors below the cutoff, including repeated ones. -/
theorem rough_triple_two_small {n m : ℕ} (hm : 1 < m) (hle : m ≤ n)
    (hr : n < m.minFac^5) (h3 : cardFactors m = 3) : 2 ≤ smallMultiplicity n m := by
  rw [cardFactors_apply] at h3
  obtain ⟨a,t,ht,htl⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨b,u,hu,hul⟩ := List.length_eq_succ_iff.mp htl
  obtain ⟨c,v,hv,hvl⟩ := List.length_eq_succ_iff.mp hul
  have hv0 := List.length_eq_zero_iff.mp hvl
  have he : m.primeFactorsList = [a,b,c] := by rw [← ht, ← hu, ← hv, hv0]
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  rw [he] at hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hs
  have ha : a ∈ m.primeFactorsList := by simp [he]
  have hma := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
    (Nat.dvd_of_mem_primeFactorsList ha)
  have ha5 := hr.trans_le (Nat.pow_le_pow_left hma 5)
  have hp := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  rw [he] at hp
  simp only [List.prod_cons, List.prod_nil, mul_one] at hp
  have hb : b^5 ≤ n^2 := by
    by_contra! hbig
    have hc := hbig.trans_le (Nat.pow_le_pow_left (show b ≤ c by tauto) 5)
    have hbad := Nat.mul_lt_mul_of_lt_of_lt ha5 (Nat.mul_lt_mul_of_lt_of_lt hbig hc)
    rw [show n*(n^2*n^2) = n^5 by ring, ← mul_pow, ← mul_pow, hp] at hbad
    exact hbad.not_ge (Nat.pow_le_pow_left hle 5)
  have ha' := (Nat.pow_le_pow_left (show a ≤ b by tauto) 5).trans hb
  simp only [smallMultiplicity, he, List.countP_cons, decide_eq_true_eq, ha', hb, ite_true]
  omega

/-- A one-sided weighted parity estimate: triple products cost at least two
small factors. No assumption on their number or on the Liouville sum. -/
theorem central_rank_weighted_floor (n : ℕ) :
    (∑ p ∈ roughWindow n, (2 - (smallMultiplicity n (n-p.val) : ℤ)) *
      (1 - liouville (n-p.val))) ≤ 4 * ((goldbachBlock n (centralWindow n)).rank : ℤ) := by
  rw [rank_goldbachBlock_local, centralRows_eq_rough_primes]
  have h : (∑ p ∈ roughWindow n, (2 - (smallMultiplicity n (n-p.val) : ℤ)) *
      (1 - liouville (n-p.val))) ≤ ∑ p ∈ roughWindow n,
      4 * (if (n-p.val).Prime then (1:ℤ) else 0) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,_,hm,hr⟩ := mem_filter.mp hp
    have hu := factors_lt_five hm (Nat.sub_le n p.val) hr
    have hl := cardFactors_pos_iff_one_lt.mpr hm
    have ht := rough_triple_two_small hm (Nat.sub_le n p.val) hr
    simp only [liouville_apply (by omega : n-p.val ≠ 0), ← cardFactors_eq_one_iff_prime]
    interval_cases cardFactors (n-p.val) <;> norm_num <;> omega
  simpa only [← mul_sum, sum_boole] using h

end GoldbachATG

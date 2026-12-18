import GoldbachATG.AsymptoticAnalyticBridge
import GoldbachATG.WeightedBridge
import GoldbachATG.Residue
import Mathlib.NumberTheory.Chebyshev

namespace GoldbachATG

/-- The old all-integer quantifier fails on an infinite progression. -/
theorem count_six_mul_add_eleven (k : ℕ) : goldbachCount (6*k+11) = 0 := by
  by_contra! h
  obtain ⟨p,q,hp,hq,he⟩ := goldbachCount_pos_iff.mp (Nat.pos_of_ne_zero h)
  have a := prime_mod_six hp
  have b := prime_mod_six hq
  omega

theorem no_all_integer_tail {δ : ℝ} (hd : 0 < δ) : ¬ (∃ N : ℕ, ∀ n : ℕ, max N 4 ≤ n →
      δ * n / (Real.log n)^2 ≤ (goldbachCount n : ℝ)) := by
  rintro ⟨N,hN⟩
  have h := hN (6*N+11) (by omega)
  rw [count_six_mul_add_eleven, Nat.cast_zero] at h
  have hl : 0 < Real.log ((6*N+11 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 6*N+11 by omega))
  exact (not_lt_of_ge h) (by positivity)

theorem no_all_integer_density {δ : ℝ} (hd : 0 < δ) : ¬ (∀ n : ℕ, 4 ≤ n →
      δ * n / (Real.log n)^2 ≤ (goldbachCount n : ℝ)) :=
  fun h => no_all_integer_tail hd ⟨4, fun n hn => h n (by omega)⟩

/-- A weighted estimate costs at most two logarithms on passing to ATG rank. -/
theorem logCorr_le_rank_log_sq (n : ℕ) :
    goldbachLogCorr n ≤ (((flattenInt n).map (fun z => (z : ℚ))).rank : ℝ) * (Real.log n)^2 := by
  rw [rank_flattenInt_eq, ← goldbachIndexSet_card_eq_goldbachCount,
    goldbachLogCorr_eq_sum, ← Finset.sum_filter]
  change (∑ p ∈ goldbachIndexSet n, Real.log p * Real.log (n-p)) ≤ _
  calc
    _ ≤ ∑ _p ∈ goldbachIndexSet n, (Real.log n)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hle,ha,hb⟩ := mem_goldbachIndexSet.mp hp
      have hpa : (1:ℝ) ≤ p := by exact_mod_cast ha.one_lt.le
      have hpb : (1:ℝ) ≤ ((n-p : ℕ) : ℝ) := by exact_mod_cast hb.one_lt.le
      have hpn : (p : ℝ) ≤ n := by exact_mod_cast hle
      rw [← Nat.cast_sub hle, sq]
      refine mul_le_mul (Real.log_le_log (by linarith : (0:ℝ) < p) hpn) ?_
        (Real.log_nonneg hpb) (Real.log_nonneg (hpa.trans hpn))
      exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n p)
    _ = _ := by simp

/-- Only even inputs, a shared explicit cutoff, and mere existence below it. -/
theorem strong_of_even_weighted_tail (N : ℕ) {c : ℝ} (hc : 0 < c)
    (base : ∀ n, 4 ≤ n → Even n → n < N → IsGoldbachSum n)
    (tail : ∀ n : ℕ, 4 ≤ n → Even n → N ≤ n → c * n ≤ goldbachLogCorr n) :
    StrongGoldbach := by
  intro n hn he
  rcases lt_or_ge n N with h | h
  · exact base n hn he h
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr := (tail n hn he h).trans (logCorr_le_rank_log_sq n)
  apply goldbachCount_pos_iff.mp
  apply (goldbachCount_pos_iff_rank_pos n).mpr
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul] at hr
  exact (not_lt_of_ge hr) (mul_pos hc hn')

open ArithmeticFunction Finset

noncomputable def mangoldtPair (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), vonMangoldt i * vonMangoldt (n-i)

private theorem vm_bound {i n : ℕ} (hi : i ≤ n) : vonMangoldt i ≤ Real.log n := by
  by_cases h : i = 0
  · subst i
    simpa using (vonMangoldt_nonneg (n := n)).trans vonMangoldt_le_log
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hi))

/-- Both endpoints can be proper prime powers. Counting their union by its two
projections loses a factor of two but needs no hypothesis about primes in pairs. -/
theorem mangoldtPair_bound_exact (n : ℕ) :
    mangoldtPair n ≤ goldbachLogCorr n +
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := by
  let e := fun i : ℕ => if i.Prime then (0:ℝ) else vonMangoldt i
  have he : ∑ i ∈ range (n+1), e i = Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    have hi : range (n+1) = insert 0 (Ioc 0 n) := by ext; simp
    rw [hi, sum_insert (by simp)]
    simp [e]
  have hr : ∑ i ∈ range (n+1), e (n-i) = ∑ i ∈ range (n+1), e i := by
    simpa using sum_range_reflect e (n+1)
  unfold mangoldtPair goldbachLogCorr
  calc
    _ ≤ ∑ i ∈ range (n+1), (logPrimeWeight i * logPrimeWeight (n-i) +
        (e i + e (n-i)) * Real.log n) := by
      apply sum_le_sum
      intro i hi
      have ha := vm_bound (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi))
      have hb := vm_bound (Nat.sub_le n i)
      have h₁ := mul_le_mul_of_nonneg_left hb (vonMangoldt_nonneg (n := i))
      have h₂ := mul_le_mul_of_nonneg_left ha (vonMangoldt_nonneg (n := n-i))
      have hl := (vonMangoldt_nonneg (n := i)).trans ha
      by_cases a : i.Prime <;> by_cases b : (n-i).Prime
      · simp [e, a, b, logPrimeWeight, vonMangoldt_apply_prime a, vonMangoldt_apply_prime b]
      · simp only [e, a, b, logPrimeWeight, ite_true, ite_false]; linarith
      · simp only [e, a, b, logPrimeWeight, ite_true, ite_false]; linarith
      · simp only [e, a, b, logPrimeWeight, ite_false]
        nlinarith [mul_nonneg (vonMangoldt_nonneg (n := n-i)) hl]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_add_distrib, hr, he, two_mul]

theorem mangoldtPair_bound (n : ℕ) (hn : 1 ≤ n) :
    mangoldtPair n ≤ goldbachLogCorr n + 4 * Real.sqrt n * (Real.log n)^2 := by
  have h := Chebyshev.psi_sub_theta_le (x := n) (by exact_mod_cast hn)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  linarith [mangoldtPair_bound_exact n, mul_le_mul_of_nonneg_right h hl]

theorem mangoldtPair_rank_bound (n : ℕ) (hn : 1 ≤ n) :
    mangoldtPair n ≤ ((((flattenInt n).map (fun z => (z : ℚ))).rank : ℝ) +
      4 * Real.sqrt n) * (Real.log n)^2 := by
  rw [add_mul]
  exact (mangoldtPair_bound n hn).trans (add_le_add_left (logCorr_le_rank_log_sq n) _)

/-- The arithmetic input is the excess itself, not positivity of the rank. -/
noncomputable def mangoldtExcessForwardInput (n : ℕ) (hn : 1 ≤ n)
    (h : 4 * Real.sqrt n * (Real.log n)^2 < mangoldtPair n) : ForwardInput n where
  input := 4 * Real.sqrt n * (Real.log n)^2 < mangoldtPair n
  hinput := h
  bridge := fun hx => rank_pos_of_logCorr_pos n (by linarith [mangoldtPair_bound n hn])

/-- The exact one-variable correction also suffices, without any cutoff. -/
noncomputable def primePowerForwardInput (n : ℕ)
    (h : 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n < mangoldtPair n) :
    ForwardInput n where
  input := 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n < mangoldtPair n
  hinput := h
  bridge := fun hx => rank_pos_of_logCorr_pos n (by linarith [mangoldtPair_bound_exact n])

/-- A counterexample would force a pointwise square-root-size upper bound. -/
theorem rank_zero_mangoldt_cap (n : ℕ) (hn : 1 ≤ n)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    mangoldtPair n ≤ 4 * Real.sqrt n * (Real.log n)^2 := by
  have h := logCorr_le_rank_log_sq n
  rw [hz, Nat.cast_zero, zero_mul] at h
  linarith [mangoldtPair_bound n hn]

theorem strong_of_mangoldt_excess (N : ℕ)
    (base : ∀ n, 4 ≤ n → Even n → n < N → IsGoldbachSum n)
    (tail : ∀ n : ℕ, 4 ≤ n → Even n → N ≤ n →
      4 * Real.sqrt n * (Real.log n)^2 < mangoldtPair n) : StrongGoldbach := by
  intro n hn he
  rcases lt_or_ge n N with h | h
  · exact base n hn he h
  apply goldbachCount_pos_iff.mp
  apply (goldbachCount_pos_iff_rank_pos n).mpr
  let f := mangoldtExcessForwardInput n (by omega) (tail n hn he h)
  exact f.bridge f.hinput

end GoldbachATG

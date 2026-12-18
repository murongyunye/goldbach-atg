import GoldbachATG.ReflectedDivisor

/-! Quantitative removal of the non-unit progressions, rather than an assumption
that the reflected argument is always a unit. -/
namespace GoldbachATG
open ArithmeticFunction Finset

/-- Among the multiples of p only p-powers contribute; their total weight is
bounded by the log of the largest p-power below the cutoff. -/
theorem vm_multiples_le_log {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (s : Finset ℕ) (hs : ∀ i ∈ s, p ∣ i ∧ i ≤ n) :
    ∑ i ∈ s, vonMangoldt i ≤ Real.log n := by
  let a := p ^ Nat.log p n
  have ha : 0 < a := pow_pos hp.pos _
  have hsub : s.filter (fun i => vonMangoldt i ≠ 0) ⊆ a.divisors := by
    intro i hi
    obtain ⟨his,hiw⟩ := mem_filter.mp hi
    obtain ⟨hpi,hin⟩ := hs i his
    obtain ⟨q,k,hq,_,rfl⟩ := (isPrimePow_nat_iff i).mp (vonMangoldt_ne_zero_iff.mp hiw)
    have he := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpi)
    subst q
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hin),ha.ne'⟩
  calc
    _ = ∑ i ∈ s with vonMangoldt i ≠ 0, vonMangoldt i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp_all only [not_not]
    _ ≤ ∑ i ∈ a.divisors, vonMangoldt i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [vonMangoldt_sum]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p hn)

theorem nonunit_progression_le_log {d n : ℕ} (hn : n ≠ 0) (hd : ¬ d.Coprime n) :
    progressionMass n d ≤ Real.log n := by
  obtain ⟨p,hp,hpd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hd
  apply vm_multiples_le_log hp hn
  intro i hi
  obtain ⟨hi',hdi,_⟩ := mem_filter.mp hi
  have hle := Nat.le_of_lt_succ (mem_range.mp hi')
  exact ⟨(Nat.dvd_sub_iff_right hle hpn).mp (hpd.trans hdi), hle⟩

noncomputable def unitCost (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 (n/2) with d.Coprime n, vonMangoldt d * progressionMass n d

/-- Only the distinct prime factors of n enter the loss. -/
theorem nonunit_weight_on (n : ℕ) (hn : n ≠ 0) (t : Finset ℕ) (ht : ∀ i ∈ t, i ≤ n) :
    (∑ d ∈ t with ¬ d.Coprime n, vonMangoldt d) ≤
      (n.primeFactors.card : ℝ) * Real.log n := by
  let s := t.filter (fun d => ¬ d.Coprime n)
  calc
    _ ≤ ∑ d ∈ s, ∑ p ∈ n.primeFactors, if p ∣ d then vonMangoldt d else 0 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨p,hp,hpd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hd).2
      have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
      simpa [hpd] using single_le_sum (f := fun p => if p ∣ d then vonMangoldt d else 0)
        (fun _ _ => by split <;> simp [vonMangoldt_nonneg]) hmem
    _ ≤ ∑ _p ∈ n.primeFactors, Real.log n := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter]
      apply vm_multiples_le_log (Nat.mem_primeFactors.mp hp).1 hn
      intro i hi
      obtain ⟨his,hpi⟩ := mem_filter.mp hi
      exact ⟨hpi, ht i (mem_filter.mp his).1⟩
    _ = _ := by simp

theorem nonunit_weight_le (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ Ioc 0 (n/2) with ¬ d.Coprime n, vonMangoldt d) ≤
      (n.primeFactors.card : ℝ) * Real.log n :=
  nonunit_weight_on n hn _ fun _ hi => (mem_Ioc.mp hi).2.trans (Nat.div_le_self _ _)

theorem divisorCost_unit_bound (n : ℕ) (hn : n ≠ 0) :
    divisorCost n ≤ unitCost n + (n.primeFactors.card : ℝ) * (Real.log n)^2 := by
  unfold divisorCost unitCost
  rw [← sum_filter_add_sum_filter_not (Ioc 0 (n/2)) (fun d => d.Coprime n)]
  apply add_le_add_right
  calc
    _ ≤ ∑ d ∈ Ioc 0 (n/2) with ¬ d.Coprime n, vonMangoldt d * Real.log n := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      exact nonunit_progression_le_log hn (mem_filter.mp hd).2
    _ ≤ _ := by
      rw [← sum_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (nonunit_weight_le n hn)
        (vonMangoldt_nonneg.trans vonMangoldt_le_log)

theorem unit_stair_floor (n k : ℕ) (hn : n ≠ 0) :
    stairMass n k - unitCost n - (n.primeFactors.card : ℝ) * (Real.log n)^2 ≤ mangoldtPair n := by
  linarith [stair_lower_bound n k, divisorCost_unit_bound n hn]

/-- For even n and d > n/3 the only admissible quotient is 2. Thus the
reflected index is even, and distinct d give distinct indices. -/
theorem upper_third_cost {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∑ d ∈ Ioc (n/3) (n/2), vonMangoldt d * progressionMass n d) ≤ (Real.log n)^2 := by
  let s := Ioc (n/3) (n/2)
  have bounds (d : ℕ) (hd : d ∈ s) : n < 3*d ∧ 2*d ≤ n := by
    have := mem_Ioc.mp hd
    omega
  have eq (d : ℕ) (hd : d ∈ s) : progressionMass n d = vonMangoldt (n-2*d) := by
    unfold progressionMass
    have hb := bounds d hd
    rw [sum_eq_single_of_mem (n-2*d)]
    · rw [mem_filter, mem_range, Nat.sub_sub_self hb.2]
      exact ⟨by omega, dvd_mul_left _ _, le_rfl⟩
    · intro i hi hne
      obtain ⟨hi',⟨k,hk⟩,hl⟩ := mem_filter.mp hi
      have := mem_range.mp hi'
      have h3 : k < 3 := by
        by_contra! h
        have := Nat.mul_le_mul_left d h
        omega
      interval_cases k <;> omega
  have inj : Set.InjOn (fun d => n-2*d) (↑s : Set ℕ) := by
    intro d hd e he' h
    have := bounds d hd
    have := bounds e he'
    dsimp at h
    omega
  calc
    _ ≤ ∑ d ∈ s, Real.log n * vonMangoldt (n-2*d) := by
      refine sum_le_sum fun d hd => ?_
      rw [eq d hd]
      have hb := bounds d hd
      exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < d by omega))
          (by exact_mod_cast (show d ≤ n by omega)))) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← mul_sum, ← sum_image inj, sq]
      refine mul_le_mul_of_nonneg_left (vm_multiples_le_log Nat.prime_two hn _ ?_)
        (vonMangoldt_nonneg.trans vonMangoldt_le_log)
      intro i hi
      obtain ⟨d,_,rfl⟩ := mem_image.mp hi
      exact ⟨Nat.dvd_sub (even_iff_two_dvd.mp he) (dvd_mul_right _ _), Nat.sub_le _ _⟩

/-- A zero rank forces the unit progressions alone to absorb almost the whole
staircase. The two error terms are unconditional and depend only on n. -/
theorem rank_zero_unit_floor (n k : ℕ) (hn : n ≠ 0)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    stairMass n k - (n.primeFactors.card : ℝ) * (Real.log n)^2 -
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n ≤ unitCost n := by
  have h := logCorr_le_rank_log_sq n
  rw [hz, Nat.cast_zero, zero_mul] at h
  linarith [unit_stair_floor n k hn, mangoldtPair_bound_exact n]

/-- Switch sums before removing non-units. Both the modulus and the quotient
are units whenever i is, so one loss pays for both restrictions. -/
noncomputable def siftedCost (n B : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 (n/2) with d.Coprime n ∧ B*d ≤ n,
    vonMangoldt d * ∑ i ∈ range (n+1) with i.Coprime n ∧ d ∣ n-i ∧ B*d ≤ n-i,
      vonMangoldt i

theorem divisorCost_sifted (n B : ℕ) (hn : n ≠ 0) (hb : 2 ≤ B)
    (gap : ∀ k : ℕ, 2 ≤ k → k < B → ¬ k.Coprime n) :
    divisorCost n ≤ siftedCost n B + (n.primeFactors.card : ℝ) * (Real.log n)^2 := by
  let D := Ioc 0 (n/2)
  let T := range (n+1)
  let row := fun i => ∑ d ∈ D with d ∣ n-i ∧ 2*d ≤ n-i, vonMangoldt d
  have swap : divisorCost n = ∑ i ∈ T, vonMangoldt i * row i := by
    unfold divisorCost progressionMass row D T
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
    split <;> ring
  rw [swap, ← sum_filter_add_sum_filter_not T (fun i => i.Coprime n)]
  apply add_le_add
  · unfold siftedCost row D T
    simp_rw [sum_filter, mul_sum, ite_sum_zero]
    rw [sum_comm (s := Ioc 0 (n/2))]
    refine sum_le_sum fun i hi => sum_le_sum fun d hd => ?_
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    have hd0 := (mem_Ioc.mp hd).1
    by_cases hu : i.Coprime n ∧ d ∣ n-i ∧ 2*d ≤ n-i
    · obtain ⟨hiu,hdv,h2⟩ := hu
      have hq := ((Nat.coprime_sub_self_right hin) |>.mpr hiu)
      have hqn : (n-i).Coprime n := by
        have hh := (Nat.coprime_sub_self_right (Nat.sub_le n i)).mp
        rw [Nat.sub_sub_self hin] at hh
        exact hh hq.symm
      obtain ⟨k,hk⟩ := hdv
      have hk2 : 2 ≤ k := by
        rw [hk, mul_comm 2] at h2
        exact (Nat.le_of_mul_le_mul_left h2 hd0)
      have hdu : d.Coprime n := hqn.of_dvd_left ⟨k,hk⟩
      have hku : k.Coprime n := hqn.of_dvd_left ⟨d, hk.trans (mul_comm _ _)⟩
      have hkB : B ≤ k := le_of_not_gt fun h => gap k hk2 h hku
      have hBd : B*d ≤ n-i := by rw [hk, mul_comm B]; exact Nat.mul_le_mul_left d hkB
      have hdv : d ∣ n-i := ⟨k,hk⟩
      have hdn := hBd.trans (Nat.sub_le n i)
      split_ifs <;> first | exact le_of_eq (mul_comm _ _) | tauto
    · have hzero : ¬(i.Coprime n ∧ d ∣ n-i ∧ B*d ≤ n-i) :=
        fun h => hu ⟨h.1,h.2.1,(Nat.mul_le_mul_right d hb).trans h.2.2⟩
      split_ifs <;> first | simp only [mul_zero, le_refl]; done | tauto
  · have hr (i : ℕ) : row i ≤ Real.log n := by
      have hs : D.filter (fun d => d ∣ n-i ∧ 2*d ≤ n-i) ⊆ (n-i).divisors := by
        intro d hd
        obtain ⟨hd',hdv,h2⟩ := mem_filter.mp hd
        have := (mem_Ioc.mp hd').1
        exact Nat.mem_divisors.mpr ⟨hdv, by omega⟩
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
      rw [vonMangoldt_sum]
      by_cases h : n-i = 0
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le n i)
    calc
      _ ≤ ∑ i ∈ T with ¬ i.Coprime n, vonMangoldt i * Real.log n :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) vonMangoldt_nonneg
      _ ≤ _ := by
        rw [← sum_mul, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (nonunit_weight_on n hn T fun _ hi =>
          Nat.le_of_lt_succ (mem_range.mp hi)) (vonMangoldt_nonneg.trans vonMangoldt_le_log)

theorem divisorCost_sifted_even (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    divisorCost n ≤ siftedCost n 3 + (n.primeFactors.card : ℝ) * (Real.log n)^2 := by
  apply divisorCost_sifted n 3 hn (by decide)
  intro k hk hk' hkn
  obtain rfl : k = 2 := by omega
  exact Nat.prime_two.coprime_iff_not_dvd.mp hkn (even_iff_two_dvd.mp he)

theorem divisorCost_sifted_thirty (n : ℕ) (hn : n ≠ 0) (hd : 30 ∣ n) :
    divisorCost n ≤ siftedCost n 7 + (n.primeFactors.card : ℝ) * (Real.log n)^2 := by
  apply divisorCost_sifted n 7 hn (by decide)
  intro k hk hk' hkn
  have hbad : ¬ k.Coprime 30 := by interval_cases k <;> decide
  exact hbad (hkn.of_dvd_right hd)

theorem rank_zero_sifted_floor (n k : ℕ) (hn : n ≠ 0) (he : Even n)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    stairMass n k - (n.primeFactors.card : ℝ) * (Real.log n)^2 -
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n ≤ siftedCost n 3 := by
  have h := logCorr_le_rank_log_sq n
  rw [hz, Nat.cast_zero, zero_mul] at h
  linarith [stair_lower_bound n k, divisorCost_sifted_even n hn he, mangoldtPair_bound_exact n]

end GoldbachATG

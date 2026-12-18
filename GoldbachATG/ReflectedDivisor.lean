import GoldbachATG.EvenPointwise

/-! A pointwise lower bound using only one-variable Chebyshev mass and
progression sums at proper divisors. No distribution assumption is made. -/
namespace GoldbachATG
open Finset ArithmeticFunction

/-- Single logarithm moment before the proper divisors are removed. -/
noncomputable def reflectedMoment (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), vonMangoldt i * Real.log ((n-i : ℕ) : ℝ)

/-- Progression i = n mod d, with n-i at least twice d. -/
noncomputable def progressionMass (n d : ℕ) : ℝ :=
  ∑ i ∈ range (n+1) with d ∣ n-i ∧ 2*d ≤ n-i, vonMangoldt i

noncomputable def divisorCost (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 (n/2), vonMangoldt d * progressionMass n d

private theorem splitLog (q : ℕ) :
    Real.log (q : ℝ) = vonMangoldt q + ∑ d ∈ q.properDivisors, vonMangoldt d := by
  by_cases h : q = 0
  · simp [h]
  rw [← vonMangoldt_sum, ← Nat.cons_self_properDivisors h, sum_cons]

private theorem proper_eq_filter {q n : ℕ} (hq : q ≤ n) :
    q.properDivisors = (Ioc 0 (n/2)).filter (fun d => d ∣ q ∧ 2*d ≤ q) := by
  ext d
  rw [Nat.mem_properDivisors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hd,hl⟩
    have h2 : 2*d ≤ q := by
      obtain ⟨k,hk⟩ := hd
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      rw [hk, mul_comm 2]
      exact Nat.mul_le_mul_left d hk2
    have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    exact ⟨⟨hp, by omega⟩, hd, h2⟩
  · rintro ⟨⟨hp,_⟩,hd,h2⟩
    exact ⟨hd, by omega⟩

theorem reflectedMoment_eq (n : ℕ) :
    reflectedMoment n = mangoldtPair n + divisorCost n := by
  unfold reflectedMoment mangoldtPair divisorCost progressionMass
  simp_rw [splitLog, mul_add]
  rw [sum_add_distrib]
  congr 1
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm (s := Ioc 0 (n/2))]
  refine sum_congr rfl fun i _ => ?_
  rw [proper_eq_filter (Nat.sub_le n i), sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split <;> ring

/-- Restricting to a free initial segment supplies an unconditional positive term. -/
theorem reflectedMoment_floor {m n : ℕ} (hm : m < n) :
    Chebyshev.psi m * Real.log ((n-m : ℕ) : ℝ) ≤ reflectedMoment n := by
  rw [Chebyshev.psi, Nat.floor_natCast, sum_mul]
  have hsub : Ioc 0 m ⊆ range (n+1) := by
    intro i hi
    simp only [mem_Ioc, mem_range] at *
    omega
  calc
    _ ≤ ∑ i ∈ Ioc 0 m, vonMangoldt i * Real.log ((n-i : ℕ) : ℝ) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      exact Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hm)
        (by exact_mod_cast Nat.sub_le_sub_left (mem_Ioc.mp hi).2 n)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      mul_nonneg vonMangoldt_nonneg (vonMangoldt_nonneg.trans vonMangoldt_le_log)

/-- Necessary concentration of the progression sums if the ATG rank vanishes. -/
theorem rank_zero_forces_cost {m n : ℕ} (hm : m < n)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    Chebyshev.psi m * Real.log ((n-m : ℕ) : ℝ) - 4 * Real.sqrt n * (Real.log n)^2 ≤
      divisorCost n := by
  linarith [reflectedMoment_floor hm, reflectedMoment_eq n,
    rank_zero_mangoldt_cap n (by omega) hz]

private theorem stair_le_log (q k : ℕ) :
    (∑ j ∈ range k, if 2^(j+1) ≤ q then Real.log 2 else 0) ≤ Real.log (q : ℝ) := by
  induction k with
  | zero => simpa using (vonMangoldt_nonneg (n := q)).trans vonMangoldt_le_log
  | succ k ih =>
    by_cases h : 2^(k+1) ≤ q
    · have hu : ∀ j ∈ range (k+1), 2^(j+1) ≤ q := fun j hj =>
        le_trans (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hj)) h
      have hh : (2:ℝ)^(k+1) ≤ q := by exact_mod_cast h
      have hl := Real.log_le_log (by positivity) hh
      rw [Real.log_pow] at hl
      refine le_trans (sum_le_sum (g := fun _ => Real.log 2) fun j hj => ?_) ?_
      · simp [hu j hj]
      · simpa [nsmul_eq_mul] using hl
    · simpa [sum_range_succ, h] using ih

noncomputable def stairMass (n k : ℕ) : ℝ :=
  ∑ j ∈ range k, Chebyshev.psi ((n-2^(j+1) : ℕ) : ℝ) * Real.log 2

theorem stairMass_le_moment (n k : ℕ) : stairMass n k ≤ reflectedMoment n := by
  have hstep (j : ℕ) : Chebyshev.psi ((n-2^(j+1) : ℕ) : ℝ) * Real.log 2 =
      ∑ i ∈ range (n+1), vonMangoldt i * (if 2^(j+1) ≤ n-i then Real.log 2 else 0) := by
    rw [Chebyshev.psi, Nat.floor_natCast, sum_mul]
    symm
    rw [← sum_subset (s₁ := Ioc 0 (n-2^(j+1)))]
    · apply sum_congr rfl
      intro i hi
      have := mem_Ioc.mp hi
      simp [show 2^(j+1) ≤ n-i by omega]
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)))
    · intro i hi hx
      by_cases hi0 : i = 0
      · simp [hi0]
      simp only [mem_Ioc] at hx
      have hp : 0 < 2^(j+1) := by positivity
      simp [show ¬ 2^(j+1) ≤ n-i by omega]
  unfold stairMass reflectedMoment
  simp_rw [hstep]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (stair_le_log _ _) vonMangoldt_nonneg

theorem stair_lower_bound (n k : ℕ) : stairMass n k - divisorCost n ≤ mangoldtPair n := by
  linarith [stairMass_le_moment n k, reflectedMoment_eq n]

end GoldbachATG

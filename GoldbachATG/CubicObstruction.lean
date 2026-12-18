import GoldbachATG.UnitProgressions

/-! For n = 1 mod 3, a prime square either has base 3 or forces its
partner to be divisible by 3. Higher powers have a small prime base.
A single union bound charges both phenomena to the same set of primes. -/
namespace GoldbachATG
open ArithmeticFunction Finset

private theorem logWeightCap {i n : ℕ} (hi : i ≤ n) : vonMangoldt i ≤ Real.log n := by
  by_cases h : i = 0
  · subst i
    simpa using (vonMangoldt_nonneg (n := n)).trans vonMangoldt_le_log
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hi))

/-- Charge an endpoint to one of the primes dividing it. -/
private noncomputable def charge (S : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ p ∈ S, if p ∣ i then vonMangoldt i else 0

private theorem charge_nonneg (S : Finset ℕ) (i : ℕ) : 0 ≤ charge S i :=
  sum_nonneg fun _ _ => by split <;> simp [vonMangoldt_nonneg]

private theorem charge_sum (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ range (n+1), charge S i ≤ (S.card : ℝ) * Real.log n := by
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ S, Real.log n := by
      refine sum_le_sum fun p h => ?_
      rw [← sum_filter]
      apply vm_multiples_le_log (hp p h) hn
      intro i hi
      obtain ⟨hm,hd⟩ := mem_filter.mp hi
      exact ⟨hd,Nat.le_of_lt_succ (mem_range.mp hm)⟩
    _ = _ := by simp

private theorem charged_product {S : Finset ℕ} {i j n : ℕ} (hj : j ≤ n)
    (h : ∃ p ∈ S, p ∣ i) :
    vonMangoldt i * vonMangoldt j ≤ (charge S i + charge S j) * Real.log n := by
  obtain ⟨p,hp,hd⟩ := h
  have hle : vonMangoldt i ≤ charge S i := by
    simpa [charge, hd] using single_le_sum (f := fun q => if q ∣ i then vonMangoldt i else 0)
      (fun _ _ => by split <;> simp [vonMangoldt_nonneg]) hp
  exact mul_le_mul (hle.trans (le_add_of_nonneg_right (charge_nonneg _ _)))
    (logWeightCap hj) vonMangoldt_nonneg (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _))

private theorem power_cover {n c p k : ℕ} (hc : 3 ≤ c) (hn : n < (c+1)^3)
    (hr : n % 3 = 1) (hp : p.Prime) (hk : 2 ≤ k) (hle : p^k ≤ n) :
    ∃ q ∈ (Icc 2 c).filter Nat.Prime, q ∣ p^k ∨ q ∣ n-p^k := by
  by_cases h : p ≤ c
  · exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩,
      Or.inl (dvd_pow_self p (by omega))⟩
  have hk2 : k = 2 := by
    by_contra hne
    have h1 := Nat.pow_le_pow_left (show c+1 ≤ p by omega) 3
    have h2 := Nat.pow_le_pow_right hp.pos (show 3 ≤ k by omega)
    exact hn.not_ge (h1.trans (h2.trans hle))
  subst k
  refine ⟨3, mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hc⟩,Nat.prime_three⟩, Or.inr ?_⟩
  have h3 : p % 3 ≠ 0 := fun hz => h (by
    have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega)
  have hs : p^2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with a|a <;> rw [a]
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

private theorem restricted_cap {n c : ℕ} (hn0 : n ≠ 0)
    (P : ℕ → Prop) [DecidablePred P]
    (cover : ∀ p k : ℕ, p.Prime → 2 ≤ k → p^k ≤ n → P (p^k) →
      ∃ q ∈ (Icc 2 c).filter Nat.Prime, q ∣ p^k ∨ q ∣ n-p^k)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    (∑ i ∈ range (n+1) with P i ∧ P (n-i), vonMangoldt i * vonMangoldt (n-i)) ≤
      2 * (((Icc 2 c).filter Nat.Prime).card : ℝ) * (Real.log n)^2 := by
  let S := (Icc 2 c).filter Nat.Prime
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
  have hcover (i j : ℕ) (hij : i+j = n) (hi : vonMangoldt i ≠ 0) (hpi : ¬ i.Prime) (hP : P i) :
      ∃ p ∈ S, p ∣ i ∨ p ∣ j := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff i).mp (vonMangoldt_ne_zero_iff.mp hi)
    have hk2 : 2 ≤ k := by
      by_contra! h
      rw [show k = 1 by omega, pow_one] at hpi
      exact hpi hp
    have h := cover p k hp hk2 (by omega) hP
    rwa [show n-p^k = j by omega] at h
  have hpoint (i j : ℕ) (hij : i+j = n) (a : P i) (b : P j) :
      vonMangoldt i * vonMangoldt j ≤ (charge S i + charge S j) * Real.log n := by
    have hpos := mul_nonneg (add_nonneg (charge_nonneg S i) (charge_nonneg S j)) hlog
    by_cases hi : vonMangoldt i = 0
    · simpa [hi] using hpos
    by_cases hj : vonMangoldt j = 0
    · simpa [hj] using hpos
    have h : ∃ p ∈ S, p ∣ i ∨ p ∣ j := by
      by_cases hpi : i.Prime
      · have hpj : ¬ j.Prime := fun hpj => by
          have hcnt := goldbachCount_pos_iff.mpr ⟨i,j,hpi,hpj,hij⟩
          exact (Nat.ne_of_gt ((goldbachCount_pos_iff_rank_pos n).mp hcnt)) hz
        obtain ⟨p,hp,hd⟩ := hcover j i (by omega) hj hpj b
        exact ⟨p,hp,hd.symm⟩
      exact hcover i j hij hi hpi a
    obtain ⟨p,hp,hd|hd⟩ := h
    · exact charged_product (by omega) ⟨p,hp,hd⟩
    · rw [mul_comm (vonMangoldt i), add_comm]
      exact charged_product (by omega) ⟨p,hp,hd⟩
  have hsum := charge_sum S (fun _ h => (mem_filter.mp h).2) hn0
  have href : ∑ i ∈ range (n+1), charge S (n-i) = ∑ i ∈ range (n+1), charge S i := by
    simpa using sum_range_reflect (charge S) (n+1)
  rw [sum_filter]
  calc
    _ ≤ ∑ i ∈ range (n+1), (charge S i + charge S (n-i)) * Real.log n := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      split
      next h => exact hpoint i (n-i) (by omega) h.1 h.2
      next => exact mul_nonneg (add_nonneg (charge_nonneg _ _) (charge_nonneg _ _)) hlog
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, href]
      change _ ≤ 2 * (S.card : ℝ) * (Real.log n)^2
      linarith [mul_le_mul_of_nonneg_right hsum hlog]

/-- The unrestricted convolution for residue 1 mod 3. -/
theorem rank_zero_cube_cap {n c : ℕ} (hc : 3 ≤ c) (hn : n < (c+1)^3)
    (hr : n % 3 = 1) (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    mangoldtPair n ≤ 2 * (((Icc 2 c).filter Nat.Prime).card : ℝ) * (Real.log n)^2 := by
  simpa [mangoldtPair] using restricted_cap (n := n) (c := c) (by omega) (fun _ => True)
    (fun _ _ hp hk hl _ => power_cover hc hn hr hp hk hl) hz

/-- Units mod 72 excluding all square and cube residues. -/
def mask72 (a : ℕ) : Prop := a % 8 ∈ ({3,5,7} : Finset ℕ) ∧
  a % 9 ∈ ({2,4,5,7} : Finset ℕ)

instance mask72Dec : DecidablePred mask72 := fun a => by unfold mask72; infer_instance

private theorem mask72_power {p k : ℕ} (hk : 2 ≤ k) (h : mask72 (p^k)) : 5 ≤ k := by
  have ns (x : ℕ) : (x^2) % 8 ∉ ({3,5,7} : Finset ℕ) := by
    rw [Nat.pow_mod]
    exact (show ∀ a : Fin 8, a.val^2 % 8 ∉ ({3,5,7} : Finset ℕ) by decide) ⟨x%8, by omega⟩
  have nc (x : ℕ) : (x^3) % 9 ∉ ({2,4,5,7} : Finset ℕ) := by
    rw [Nat.pow_mod]
    exact (show ∀ a : Fin 9, a.val^3 % 9 ∉ ({2,4,5,7} : Finset ℕ) by decide) ⟨x%9, by omega⟩
  by_contra! ht
  interval_cases k
  · exact ns p h.1
  · exact nc p h.2
  · have hh := h.1
    rw [show p^4 = (p^2)^2 by ring] at hh
    exact ns _ hh

noncomputable def maskedPair72 (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1) with mask72 i ∧ mask72 (n-i), vonMangoldt i * vonMangoldt (n-i)

/-- Unlike the cubic cap this applies to the masked sum, not the full sum. -/
theorem rank_zero_fifth_cap {n c : ℕ} (hn0 : n ≠ 0) (hn : n < (c+1)^5)
    (hz : ((flattenInt n).map (fun z => (z : ℚ))).rank = 0) :
    maskedPair72 n ≤ 2 * (((Icc 2 c).filter Nat.Prime).card : ℝ) * (Real.log n)^2 := by
  apply restricted_cap hn0 mask72 _ hz
  intro p k hp hk hl hm
  have hpc : p ≤ c := by
    by_contra! h
    exact hn.not_ge ((Nat.pow_le_pow_left h 5).trans
      ((Nat.pow_le_pow_right hp.pos (mask72_power hk hm)).trans hl))
  exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpc⟩,hp⟩,
    Or.inl (dvd_pow_self p (by omega))⟩

/- No even residue is lost locally. This is not a prime distribution result. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem mask72_local (n : ℕ) (he : Even n) :
    ∃ a b : ℕ, a < 72 ∧ b < 72 ∧ mask72 a ∧ mask72 b ∧ (a+b)%72 = n%72 := by
  have table : ∀ r : Fin 36, ∃ a : Fin 72,
      mask72 a.val ∧ mask72 ((2*r.val+72-a.val)%72) := by decide
  obtain ⟨t,rfl⟩ := he
  obtain ⟨a,ha,hb⟩ := table ⟨t%36, by omega⟩
  refine ⟨a.val,(2*(t%36)+72-a.val)%72,a.isLt,by omega,ha,hb,?_⟩
  omega

end GoldbachATG

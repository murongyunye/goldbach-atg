import GoldbachATG.GlobalChenRank

/-! Count first coordinates once, even if a factorization is not unique.
The external 1+a theorem is not assumed in the rank decomposition. -/
namespace GoldbachATG
open Finset
open scoped Classical

noncomputable def alphaRows (k d n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => p.Prime ∧ ∃ r q : ℕ,
    (r = 1 ∨ r.Prime) ∧ q.Prime ∧ n = p + r*q ∧ r^k ≤ q^d

noncomputable def leakageRows (k d n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ n = p + r*q ∧ r^k ≤ q^d

theorem alphaRows_nonempty_iff (k d n : ℕ) :
    (alphaRows k d n).Nonempty ↔ IsOnePlusAlphaSum k d n := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨_,hp,r,q,hr,hq,e,b⟩ := mem_filter.mp h
    exact ⟨p,r,q,hp,hr,hq,e,b⟩
  · rintro ⟨p,r,q,hp,hr,hq,e,b⟩
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,r,q,hr,hq,e,b⟩⟩

theorem alpha_rank_split (k d n : ℕ) :
    (alphaRows k d n).card = ((flattenInt n).map (fun z => (z : ℚ))).rank +
      (leakageRows k d n).card := by
  have hu : alphaRows k d n = goldbachIndexSet n ∪ leakageRows k d n := by
    ext p
    rw [mem_union, mem_goldbachIndexSet]
    constructor
    · intro h
      obtain ⟨hm,hp,r,q,hr,hq,e,b⟩ := mem_filter.mp h
      rcases hr with rfl|hr
      · rw [one_mul] at e
        exact Or.inl ⟨by omega,hp,by rwa [show n-p = q by omega]⟩
      exact Or.inr (mem_filter.mpr ⟨hm,hp,r,q,hr,hq,e,b⟩)
    · rintro (⟨hle,hp,hq⟩|h)
      · refine mem_filter.mpr ⟨mem_range.mpr (by omega),hp,1,n-p,Or.inl rfl,hq,by simp [hle],?_⟩
        rw [one_pow]
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
      obtain ⟨hm,hp,r,q,hr,hq,e,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hm,hp,r,q,Or.inr hr,hq,e,b⟩
  have hd : Disjoint (goldbachIndexSet n) (leakageRows k d n) := by
    apply disjoint_left.mpr
    intro p h g
    obtain ⟨_,_,r,q,hr,hq,e,_⟩ := mem_filter.mp g
    have hh := (mem_goldbachIndexSet.mp h).2.2
    rw [show n-p = r*q by omega] at hh
    exact semiprime_not_prime hr hq hh
  rw [hu, card_union_of_disjoint hd, goldbachIndexSet_card_eq_goldbachCount, rank_flattenInt_eq]

/-- Every surviving semiprime row has a factor in a restricted progression.
For (4,3) this gives r^7 ≤ (n-p)^3, versus r² ≤ n-p for (1,1). -/
theorem leakage_factor_bound {k d n p : ℕ} (h : p ∈ leakageRows k d n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n-p ∧ r^(k+d) ≤ (n-p)^d := by
  obtain ⟨_,_,r,q,hr,_,e,b⟩ := mem_filter.mp h
  rw [show n-p = r*q by omega]
  refine ⟨r,hr,dvd_mul_right _ _,?_⟩
  rw [pow_add,mul_pow,mul_comm (r^k)]
  exact Nat.mul_le_mul_left _ b

end GoldbachATG

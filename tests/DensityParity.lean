import GoldbachATG.AsymptoticAnalyticBridge
import GoldbachATG.Residue
open GoldbachATG

-- An unbounded family of counterexamples to the old domain, not just n = 11.
example (k : ℕ) : goldbachCount (6*k+11) = 0 := by
  by_contra! h
  obtain ⟨p,q,hp,hq,he⟩ := goldbachCount_pos_iff.mp (Nat.pos_of_ne_zero h)
  have a := prime_mod_six hp
  have b := prime_mod_six hq
  omega

example (δ : ℝ) : densityHyp δ ↔ ∀ n : ℕ, 4 ≤ n → Even n →
    δ * n / (Real.log n)^2 ≤ (goldbachCount n : ℝ) := Iff.rfl

example (δ : ℝ) : densityHypEventually δ ↔ ∃ N : ℕ, ∀ n : ℕ, max N 4 ≤ n → Even n →
    δ * n / (Real.log n)^2 ≤ (goldbachCount n : ℝ) := Iff.rfl

example (h : AnalyticDensityInput) (g : h.GRH) (s : h.spectral) : IsGoldbachSum 4 :=
  isGoldbachSum_of_analytic h g s (by decide) (by decide)

example (h : AnalyticDensityInput) (g : h.GRH) (s : h.spectral) :
    Even 11 → IsGoldbachSum 11 := isGoldbachSum_of_analytic h g s (by decide)

example : ¬ Even 11 := by decide

-- No finite checks below cutoff = 4. No density assumption is manufactured here.
example (h : AnalyticEventuallyInput) (hc : h.cutoff = 4) : EventuallyFiniteVerifier h := by
  intro _ _ n hn _ hlt
  omega

example (h : AnalyticEventuallyInput) (f : EventuallyFiniteVerifier h)
    (g : h.GRH) (s : h.spectral) {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    (h.bridge g s).1 * n / (Real.log n)^2 ≤ (goldbachCount n : ℝ) :=
  ((analyticInput_of_eventually h f).bridge g s).2.2 n hn he

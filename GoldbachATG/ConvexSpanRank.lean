/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.DivisibleRank

/-!
# Discrete convex-span vs flattening rank

The ATG framework measures a shared-index set `I` by the half-perimeter of its
convex hull, `Δ(I) = ½ ∫ width(u) du`, and charges weight `w(Y) = Σ Δ(I_ν) log d_ν`
to a shared tensor `Y`.  This module records the **one-dimensional discrete shadow**
of that relation, entirely Mathlib-internal and needing no analytic geometry:
for a finite set `S ⊆ ℕ` the convex hull is the real interval `[min S, max S]`,
whose diameter (the 1-D replacement of `Δ`) is `max S − min S`, and finiteness
gives `S.card ≤ diameter + 1`.  Specialising `S` to the Goldbach index set and
using `rank (ℚ-flattenInt n) = goldbachCount n = card S` yields
`rank ≤ diameter + 1`: geometric span controls flattening rank.

Honest boundary: this is the discrete 1-D shadow, **not** the ATG continuous
`Δ`/weight inequality and not any density or positivity result.  It does not
touch `ForwardInput.bridge` and does not advance the conjecture.
-/

namespace GoldbachATG
open scoped Classical BigOperators

/-- The 1-D convex-span (diameter) of a finite set of naturals: `max S − min S`.
Empty sets have diameter `0`. -/
noncomputable def convexSpan (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

/-- A nonempty finite set embeds into the integer interval `[min S, max S]`,
whose cardinal is `diameter + 1`; hence `S.card ≤ convexSpan S + 1`. -/
theorem card_le_span_add_one (S : Finset ℕ) (hS : S.Nonempty) :
    S.card ≤ convexSpan S + 1 := by
  classical
  have hsub : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  simp [convexSpan, hS]
  omega

/-- The Goldbach index count is bounded by the diameter of the index set plus one. -/
theorem goldbachCount_le_span_add_one (n : ℕ)
    (hS : (goldbachIndexSet n).Nonempty) :
    goldbachCount n ≤ convexSpan (goldbachIndexSet n) + 1 := by
  rw [← goldbachIndexSet_card_eq_goldbachCount]
  exact card_le_span_add_one (goldbachIndexSet n) hS

/-- Geometric span controls the flattening rank:
`rank (ℚ-flattenInt n) ≤ convexSpan (goldbachIndexSet n) + 1`. -/
theorem flatten_rank_le_span_add_one (n : ℕ)
    (hS : (goldbachIndexSet n).Nonempty) :
    Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) ≤
      convexSpan (goldbachIndexSet n) + 1 := by
  rw [rank_flattenInt_eq]
  exact goldbachCount_le_span_add_one n hS

/-- Monotonicity: enlarging the set cannot shrink the convex span
(when both are nonempty and the smaller is contained in the larger). -/
theorem convexSpan_mono {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T) :
    convexSpan S ≤ convexSpan T := by
  classical
  have hT : T.Nonempty := hS.mono hST
  simp only [convexSpan, hS, hT, dite_true]
  have hmin : T.min' hT ≤ S.min' hS := Finset.min'_le T (S.min' hS) (hST (Finset.min'_mem S hS))
  have hmax : S.max' hS ≤ T.max' hT := Finset.le_max' T (S.max' hS) (hST (Finset.max'_mem S hS))
  calc
    S.max' hS - S.min' hS ≤ T.max' hT - S.min' hS := Nat.sub_le_sub_right hmax _
    _ ≤ T.max' hT - T.min' hT := Nat.sub_le_sub_left hmin _

end GoldbachATG

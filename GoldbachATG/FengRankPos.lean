/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# FengRankPos — automatic rank positivity from the energy budget

This is a clean strengthening of the Feng §4.3 refinement ratio. The main
result of `SingularFeng` asks the caller to supply `hd : 0 < rank(Zr+Gr)`.
Here we prove that hypothesis is redundant when `ε < 1`:
`KernelBound.rank_sub_one_ge_of_energy` extracts `(1−ε²)·(n+1) ≤ rank(B)`
from the very same energy budget, and the left side is strictly positive once
`ε < 1`. When `ε ≥ 1` we have `(1−ε²) ≤ 0`, so the refinement-ratio left side
is nonpositive while `R ≥ 0`, and the inequality is trivial.

The resulting theorem needs **no `hd` hypothesis**: the caller supplies only
the energy budget, `R ≤ rank(B)`, `q+b > 0`, and gain nonnegativity. This is
a conditional refinement, not an unconditional proof of Goldbach positivity.
No axiom is added; all proofs use only the standard axioms.
本文件全部证明完整，不新增公理。
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import GoldbachATG.KernelBound
import GoldbachATG.SingularFeng
import GoldbachATG

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. Energy budget forces rank(B) > 0 when ε < 1 -/

/-- If `L = 1 − B` has Frobenius energy `≤ ε²·(n+1)` with `0 ≤ ε < 1`, then
    `B = Zr+Gr` has strictly positive rank. This removes the caller-side
    `hd : 0 < rank(Zr+Gr)` from the Feng refinement chain. -/
lemma rank_pos_of_energy_budget_lt_one {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hlt : ε < 1)
    (Zr Gr : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hE : (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr+Gr)) i j ^ 2)
      ≤ ε^2 * ((n+1 : ℕ) : ℝ)) :
    0 < (Zr + Gr).rank := by
  have hker := rank_sub_one_ge_of_energy
    ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr + Gr))
    (ε^2 * ((n+1 : ℕ) : ℝ)) hE
  have hsimp : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
        - ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr + Gr)) = Zr + Gr := by
    ext i j
    simp [Matrix.sub_apply]
  rw [hsimp] at hker
  simp only [Fintype.card_fin] at hker
  have he2 : ε^2 < (1 : ℝ) := by nlinarith [sq_nonneg (ε - 1), sq_nonneg ε]
  have hs : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hprod : (0 : ℝ) < (1 - ε^2) * ((n+1 : ℕ) : ℝ) :=
    mul_pos (sub_pos.mpr he2) hs
  have hpos : (0 : ℝ) < ((n+1 : ℕ) : ℝ) - ε^2 * ((n+1 : ℕ) : ℝ) := by
    nlinarith
  have hrankposR : (0 : ℝ) < (((Zr + Gr).rank : ℕ) : ℝ) := lt_of_lt_of_le hpos hker
  exact Nat.cast_pos.mp hrankposR

/-! ## 2. Feng refinement ratio without the hd hypothesis -/

/-- **Feng §4.3 refinement ratio, no rank-positivity hypothesis.** Same
    statement as `SingularFeng.goldbachCount_feng_singular` but the caller no
    longer supplies `0 < rank(Zr+Gr)`: for `ε < 1` it is derived from the
    energy budget (§1), and for `ε ≥ 1` the goal is trivial. -/
theorem goldbachCount_feng_singular_no_hd {n b q R : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hE : (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr+Gr)) i j ^ 2)
      ≤ ε^2 * ((n+1 : ℕ) : ℝ))
    (hRd : R ≤ (Zr + Gr).rank)
    (hqb : 0 < q + b)
    (hL' : Real.logb 2 (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ))
      ≤ 2 * (q : ℝ)) :
    (1 - ε^2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2
          (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ)) / 2)
      / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  by_cases hlt : ε < 1
  · have hd : 0 < (Zr + Gr).rank :=
      rank_pos_of_energy_budget_lt_one ε hε hlt Zr Gr hE
    exact goldbachCount_feng_singular ε hε Zi Ki Zr Gr hZ hG hrank hE hd hRd hqb hL'
  · have hge : (1 : ℝ) ≤ ε := le_of_not_gt hlt
    have hcoef : 1 - ε^2 ≤ 0 := by nlinarith [hge, sq_nonneg (ε - 1)]
    have hgain : 0 ≤ (q : ℝ) - Real.logb 2
          (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ)) / 2 := by
      rw [sub_nonneg, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hL']
    have hnum : (1 - ε^2) * (goldbachCount n : ℝ)
          * ((q : ℝ) - Real.logb 2
              (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ)) / 2) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hcoef (Nat.cast_nonneg _)) hgain
    have hden : 0 ≤ ((q + b : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiv : (1 - ε^2) * (goldbachCount n : ℝ)
          * ((q : ℝ) - Real.logb 2
              (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ)) / 2)
          / ((q + b : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hden
    exact le_trans hdiv (Nat.cast_nonneg _)

end GoldbachATG

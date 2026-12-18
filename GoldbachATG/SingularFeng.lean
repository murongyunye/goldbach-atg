/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# SingularFeng — Feng §4.3 exact refinement ratio for singular B, without hexpo

This module closes the last invertible/exponential gap in the Feng §4.3 chain.
`RefineBound.goldbachCount_refined_ratio_nat` and `FengConstant.goldbachCount_feng_exact`
both inherit from `RankBound` two hypotheses: `hdet : (Zr+Gr).det ≠ 0` (B invertible)
and `hexpo : b·R ≤ q·(s−R)`. `SubspaceDet` removed both at the divisibility step by
restricting the determinant lower bound to a rank(B)-dimensional nonsingular
submatrix. Here we splice that singular divisibility bound together with

  * `KernelBound.rank_sub_one_ge_of_energy`: (1−ε²)·(n+1) ≤ rank(B) from the
    same error budget ‖1−B‖²_F ≤ ε²·(n+1);
  * `FengConstant.frobenius_sq_le_of_error_budget`: C = (1+ε)²·(n+1) as the
    Frobenius ceiling;
  * `RefineBound.refined_ratio_bound`: merge the kernel bound with the log
    rearrangement `RefineBound.rank_ge_of_log_bound`.

The resulting theorem needs **neither `hdet` nor `hexpo`**; the gain term is
`q − log₂(C / rank(B)) / 2` (for rank(B) = n+1 this is exactly Feng's
`q − log₂(1+ε)`). Honest boundary: the caller still supplies the energy budget,
`rank(B) > 0`, `R ≤ rank(B)`, `q+b > 0`, and gain nonnegativity
`log₂(C / rank(B)) ≤ 2q`; this is a conditional refinement, not an unconditional
proof of Goldbach positivity. No axiom is added; all proofs use only the
standard axioms.
本文件全部证明完整，不新增公理。
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import GoldbachATG.RankBound
import GoldbachATG.RefineBound
import GoldbachATG.KernelBound
import GoldbachATG.FengConstant
import GoldbachATG.SubspaceDet
import GoldbachATG

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. Singular Feng refinement ratio -/

/-- **Feng §4.3 refinement ratio, singular B, no hexpo.** Under a dyadic grid
decomposition `Zr = Zi/2^b`, `Gr = 2^q·Ki` with grid rank `≤ R`, an energy
budget `‖1 − (Zr+Gr)‖²_F ≤ ε²·(n+1)`, and `d = rank(Zr+Gr) > 0`, `R ≤ d`,
`q+b > 0`, gain nonnegativity `log₂(C/d) ≤ 2q` (with `C = (1+ε)²·(n+1)`),
we get

    (1−ε²)·goldbachCount n·(q − log₂(C/d)/2)/(q+b) ≤ R.

Neither invertibility of `Zr+Gr` nor `b·R ≤ q·(s−R)` is required. -/
theorem goldbachCount_feng_singular {n b q R : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hE : (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr+Gr)) i j ^ 2)
      ≤ ε^2 * ((n+1 : ℕ) : ℝ))
    (hd : 0 < (Zr + Gr).rank) (hRd : R ≤ (Zr + Gr).rank)
    (hqb : 0 < q + b)
    (hL' : Real.logb 2 (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ))
      ≤ 2 * (q : ℝ)) :
    (1 - ε^2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2
          (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ)) / 2)
      / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  let C : ℝ := (1 + ε)^2 * ((n + 1 : ℕ) : ℝ)
  have hs : 0 < n + 1 := Nat.succ_pos n
  have hF : (∑ i : Fin (n+1), ∑ j : Fin (n+1), (Zr + Gr) i j ^ 2) ≤ C := by
    dsimp [C]
    exact frobenius_sq_le_of_error_budget ε hε (Zr + Gr) hE
  have hC : 0 < C := by
    dsimp [C]
    have hne : (1 + ε) ≠ 0 := by linarith
    exact mul_pos (sq_pos_of_ne_zero hne) (Nat.cast_pos.mpr hs)
  -- 奇异行列式下界（SubspaceDet，无 hdet / hexpo）
  have hsd := rank_lower_bound_of_singular_grid C hs hC Zi Ki Zr Gr hZ hG hrank
    hF hd hRd
  have hlogbound : (((Zr + Gr).rank : ℕ) : ℝ)
        * ((q : ℝ) - Real.logb 2 (C / ((Zr + Gr).rank : ℝ)) / 2)
        / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) :=
    rank_ge_of_log_bound q b R (Zr + Gr).rank
      (Real.logb 2 (C / ((Zr + Gr).rank : ℝ))) hqb hsd
  -- 核空间步：把能量预算变成 (1−ε²)(n+1) ≤ rank(B)
  have hker_rank : (1 - ε^2) * ((n + 1 : ℕ) : ℝ) ≤ (((Zr + Gr).rank : ℕ) : ℝ) := by
    have h0 := rank_sub_one_ge_of_energy
      ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr + Gr))
      (ε^2 * ((n+1 : ℕ) : ℝ)) hE
    have hsimp : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
          - ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr + Gr)) = Zr + Gr := by
      ext i j
      simp [Matrix.sub_apply]
    rw [hsimp] at h0
    simp only [Fintype.card_fin] at h0
    convert h0 using 1 ; ring_nf
  -- 合并核步与展平秩上界：(1−ε²)·goldbachCount ≤ rank(B)
  have hker_gc : (1 - ε^2) * (Fintype.card (Fin (goldbachCount n)) : ℝ)
      ≤ (((Zr + Gr).rank : ℕ) : ℝ) := by
    simp only [Fintype.card_fin]
    by_cases hε1 : ε ≤ 1
    · have hcoef : 0 ≤ 1 - ε^2 := by nlinarith [sq_nonneg ε]
      have hgc : (goldbachCount n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (goldbachCount_le_card_succ n)
      exact le_trans (mul_le_mul_of_nonneg_left hgc hcoef) hker_rank
    · have hcoef : 1 - ε^2 ≤ 0 := by nlinarith
      have hleft : (1 - ε^2) * (goldbachCount n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef (Nat.cast_nonneg _)
      exact le_trans hleft (Nat.cast_nonneg _)
  have hpos : 0 ≤ (q : ℝ) - Real.logb 2 (C / ((Zr + Gr).rank : ℝ)) / 2 := by
    rw [sub_nonneg, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    dsimp [C]
    linarith
  have hres := refined_ratio_bound (r := goldbachCount n) ε
    (Real.logb 2 (C / ((Zr + Gr).rank : ℝ)))
    hker_gc hlogbound hpos hqb
  dsimp [C] at hres
  simp only [Fintype.card_fin] at hres
  convert hres using 1 ; ring_nf

/-! ## 2. Full-rank degeneration to Feng's exact constant (no hexpo) -/

/-- **Full-rank degeneration.** If in addition `rank(Zr+Gr) = n+1` (so B is
invertible, but we never ask for `det ≠ 0` nor `hexpo`), the singular gain
`log₂(C/rank)/2` is exactly Feng's `log₂(1+ε)`, recovering the exact-constant
ratio from `FengConstant` with strictly weaker caller hypotheses. -/
theorem goldbachCount_feng_singular_full_rank {n b q R : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hE : (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr+Gr)) i j ^ 2)
      ≤ ε^2 * ((n+1 : ℕ) : ℝ))
    (hrankfull : (Zr + Gr).rank = n + 1)
    (hRs : R ≤ n + 1) (hqb : 0 < q + b)
    (hL : Real.logb 2 (1 + ε) ≤ (q : ℝ)) :
    (1 - ε^2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  have hs : 0 < n + 1 := Nat.succ_pos n
  have hspos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hs
  have hd : 0 < (Zr + Gr).rank := by omega
  have hRd : R ≤ (Zr + Gr).rank := by omega
  have hloggain : Real.logb 2 (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ))
      = 2 * Real.logb 2 (1 + ε) := by
    rw [hrankfull]
    exact logb_frobenius_gain ε (n + 1) hs
  have hL' : Real.logb 2 (((1 + ε)^2 * ((n+1 : ℕ) : ℝ)) / ((Zr + Gr).rank : ℝ))
      ≤ 2 * (q : ℝ) := by
    rw [hloggain]
    linarith
  have hres := goldbachCount_feng_singular ε hε Zi Ki Zr Gr hZ hG hrank hE hd hRd hqb hL'
  rw [hloggain] at hres
  convert hres using 1 ; ring_nf

end GoldbachATG

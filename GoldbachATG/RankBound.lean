/-
Copyright (c) 2026 GoldbachATG. All rights reserved.
Released under Apache 2.0 license.

# Robust cut-rank lower bound with a power-of-two grid

This module upgrades the integer rigidity bound of `GoldbachATG.DivisibleRank` to
real matrices lying on the dyadic grid `2^{-b} ℤ`, the form used by the arithmetic
tensor geometry robust cut-rank theorem (Chapter 3 §1, Theorem 2.1 of the ATG
text).

Main result: if `Zr` has entries on the grid `2^{-b} ℤ`, `Gr` has entries in
`2^q ℤ` with `q ≥ 1` for the intended use, the real matrix `Zr + Gr` is
invertible, and the integer grid matrix `Zi` (with `Zr = Zi / 2^b`) has rank at
most `R`, then

`(2:ℝ) ^ ((q + b) * (s - R)) ≤ (2:ℝ) ^ (b * s) * |(Zr + Gr).det|`.

Unfolding `(q + b) * (s - R) = q * (s - R) + (b * s - b * R)` (for `R ≤ s`),
the exponent `q * (s - R) - b * R` of the textbook bound appears directly.

This file is an original development of the GoldbachATG project: the rigidity
mechanism (divisibility of the determinant of an integer matrix by the power of
two carried by its low-rank rows) is proved from scratch; external results are
not transplanted.

本文件全部证明完整，不新增公理。
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import GoldbachATG.DetLower
import GoldbachATG.DetUpper

/-!
### The dyadic-grid determinant lower bound
-/

namespace GoldbachATG

open scoped Classical BigOperators Matrix

variable {s : ℕ}

/-- Dyadic-grid version of the integer rigidity bound.

`Zi` is the integer grid matrix, `Zr = Zi / 2^b` its rescaling, `Gr` carries the
divisible error `2^q Ki`.  If the sum `Zr + Gr` is invertible and the grid part
has rank at most `R`, then the determinant of the sum is at least
`(2:ℝ) ^ ((q + b) * (s - R))` in absolute value, up to the factor `(2:ℝ) ^ (b * s)`
coming from the rescaling. -/
theorem abs_det_ge_of_grid {b q R : ℕ} (Zi Ki : Matrix (Fin s) (Fin s) ℤ)
    (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0) :
    (2:ℝ) ^ ((q + b) * (s - R)) ≤ (2:ℝ) ^ (b * s) * |(Zr + Gr).det| := by
  have hb : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by simp
  have hnum : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2:ℝ) ^ k := by
    intro k
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hqexp : (2:ℝ) ^ (q + b) = (2:ℝ) ^ q * (2:ℝ) ^ b := by
    have h0' : ((2 ^ (q + b) : ℕ) : ℝ)
        = ((2 ^ q : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, pow_add]
    rw [← hnum (q + b), ← hnum q, ← hnum b, h0']
  -- entrywise relations between the integer grid and the real witnesses
  have hzmul : ∀ i j, (2:ℝ) ^ b * Zr i j = (Zi i j : ℝ) := by
    intro i j
    rw [← hnum b, hZ i j, mul_div_cancel₀ _ hb]
  have hgmul : ∀ i j, (2:ℝ) ^ b * Gr i j
      = (2:ℝ) ^ (q + b) * (Ki i j : ℝ) := by
    intro i j
    rw [← hnum b, hG i j, hqexp, hnum q, hnum b]
    ring
  -- the combined integer matrix, entrywise rescaled
  have hscalM : (Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).map (fun z => (z : ℝ))
      = ((2 ^ b : ℕ) : ℝ) • (Zr + Gr) := by
    funext i j
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    rw [mul_add, hzmul i j, hgmul i j]
  -- the mapMatrix / map bridge
  have h2 : ((Int.castRingHom ℝ).mapMatrix
      (Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki)).det
      = ((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).map (fun z => (z : ℝ))).det := rfl
  -- the scaled determinant identity
  have hdetR : (Int.castRingHom ℝ)
      ((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det)
      = ((2 ^ b : ℕ) : ℝ) ^ Fintype.card (Fin s) * (Zr + Gr).det := by
    rw [RingHom.map_det, h2, hscalM, Matrix.det_smul]
  have hnumb : ((2 ^ b : ℕ) : ℝ) = (2:ℝ) ^ b := hnum b
  have hdet' : ((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det : ℝ)
      = (2:ℝ) ^ (b * s) * (Zr + Gr).det := by
    have h4 : (Int.castRingHom ℝ)
        ((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det)
        = ((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det : ℝ) := by
      simp [Int.castRingHom]
    rw [← h4, hdetR, hnumb, ← pow_mul, Fintype.card_fin]
  -- invertibility transfers to the integer matrix
  have hdetM : (Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet'
    rcases mul_eq_zero.mp hdet'.symm with h1 | h1
    · exact absurd h1 (by norm_num)
    · exact hdet h1
  -- the rigidity bound applied to the integer pair
  have hdiv : ∀ i j, (2 ^ (q + b) : ℤ) ∣ (((2 ^ (q + b) : ℕ) : ℤ) • Ki) i j := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  have hlow := natAbs_det_ge_of_rank_le Zi (((2 ^ (q + b) : ℕ) : ℤ) • Ki) (q + b) R
    hdiv hrank hdetM
  -- natAbs of the integer determinant equals the real absolute value
  have habs : ∀ (a : ℤ), ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    intro a
    obtain ⟨n, hcase⟩ := Int.eq_nat_or_neg a
    rcases hcase with hc | hc
    · rw [hc, Int.natAbs_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [hc, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hle : (2:ℝ) ^ ((q + b) * (s - R))
      ≤ (((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det.natAbs : ℕ) : ℝ) := by
    have h0' : ((2 ^ ((q + b) * (s - R)) : ℕ) : ℝ)
        ≤ (((Zi + ((2 ^ (q + b) : ℕ) : ℤ) • Ki).det.natAbs : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlow
    rwa [hnum] at h0'
  rw [habs, hdet', abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0:ℝ) < 2) _)] at hle
  exact hle

/-- The textbook exponent form: with `R ≤ s` and `b * R ≤ q * (s - R)`, the
determinant of the invertible dyadic sum dominates `(2:ℝ) ^ (q * (s - R) - b * R)`
in absolute value. -/
theorem abs_det_ge_pow_of_grid {b q R : ℕ} (Zi Ki : Matrix (Fin s) (Fin s) ℤ)
    (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ s) (hexpo : b * R ≤ q * (s - R)) :
    (2:ℝ) ^ (q * (s - R) - b * R) ≤ |(Zr + Gr).det| := by
  have h1 := abs_det_ge_of_grid Zi Ki Zr Gr hZ hG hrank hdet
  -- exponent identity: (q + b) * (s - R) = q * (s - R) + (b * s - b * R)
  have hexp : (q + b) * (s - R) = q * (s - R) + (b * s - b * R) := by
    rw [Nat.add_mul, Nat.mul_sub b s R]
  have hsplit : (2:ℝ) ^ (b * s)
      = (2:ℝ) ^ (b * s - b * R) * (2:ℝ) ^ (b * R) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul_left b hRs)]
  rw [hexp, pow_add] at h1
  rw [hsplit, mul_assoc] at h1
  have hcanc : (2:ℝ) ^ (q * (s - R))
      ≤ (2:ℝ) ^ (b * R) * |(Zr + Gr).det| := by
    rw [mul_comm ((2:ℝ) ^ (b * s - b * R))
      ((2:ℝ) ^ (b * R) * |(Zr + Gr).det|)] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by norm_num : (0:ℝ) < 2) _)
  have hsplit2 : (2:ℝ) ^ (q * (s - R))
      = (2:ℝ) ^ (b * R) * (2:ℝ) ^ (q * (s - R) - b * R) := by
    rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hexpo]
  rw [hsplit2] at hcanc
  exact le_of_mul_le_mul_left hcanc (pow_pos (by norm_num : (0:ℝ) < 2) _)

/-- Combining the divisibility lower bound with the Frobenius / determinant upper
bound yields an explicit rank lower bound: if `Zr + Gr` is invertible with
Frobenius squared sum at most `C`, then
`2 * q * s ≤ 2 * (q + b) * R + s * log₂ (C / s)`, i.e.
`R ≥ s * (q - (1/2) * log₂ (C / s)) / (q + b)`.

This is the quantitative form of the robust cut-rank bound: the rank `R` of the
grid part cannot be too small, otherwise the divisibility constraint forces the
determinant above the Frobenius ceiling. -/
theorem rank_lower_bound_of_grid {b q R : ℕ} (C : ℝ)
    (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ s) (hexpo : b * R ≤ q * (s - R))
    (hF : ∑ i, ∑ j, (Zr + Gr) i j ^ 2 ≤ C) (hC : 0 < C)
    (hs : 0 < s) :
    ((2 * q * s : ℕ) : ℝ)
      ≤ ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ) + (s : ℝ) * Real.logb 2 (C / (s : ℝ)) := by
  -- step 1: divisibility lower bound on the determinant
  have h1 := abs_det_ge_pow_of_grid Zi Ki Zr Gr hZ hG hrank hdet hRs hexpo
  -- step 2: Frobenius / determinant upper bound, rescaled to C
  have hsum : 0 ≤ ∑ i, ∑ j, (Zr + Gr) i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (Zr + Gr).det ^ 2 ≤ (C / (s : ℝ)) ^ s := by
    have h3 := det_sq_le_pow_sum_sq_div_card (Zr + Gr)
    rw [Fintype.card_fin] at h3
    refine le_trans h3 (pow_le_pow_left₀ (div_nonneg hsum (Nat.cast_nonneg s)) ?_ s)
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hs)).mpr hF
  -- step 3: bridge through the square of the absolute value
  have h4 : ((2:ℝ) ^ (q * (s - R) - b * R)) ^ 2 ≤ (C / (s : ℝ)) ^ s := by
    refine le_trans ?_ h2
    have hs2 : ((2:ℝ) ^ (q * (s - R) - b * R)) ^ 2 ≤ |(Zr + Gr).det| ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul h1 h1 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
        (abs_nonneg _)
    rwa [sq_abs] at hs2
  -- step 4: take logarithms base two
  have hpos : 0 < (C / (s : ℝ)) ^ s := pow_pos (div_pos hC (Nat.cast_pos.mpr hs)) s
  have h5 : Real.logb 2 (((2:ℝ) ^ (q * (s - R) - b * R)) ^ 2)
      ≤ Real.logb 2 ((C / (s : ℝ)) ^ s) :=
    Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (pow_pos (pow_pos (by norm_num : (0:ℝ) < 2) _) _) h4
  have hlogLHS : Real.logb 2 (((2:ℝ) ^ (q * (s - R) - b * R)) ^ 2)
      = ((2 * (q * (s - R) - b * R) : ℕ) : ℝ) := by
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    push_cast
    ring
  have hlogRHS : Real.logb 2 ((C / (s : ℝ)) ^ s)
      = (s : ℝ) * Real.logb 2 (C / (s : ℝ)) := by
    rw [Real.logb_pow]
  rw [hlogLHS, hlogRHS] at h5
  -- step 5: natural-number bookkeeping for the exponent
  have e1 : q * (s - R) = q * s - q * R := Nat.mul_sub q s R
  have e2 : b * R ≤ q * s - q * R := by rw [← e1]; exact hexpo
  have hge : (q + b) * R ≤ q * s := by
    rw [Nat.add_mul]
    have h3 : q * R + b * R ≤ q * R + (q * s - q * R) :=
      Nat.add_le_add_left e2 (q * R)
    have h4 : q * R + (q * s - q * R) = q * s := by
      rw [Nat.add_comm (q * R)]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left q hRs)
    rw [h4] at h3
    exact h3
  have e3 : q * (s - R) - b * R = q * s - (q + b) * R := by
    rw [e1, Nat.add_mul, ← Nat.sub_add_eq]
  have hge2 : 2 * ((q + b) * R) ≤ 2 * (q * s) := Nat.mul_le_mul_left 2 hge
  rw [e3, Nat.mul_sub, Nat.cast_sub hge2] at h5
  rw [← Nat.mul_assoc] at h5
  have e4 : ((2 * ((q + b) * R) : ℕ) : ℝ)
      = ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ) := by
    push_cast
    ring
  rw [e4] at h5
  linarith

end GoldbachATG

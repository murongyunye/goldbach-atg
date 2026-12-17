/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities

open scoped Matrix

/-!
# Determinant upper bounds via the Frobenius squared sum

This module provides the *upper* half of the ATG robust cut-rank bound (textbook
chapter 3 §1, `thm:robust-cut-rank`): a singular-value / AM–GM estimate bounding
`det M ^ 2` by the Frobenius squared sum `∑ i, ∑ j, M i j ^ 2`.

The proof is original and uses only Mathlib primitives:

1. `Mᵀ * M` is positive semidefinite (`Matrix.posSemidef_conjTranspose_mul_self`);
2. its eigenvalues are nonnegative
   (`Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg`);
3. `det (Mᵀ * M) = ∏ eigenvalues = det M ^ 2`
   (`Matrix.IsHermitian.det_eq_prod_eigenvalues`);
4. `∑ eigenvalues = trace (Mᵀ * M) = ∑ i, ∑ j, M i j ^ 2`
   (`Matrix.IsHermitian.trace_eq_sum_eigenvalues`);
5. unweighted AM–GM on the eigenvalues, derived from the weighted
   `Real.geom_mean_le_arith_mean_weighted` with uniform weights `1 / s`.

Together with the divisibility lower bound `natAbs_det_ge_of_rank_le` of
`GoldbachATG.DivisibleRank`, comparing the two bounds yields rank lower bounds
for perturbed Goldbach-type matrices.

All proofs are complete; no new axioms beyond Mathlib's standard three.
-/

namespace GoldbachATG

/-- **Unweighted AM–GM** (finite form): for nonnegative reals,
`∏ z i ≤ ((∑ z i) / s.card) ^ s.card`.  Derived from the weighted AM–GM
`Real.geom_mean_le_arith_mean_weighted` with uniform weights `1 / s.card`,
then raising both sides to the power `s.card` (both sides nonnegative).
The case `s.card = 0` is trivial: both sides equal `1`. -/
theorem prod_le_pow_sum_div_card {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / (s.card : ℝ)) ^ s.card := by
  classical
  rcases Nat.eq_zero_or_pos s.card with hk | hk
  · have hs : s = ∅ := Finset.card_eq_zero.mp hk
    subst hs
    rw [Finset.prod_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero,
      pow_zero]
  · have hcast : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsum : ∑ i ∈ s, ((1 : ℝ) / s.card) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hcast
    have hterm : ∀ i ∈ s, ((1 : ℝ) / s.card) * z i = z i / s.card := by
      intro i _
      rw [mul_comm, mul_one_div]
    have hmean : ∑ i ∈ s, ((1 : ℝ) / s.card) * z i = (∑ i ∈ s, z i) / s.card := by
      have h2 : ∑ i ∈ s, ((1 : ℝ) / s.card) * z i = ∑ i ∈ s, z i / s.card :=
        Finset.sum_congr rfl fun i hi => hterm i hi
      rw [h2, Finset.sum_div]
    -- weighted AM–GM with uniform weights `1 / s.card`
    have hamgm : ∏ i ∈ s, z i ^ ((1 : ℝ) / s.card)
        ≤ ∑ i ∈ s, ((1 : ℝ) / s.card) * z i :=
      Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / s.card) z
        (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg s.card)) hsum hz
    -- raise both sides to the power `s.card` (both sides nonnegative)
    have hprodEq : (∏ i ∈ s, z i ^ ((1 : ℝ) / s.card)) ^ s.card = ∏ i ∈ s, z i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i hi),
        mul_comm, mul_one_div_cancel hcast]
      exact Real.rpow_one _
    have hge : (0 : ℝ) ≤ ∏ i ∈ s, z i ^ ((1 : ℝ) / s.card) :=
      Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _
    have hpow : (∏ i ∈ s, z i ^ ((1 : ℝ) / s.card)) ^ s.card
        ≤ (∑ i ∈ s, ((1 : ℝ) / s.card) * z i) ^ s.card :=
      pow_le_pow_left₀ hge hamgm s.card
    rw [hprodEq, hmean] at hpow
    exact hpow

/-- **Determinant upper bound** (AM–GM form): for any real square matrix `M`,
`M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2) / card) ^ card`.  This is the squared form
of the Hadamard-type bound `|det M| ≤ (∑ i j M i j ^ 2 / card) ^ (card / 2)`
used in the singular-value step of the ATG robust cut-rank bound. -/
theorem det_sq_le_pow_sum_sq_div_card {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2) / (Fintype.card n : ℝ)) ^ Fintype.card n := by
  classical
  -- `Mᵀ * M` is positive semidefinite (for ℝ, conjTranspose = transpose)
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self M
  have hherm : (Mᵀ * M).IsHermitian := hpsd.isHermitian
  -- eigenvalues are nonnegative
  have hnn : ∀ i, 0 ≤ hherm.eigenvalues i :=
    (Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hherm).mp hpsd
  -- product of eigenvalues = det (Mᵀ * M) = det M ^ 2
  have hprod : ∏ i, (hherm.eigenvalues i : ℝ) = M.det ^ 2 := by
    have hd := hherm.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_transpose] at hd
    calc ∏ i, (hherm.eigenvalues i : ℝ)
        = M.det * M.det := hd.symm
      _ = M.det ^ 2 := (pow_two _).symm
  -- sum of eigenvalues = trace (Mᵀ * M) = ∑ i, ∑ j, M i j ^ 2
  have htr : ∑ i, (hherm.eigenvalues i : ℝ) = ∑ i, ∑ j, M i j ^ 2 := by
    have h1 : (Mᵀ * M).trace = ∑ i, ∑ j, M j i * M j i := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ i, (hherm.eigenvalues i : ℝ)
        = (Mᵀ * M).trace := hherm.trace_eq_sum_eigenvalues.symm
      _ = ∑ i, ∑ j, M j i * M j i := h1
      _ = ∑ i, ∑ j, M i j * M i j := by rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, M i j ^ 2 := by simp only [pow_two]
  rw [← hprod, ← htr]
  exact prod_le_pow_sum_div_card Finset.univ hherm.eigenvalues
    (fun i _ => hnn i)

end GoldbachATG

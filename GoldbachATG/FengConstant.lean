/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# Feng's exact gain constant from an error budget

This module closes the explicit-constant gap recorded in `GoldbachATG.RefineBound`:
there the refinement ratio was stated with an abstract gain term `q − log₂(C/s)/2`,
and the docstring observed that the Feng (arXiv:2612.21913) §4.3 form
`q − log₂(1 + ε)` follows from an AM–GM step `log₂(C/s) ≤ 2 log₂(1 + ε)`.
We formalise that step from the *same* error budget used by `KernelBound`:

    ‖1 − B‖²_F ≤ ε² · s   ⟹   ‖B‖²_F ≤ (1 + ε)² · s.

Taking `C = (1 + ε)² s` makes `log₂(C/s)/2 = log₂(1 + ε)` exactly, so the gain
term is Feng's constant with no extra `C`/`hL` hypotheses supplied by the caller.
The main theorem instantiates `goldbachCount_refined_ratio_nat` at this `C` and
delivers the exact form

    (1 − ε²) · goldbachCount n · (q − log₂(1 + ε)) / (q + b) ≤ R.

Scope and honesty: the divisibility step still assumes the sum `Zr + Gr` is
invertible (`hdet`) and the dyadic grid/scaling hypotheses plus `b·R ≤ q·(s−R)`;
these are inherited verbatim from `RankBound`. The contribution here is that the
Frobenius ceiling `C` and the gain nonnegativity are *derived* from the energy
budget and one explicit scalar bound `log₂(1+ε) ≤ q`, rather than postulated.
No axiom is added; all proofs use only the standard axioms.

本文件全部证明完整，不新增公理。
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import GoldbachATG.RankBound
import GoldbachATG.RefineBound
import GoldbachATG

namespace GoldbachATG

open scoped Classical BigOperators

/-! ## 1. Finite-sum triangle inequality in squared form -/

/-- Squared Cauchy–Schwarz triangle: for any finite index set,
`(∑ (x+y)²) ≤ (√∑x² + √∑y²)²`. -/
lemma sum_sq_add_le_sqrt {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, (x i + y i)^2) ≤ (√(∑ i ∈ s, x i^2) + √(∑ i ∈ s, y i^2))^2 := by
  have hcs : (∑ i ∈ s, x i * y i) ≤ √(∑ i ∈ s, x i^2) * √(∑ i ∈ s, y i^2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s x y
  have hsx : 0 ≤ ∑ i ∈ s, x i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsy : 0 ≤ ∑ i ∈ s, y i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : (√(∑ i ∈ s, x i ^ 2)) ^ 2 = ∑ i ∈ s, x i ^ 2 := Real.sq_sqrt hsx
  have hb : (√(∑ i ∈ s, y i ^ 2)) ^ 2 = ∑ i ∈ s, y i ^ 2 := Real.sq_sqrt hsy
  have hexpand : (∑ i ∈ s, (x i + y i)^2) =
      (∑ i ∈ s, x i^2) + 2 * (∑ i ∈ s, x i * y i) + (∑ i ∈ s, y i^2) := by
    calc
      (∑ i ∈ s, (x i + y i)^2)
          = ∑ i ∈ s, (x i^2 + 2*(x i*y i) + y i^2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i ∈ s, x i^2) + 2*(∑ i ∈ s, x i*y i) + (∑ i ∈ s, y i^2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  nlinarith [hcs, ha, hb]

/-- The Frobenius square of the identity matrix `1 s` equals `s`. -/
lemma one_matrix_frobenius_sq (s : ℕ) :
    (∑ p : Fin s × Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) p.1 p.2) ^ 2) = (s : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-! ## 2. Frobenius ceiling from the energy budget -/

/-- If `B` is ε-close to the identity in Frobenius square (`‖1−B‖² ≤ ε²·s`),
then its own Frobenius square is at most `(1+ε)²·s`. This is the C–S/Minkowski
step turning the KernelBound error budget into the RankBound energy ceiling. -/
lemma frobenius_sq_le_of_error_budget {s : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (B : Matrix (Fin s) (Fin s) ℝ)
    (hE : (∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2) ≤ ε^2 * (s:ℝ)) :
    (∑ i : Fin s, ∑ j : Fin s, B i j ^ 2) ≤ (1+ε)^2 * (s:ℝ) := by
  let x : (Fin s × Fin s) → ℝ := fun p => (1 : Matrix (Fin s) (Fin s) ℝ) p.1 p.2
  let y : (Fin s × Fin s) → ℝ := fun p => B p.1 p.2 - (1 : Matrix (Fin s) (Fin s) ℝ) p.1 p.2
  have htri0 := sum_sq_add_le_sqrt (Finset.univ : Finset (Fin s × Fin s)) x y
  have htri : (∑ p : Fin s × Fin s, (x p + y p)^2) ≤
      (√(∑ p : Fin s × Fin s, x p^2) + √(∑ p : Fin s × Fin s, y p^2))^2 := by
    simpa using htri0
  have hxsum : (∑ p : Fin s × Fin s, x p ^ 2) = (s : ℝ) := by
    dsimp [x]
    exact one_matrix_frobenius_sq s
  have hysum : (∑ p : Fin s × Fin s, y p ^ 2) =
      (∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2) := by
    dsimp [y]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change (B i j - (1 : Matrix (Fin s) (Fin s) ℝ) i j)^2 = (((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j)^2
    rw [Matrix.sub_apply]
    ring
  have hBsum : (∑ p : Fin s × Fin s, (x p + y p)^2) =
      (∑ i : Fin s, ∑ j : Fin s, B i j ^ 2) := by
    dsimp [x, y]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hBsum, hxsum, hysum] at htri
  have hsn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsqrt_le : √(∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2) ≤ ε * √(s:ℝ) := by
    calc
      √(∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2)
          ≤ √(ε^2 * (s:ℝ)) := Real.sqrt_le_sqrt hE
      _ = ε * √(s:ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg ε)]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hε]
  have hnonneg : 0 ≤ √(s:ℝ) + √((∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2)) := by positivity
  calc
    (∑ i : Fin s, ∑ j : Fin s, B i j ^ 2) ≤ (√(s:ℝ) + √((∑ i : Fin s, ∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℝ) - B) i j ^ 2)))^2 := htri
    _ ≤ (√(s:ℝ) + ε*√(s:ℝ))^2 := by nlinarith
    _ = (1+ε)^2 * (s:ℝ) := by
      have hs_sqrt : (√(s:ℝ))^2 = (s:ℝ) := Real.sq_sqrt hsn
      nlinarith

/-! ## 3. The exact log gain -/

/-- With `C = (1+ε)²·s` the RankBound gain term halves to exactly `log₂(1+ε)`. -/
lemma logb_frobenius_gain (ε : ℝ) (s : ℕ) (hs : 0 < s) :
    Real.logb 2 (((1+ε)^2 * (s:ℝ)) / (s:ℝ)) = 2 * Real.logb 2 (1+ε) := by
  have hsn : (s:ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.logb_pow]
  norm_num

/-! ## 4. Exact constant refinement ratio -/

/-- **Feng exact-constant refinement ratio, derived from the error budget.**
Under the RankBound grid/scaling/invertibility scenario and an energy budget
`‖1 − (Zr+Gr)‖² ≤ ε²·(n+1)`, the abstract gain `q − log₂(C/s)/2` of
`goldbachCount_refined_ratio_nat` becomes Feng's explicit `q − log₂(1+ε)`.
The caller supplies only the scalar bound `log₂(1+ε) ≤ q` (gain nonnegativity);
the Frobenius ceiling `C = (1+ε)²·(n+1)` and its positivity are derived. -/
theorem goldbachCount_feng_exact {n b q R : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (Zr Gr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : (Zr + Gr).det ≠ 0)
    (hRs : R ≤ n + 1) (hexpo : b * R ≤ q * ((n + 1) - R))
    (hE : (∑ i : Fin (n+1), ∑ j : Fin (n+1),
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - (Zr+Gr)) i j ^ 2)
      ≤ ε^2 * ((n+1 : ℕ) : ℝ))
    (hqb : 0 < q + b)
    (hL' : Real.logb 2 (1 + ε) ≤ (q : ℝ)) :
    (1 - ε ^ 2) * (goldbachCount n : ℝ)
      * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q + b : ℕ) : ℝ) ≤ (R : ℝ) := by
  let C : ℝ := (1 + ε)^2 * ((n + 1 : ℕ) : ℝ)
  have hs : 0 < n + 1 := Nat.succ_pos n
  have hsR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hs
  have hF : (∑ i : Fin (n+1), ∑ j : Fin (n+1), (Zr + Gr) i j ^ 2) ≤ C := by
    dsimp [C]
    exact frobenius_sq_le_of_error_budget ε hε (Zr + Gr) hE
  have hC : 0 < C := by
    dsimp [C]
    have hne : (1 + ε) ≠ 0 := by linarith
    have hpos : 0 < (1 + ε)^2 := sq_pos_of_ne_zero hne
    exact mul_pos hpos hsR
  have hlogC : Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) = 2 * Real.logb 2 (1 + ε) := by
    dsimp [C]
    exact logb_frobenius_gain ε (n + 1) hs
  have hL : Real.logb 2 (C / ((n + 1 : ℕ) : ℝ)) ≤ 2 * (q : ℝ) := by
    rw [hlogC]
    linarith
  have hres := goldbachCount_refined_ratio_nat ε C Zi Ki Zr Gr hZ hG hrank hdet hRs hexpo hF hC hqb hL
  rw [hlogC] at hres
  convert hres using 1
  ring

end GoldbachATG

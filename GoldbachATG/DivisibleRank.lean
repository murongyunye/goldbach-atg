/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 格点相图：精确展平矩阵的秩刚性（DivisibleRank）

回答格点框架（`RobustCutRank` / `GridGoldbach`）在「`A` 恰为精确展平
`goldbachFlatten n`」这一相图点上的完整分类。核心对象是镜像置换块
`permBlockInt`：展平矩阵限制在素数行集合 `goldbachRowSet n` 上的 ℤ 置换块，
其行列式为 ±1，从而具备模 `2^q` 的整除刚性。

主结果：
* `permBlockInt_mul_self` / `permBlockInt_det_eq`：`M·M = 1`、`det M = ±1`；
* `permBlockInt_perturb_det_ne_zero`：`det (permBlockInt − 2^q·KiS) ≠ 0`（`q ≥ 1`），
  由 `det` 在 `ZMod (2^q)` 中与 `±1` 同余的整除刚性得到；
* `rank_flattenInt_eq`：`flattenInt` 的 ℚ 化秩**恰为** `goldbachCount n`；
* `goldbachFlatten_grid_phase_eq`：`b = 0`、`q ≥ 1` ⇒ 唯一可行 `R` 为 `R = r`；
* `goldbachFlatten_grid_phase_no_high_b`：`b ≥ 1`、`q ≥ 1` ⇒ 假设组无实例；
* `goldbachFlatten_grid_phase_zero`：`q = 0` ⇒ `R = 0` 的平凡实例存在；
* `goldbachFlatten_grid_phase_nontrivial`：`b = 0` 非平凡实例存在（两部分均非零）。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.Spectral
import GoldbachATG.RobustCutRank
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! ## 1. 镜像置换块 -/

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-- 素数行集合上的指标类型（`RobustCutRank.RowIdx` 的公开别名）。 -/
abbrev PIdx (n : ℕ) := {p : Fin (n + 1) // p ∈ goldbachRowSet n}

/-- **镜像置换块（ℤ 版）**：`p` 行的唯一 1 落在列 `n − p`，即展平矩阵限制在
`goldbachRowSet n × goldbachRowSet n` 上的 ℤ 置换块。 -/
def permBlockInt (n : ℕ) : Matrix (PIdx n) (PIdx n) ℤ :=
  fun p q => if (q : ℕ) = n - (p : ℕ) then (1 : ℤ) else 0

/-- **镜像置换块是 involution**：`M·M = 1`。 -/
theorem permBlockInt_mul_self (n : ℕ) : permBlockInt n * permBlockInt n = 1 := by
  funext p q
  have hle : (p : ℕ) ≤ n := by
    have := p.val.isLt
    omega
  rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single_of_mem
      (f := fun x => permBlockInt n p x * permBlockInt n x q)
      (⟨mirror n ↑p, mirror_mem_goldbachRowSet p.property⟩ : PIdx n) (Finset.mem_univ _)]
  · simp only [permBlockInt, mirror_val]
    by_cases hpq : p = q
    · subst hpq
      simp [Nat.sub_sub_self hle]
    · have hq' : ¬((q : ℕ) = (p : ℕ)) := fun h => hpq (Subtype.ext (Fin.ext h.symm))
      simp [Nat.sub_sub_self hle, hq', hpq]
  · intro x _ hx
    have hne : (x : ℕ) ≠ n - (p : ℕ) := by
      intro h
      exact hx (Subtype.ext (Fin.ext h))
    simp only [permBlockInt, ite_eq_right hne, zero_mul]

/-- 镜像置换块行列式的平方为 1。 -/
theorem permBlockInt_det_sq (n : ℕ) :
    (permBlockInt n).det * (permBlockInt n).det = 1 := by
  rw [← Matrix.det_mul, permBlockInt_mul_self, Matrix.det_one]

/-- 镜像置换块行列式为 ±1。 -/
theorem permBlockInt_det_eq (n : ℕ) : (permBlockInt n).det = 1 ∨ (permBlockInt n).det = -1 := by
  have h2 : (permBlockInt n).det ^ 2 = 1 := by
    rw [pow_two]
    exact permBlockInt_det_sq n
  exact sq_eq_one_iff.mp h2

/-- 镜像置换块行列式是单位。 -/
theorem isUnit_permBlockInt_det (n : ℕ) : IsUnit (permBlockInt n).det := by
  rcases permBlockInt_det_eq n with h | h
  · exact Int.isUnit_iff_abs_eq.mpr (by simp [h])
  · exact Int.isUnit_iff_abs_eq.mpr (by simp [h])

/-- 镜像置换块行列式非零。 -/
theorem permBlockInt_det_ne_zero (n : ℕ) : (permBlockInt n).det ≠ 0 :=
  IsUnit.ne_zero (isUnit_permBlockInt_det n)

/-- **整除刚性核心**：`q ≥ 1` 时，镜像置换块加任意 `2^q` 倍的 ℤ 扰动，行列式仍非零。
证明：两边取 `ZMod (2^q)`，扰动项消失，行列式同余于 `±1`。 -/
theorem permBlockInt_perturb_det_ne_zero (n : ℕ) {q : ℕ} (hq : 0 < q)
    (KiS : Matrix (PIdx n) (PIdx n) ℤ) :
    (permBlockInt n - (2 ^ q : ℤ) • KiS).det ≠ 0 := by
  classical
  have hfq : (Int.castRingHom (ZMod (2 ^ q))) (Int.cast ((2 : ℤ) ^ q)) = 0 := by
    show (Int.cast ((2 : ℤ) ^ q) : ZMod (2 ^ q)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_refl _
  have hEq : (Int.castRingHom (ZMod (2 ^ q))).mapMatrix (permBlockInt n - (2 ^ q : ℤ) • KiS)
      = (Int.castRingHom (ZMod (2 ^ q))).mapMatrix (permBlockInt n) := by
    ext i j
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, zsmul_eq_mul, map_sub, map_mul, hfq, zero_mul,
      sub_zero]
  have hcong : Int.castRingHom (ZMod (2 ^ q))
      ((permBlockInt n - (2 ^ q : ℤ) • KiS).det)
      = Int.castRingHom (ZMod (2 ^ q)) ((permBlockInt n).det) := by
    rw [RingHom.map_det, RingHom.map_det, hEq]
  rcases permBlockInt_det_eq n with h | h
  · intro h0
    have h2 : (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n).det)
        = (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n - (2 ^ q : ℤ) • KiS).det) :=
      hcong.symm
    rw [h, map_one, h0, map_zero] at h2
    have h9 : (1 : ZMod (2 ^ q)) = 0 := h2
    rw [ZMod.one_eq_zero_iff] at h9
    have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
    omega
  · intro h0
    have h2 : (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n).det)
        = (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n - (2 ^ q : ℤ) • KiS).det) :=
      hcong.symm
    rw [h, map_neg, map_one, h0, map_zero] at h2
    have h9 : (-(1 : ZMod (2 ^ q))) = 0 := h2
    rw [neg_eq_zero, ZMod.one_eq_zero_iff] at h9
    have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
    omega

/-! ## 2. `flattenInt` 的 ℚ 化秩恰等 -/

/-- `flattenInt` 的子矩阵恰为镜像置换块。 -/
theorem flattenInt_submatrix_eq_perm (n : ℕ) :
    (flattenInt n).submatrix Subtype.val Subtype.val = permBlockInt n := by
  classical
  funext p j
  have hpp : Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) := by
    simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using p.property
  have hjj : Nat.Prime (j : ℕ) ∧ Nat.Prime (n - (j : ℕ)) := by
    simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using j.property
  have hle : (p : ℕ) ≤ n := by
    have := p.val.isLt
    omega
  simp only [Matrix.submatrix_apply, flattenInt, permBlockInt]
  by_cases h1 : goldbachFlatten n (p : Fin (n + 1)) (j : Fin (n + 1)) = 1
  · rw [ite_eq_left h1, ite_eq_left (show (j : ℕ) = n - (p : ℕ) by
      have hmem := goldbachFlatten_apply_eq_one_iff.mp h1
      omega)]
  · rw [ite_eq_right h1]
    by_cases hq : (j : ℕ) = n - (p : ℕ)
    · exact absurd (goldbachFlatten_apply_eq_one_iff.mpr ⟨by omega, hpp.1, hjj.1⟩) h1
    · rw [ite_eq_right hq]

/-- `flattenInt` 的 ℚ 化秩**恰为** `goldbachCount n`：非零行都落在素数行集合
（上界），而素数行子块是置换矩阵、行列式 ±1（下界）。 -/
theorem rank_flattenInt_eq (n : ℕ) :
    Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) = goldbachCount n := by
  classical
  refine le_antisymm (rank_flattenInt_le n) ?_
  rw [← goldbachRowSet_card_eq_goldbachCount]
  have hdet : (((flattenInt n).map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    rw [Matrix.submatrix_map, flattenInt_submatrix_eq_perm]
    have h1 : Int.castRingHom ℚ ((permBlockInt n).det)
        = ((permBlockInt n).map (fun z => (z : ℚ))).det := RingHom.map_det _ _
    intro h0
    rw [← h1] at h0
    exact permBlockInt_det_ne_zero n (Int.cast_eq_zero.mp h0)
  have hcard : Matrix.rank (((flattenInt n).map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))) = Fintype.card (PIdx n) :=
    Matrix.rank_of_det_ne_zero hdet
  have hle : Fintype.card (PIdx n)
      ≤ Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) := by
    calc Fintype.card (PIdx n)
        = Matrix.rank (((flattenInt n).map (fun z => (z : ℚ))).submatrix
            (Subtype.val : PIdx n → Fin (n + 1))
            (Subtype.val : PIdx n → Fin (n + 1))) := hcard.symm
      _ ≤ Matrix.rank ((flattenInt n).map (fun z => (z : ℚ))) := Matrix.rank_submatrix_le _ _ _
  rw [Fintype.card_coe] at hle
  exact hle

/-! ## 3. 精确展平的格点刚性 -/

/-- 从 `A` 恰为展平的分解等式推出 ℤ 层的块结构：`Zi = 2^b·flattenInt − 2^b·2^q·Ki`。 -/
private theorem grid_hA_ZiS_eq {n b q : ℕ} (_hq : 0 < q)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, goldbachFlatten n i j =
      ((Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))) :
    Zi.submatrix Subtype.val Subtype.val
      = ((2^b : ℕ) : ℤ) • (permBlockInt n - (2 ^ q : ℤ) • Ki.submatrix Subtype.val Subtype.val) := by
  classical
  have hz : ∀ i j : Fin (n + 1), ((Zi i j : ℤ) : ℝ) =
      ((2 ^ b : ℕ) : ℝ) * ((flattenInt n i j : ℤ) : ℝ)
        - ((2 ^ b : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ) * ((Ki i j : ℤ) : ℝ) := by
    intro i j
    rw [flattenInt_cast, hA i j]
    field_simp
    ring
  have hz' : ∀ i j : Fin (n + 1), Zi i j =
      ((2 ^ b : ℕ) : ℤ) * flattenInt n i j
        - ((2 ^ b : ℕ) : ℤ) * ((2 ^ q : ℕ) : ℤ) * Ki i j := by
    intro i j
    refine Int.cast_injective (α := ℝ) ?_
    rw [hz i j]
    push_cast
    ring
  funext p j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply]
  show Zi ↑p ↑j = ((2^b : ℕ) : ℤ) *
    (permBlockInt n p j - (2 ^ q : ℤ) * Ki ↑p ↑j)
  rw [hz' (↑p) (↑j),
    show permBlockInt n p j = flattenInt n (p : Fin (n + 1)) (j : Fin (n + 1)) by
      rw [← flattenInt_submatrix_eq_perm]; rfl]
  push_cast
  ring

/-- 上述块结构的行列式非零：`det ZiS = (2^b)^r · det (permBlock − 2^q·KiS) ≠ 0`。 -/
private theorem grid_hA_det_ne_zero {n b q : ℕ} (_hq : 0 < q)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, goldbachFlatten n i j =
      ((Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))) :
    ((Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ))).det ≠ 0 := by
  have hZiS := grid_hA_ZiS_eq _hq Zi Ki hA
  have hbase : ((2 ^ b : ℕ) : ℤ) ≠ 0 := by positivity
  have hdet : (Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    rw [hZiS, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hbase) (permBlockInt_perturb_det_ne_zero n _hq _)
  have hmap : Int.castRingHom ℚ ((Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).det)
      = ((Zi.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ))).det :=
    RingHom.map_det _ _
  rw [← hmap]
  exact Int.cast_ne_zero.mpr hdet

/-- **格点刚性（一般形式）**：若精确展平可写成 `Zi/2^b + 2^q·Ki`（`q ≥ 1`），则任何
满足格点框架的实例都有 `R = goldbachCount n`。 -/
private theorem grid_hA_rank_eq {n b q R : ℕ} (hq : 0 < q)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, goldbachFlatten n i j =
      ((Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hRs : R ≤ goldbachCount n) :
    R = goldbachCount n := by
  classical
  have hdet := grid_hA_det_ne_zero hq Zi Ki hA
  have hrankS : Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      = Fintype.card (PIdx n) := by
    simp only [Matrix.submatrix_map]
    exact Matrix.rank_of_det_ne_zero hdet
  have hle : Fintype.card (PIdx n) ≤ R := by
    calc Fintype.card (PIdx n)
        = Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
            (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))) :=
          hrankS.symm
      _ ≤ Matrix.rank (Zi.map (fun z => (z : ℚ))) := Matrix.rank_submatrix_le _ _ _
      _ ≤ R := hrank
  rw [Fintype.card_coe, goldbachRowSet_card_eq_goldbachCount] at hle
  exact le_antisymm hRs hle

/-! ## 4. 相图 -/

/-- **相图（`b = 0`，`q ≥ 1`）**：展平自身可写成 `Zi + 2^q·Ki` 时，任何满足格点
框架的实例都被钉死在 `R = goldbachCount n`。 -/
theorem goldbachFlatten_grid_phase_eq (n : ℕ) {q R : ℕ} (hq : 0 < q)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, goldbachFlatten n i j =
      ((Zi i j : ℝ) / ((2 ^ 0 : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hRs : R ≤ goldbachCount n) :
    R = goldbachCount n :=
  grid_hA_rank_eq hq Zi Ki hA hrank hRs

/-- **相图（`b ≥ 1`，`q ≥ 1`）**：假设组无实例——刚性把 `R` 钉到 `r`，而
`hexpo : b·R ≤ q·(r−R)` 此时强迫 `r = 0`。 -/
theorem goldbachFlatten_grid_phase_no_high_b (n : ℕ) {b q R : ℕ} (hq : 0 < q) (hb : b ≠ 0)
    (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, goldbachFlatten n i j =
      ((Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hRs : R ≤ goldbachCount n) (hexpo : b * R ≤ q * (goldbachCount n - R))
    (hs : 0 < goldbachCount n) : False := by
  have hR := grid_hA_rank_eq hq Zi Ki hA hrank hRs
  rw [hR, Nat.sub_self, Nat.mul_zero] at hexpo
  have h0 : b * goldbachCount n = 0 := Nat.le_zero.mp hexpo
  rcases Nat.mul_eq_zero.mp h0 with h1 | h1
  · exact hb h1
  · omega

/-- **相图（`q = 0`）**：实例 `Zi = 0`、`Ki = flattenInt`、`b = 1`、`R = 0` 满足格点
框架全部假设，且刚性等式 `(q+b)·R = q·r` 退化为 `0 = 0`。 -/
theorem goldbachFlatten_grid_phase_zero (n : ℕ) (_hs : 0 < goldbachCount n) :
    ∃ Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j, goldbachFlatten n i j =
        ((Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ))) ∧
      Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ 0 ∧
      (0 + 1) * 0 = (0 : ℕ) * goldbachCount n := by
  classical
  refine ⟨0, flattenInt n, ?_, ?_, by simp⟩
  · intro i j
    rw [flattenInt_cast]
    simp
  · have h0 : ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)).map (fun z => (z : ℚ)) = 0 := by
      ext i j
      simp
    rw [h0, Matrix.rank_zero]

/-- `flattenInt` 非零（展平有素数行）。 -/
private theorem flattenInt_ne_zero (n : ℕ) (hs : 0 < goldbachCount n) :
    flattenInt n ≠ 0 := by
  classical
  intro h0
  have hcard : 0 < (goldbachRowSet n).card := by
    rw [goldbachRowSet_card_eq_goldbachCount]
    exact hs
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  have hpp : Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) := by
    simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hp
  have hle : (p : ℕ) ≤ n := by
    have := p.isLt
    omega
  have hq0 : ((mirror n p : Fin (n + 1)) : ℕ) = n - (p : ℕ) := rfl
  have hsum : (p : ℕ) + (n - (p : ℕ)) = n := by omega
  have h1 : goldbachFlatten n p (mirror n p) = 1 :=
    goldbachFlatten_apply_eq_one_iff.mpr ⟨by
      show (p : ℕ) + ((mirror n p : Fin (n + 1)) : ℕ) = n
      exact hsum, hpp.1, hpp.2⟩
  have hentry : flattenInt n p (mirror n p) = (1 : ℤ) := by
    simp only [flattenInt]
    rw [ite_eq_left h1]
  rw [h0] at hentry
  simp at hentry

/-- `flattenInt` 的非零标量倍仍保持秩上界（非零行仍落在素数行集合）。 -/
theorem rank_intCast_smul_flattenInt_le (n : ℕ) (c : ℤ) :
    Matrix.rank ((c • flattenInt n).map (fun z => (z : ℚ))) ≤ goldbachCount n := by
  classical
  rw [← goldbachRowSet_card_eq_goldbachCount]
  refine Matrix.rank_le_card_of_support_subset _ (goldbachRowSet n) ?_
  intro p hp
  rw [Function.mem_support] at hp
  simp only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hnot
  apply hp
  funext q
  show (((c • flattenInt n) p q : ℤ) : ℚ) = 0
  by_cases heq : goldbachFlatten n p q = 1
  · exfalso
    have hmem := goldbachFlatten_apply_eq_one_iff.mp heq
    have hnpeq : n - (p : ℕ) = (q : ℕ) := by omega
    exact hnot ⟨hmem.2.1, hnpeq ▸ hmem.2.2⟩
  · have h0 : flattenInt n p q = 0 := by
      simp only [flattenInt, ite_eq_right heq]
    rw [Matrix.smul_apply, zsmul_eq_mul, h0, mul_zero, Int.cast_zero]

/-- **相图（`b = 0` 非平凡实例）**：`Zi = (1−2^q)·flattenInt`、`Ki = flattenInt` 给出
`A` 恰为展平且两部分都非零的实例，`R = goldbachCount n` 可行。 -/
theorem goldbachFlatten_grid_phase_nontrivial (n : ℕ) {q : ℕ} (hq : 0 < q)
    (hs : 0 < goldbachCount n) :
    ∃ Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j, goldbachFlatten n i j =
        ((Zi i j : ℝ) / ((2 ^ 0 : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))) ∧
      Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ goldbachCount n ∧
      Zi ≠ 0 ∧ Ki ≠ 0 := by
  classical
  have hpow : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
  have hc : (1 : ℤ) - ((2 ^ q : ℕ) : ℤ) ≠ 0 := by omega
  refine ⟨(1 - ((2 ^ q : ℕ) : ℤ)) • flattenInt n, flattenInt n, ?_,
    rank_intCast_smul_flattenInt_le n _, ?_, flattenInt_ne_zero n hs⟩
  · intro i j
    rw [Matrix.smul_apply, zsmul_eq_mul]
    push_cast
    rw [flattenInt_cast, div_one]
    ring
  · exact smul_ne_zero hc (flattenInt_ne_zero n hs)

end GoldbachATG

/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 模 2^q 同余刚性之单位倍数推广（CongrUnit）

`ModRigidity` 证明了：与展平在素数行子块上模 `2^q` 同余的整数矩阵，秩至少为
`goldbachCount n`。本模块把基线从「展平的素行子块 `permBlockInt n`」推广到
它的**单位倍数**（奇数缩放）`c • permBlockInt n`：若素行子块模 `2^q` 同余于
`c • permBlockInt n`（`c` 是 ℤ 的单位，即 `c = ±1`），则秩下界仍然成立。

证明机制：素行子块 `L_sub = c • permBlockInt n + 2^q · K`，取 `ZMod (2^q)`
后扰动项消失，行列式同余于 `c ^ s · (±1)`（`s = Fintype.card (PIdx n)` 为块
大小）；`c` 的像在 `ZMod (2^q)` 中仍是单位（环同态保持单位），单位之幂与
`±1` 之积是单位，而非平凡环中单位非零，故子块行列式非零、秩恰为
`goldbachCount n`，再经子块秩 ≤ 全秩得下界。

推论（格点形式）：若 `L` 带格点分解 `L = Zi/2^b + 2^q·Ki` 且素行子块模
`2^q` 同余于 `c • permBlockInt n`，则 `M2 = L − 2^q·Ki = Zi/2^b` 仍同余，
于是 `goldbachCount n ≤ rank Zi ≤ R`。这把 `ModRigidity` 的格点刚性从
「同余于展平」推广到「同余于展平的单位倍数」。

主结果：
* `permBlock_unit_smul_congr_det_ne_zero`：`c • permBlockInt n + 2^q·K`
  行列式非零；
* `rank_unit_smul_congr_ge`：模同余于单位倍数 ⇒ ℚ 秩 ≥ `goldbachCount n`；
* `goldbachCount_le_grid_rank_of_modCongr_unit`：格点推论；
* `modCongr_unit_of_congr`：`c = 1` 特例与 `ModRigidity` 前提的一致性检查。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.ModRigidity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 单位倍数刚性：行列式形式 -/

/-- **单位倍数刚性（行列式形式）**：`q ≥ 1`、`c` 是 ℤ 的单位时，
`c • permBlockInt n + 2^q · K` 的行列式非零。证明：取 `ZMod (2^q)` 后
扰动项消失，行列式同余于 `c ^ s · (±1)`（`s` 为块大小）；`c` 的像是
`ZMod (2^q)` 的单位，单位之幂与 `±1` 之积是单位，非平凡环中单位非零。 -/
theorem permBlock_unit_smul_congr_det_ne_zero (n : ℕ) {q : ℕ} (hq : 0 < q)
    {c : ℤ} (hc : IsUnit c) (K : Matrix (PIdx n) (PIdx n) ℤ) :
    (c • permBlockInt n + ((2 ^ q : ℕ) : ℤ) • K).det ≠ 0 := by
  classical
  have hnt : Nontrivial (ZMod (2 ^ q)) := ⟨⟨0, 1, by
    intro h
    have h2 : (2 ^ q : ℕ) = 1 := ZMod.one_eq_zero_iff.mp h.symm
    have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
    omega⟩⟩
  have hcast : ∀ z : ℤ, (Int.castRingHom (ZMod (2 ^ q))) z = (z : ZMod (2 ^ q)) := by
    intro z
    simp [Int.castRingHom]
  have h0 : (Int.cast ((2 ^ q : ℕ) : ℤ) : ZMod (2 ^ q)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc' : IsUnit ((c : ZMod (2 ^ q))) :=
    IsUnit.map (Int.castRingHom (ZMod (2 ^ q))).toMonoidHom hc
  have hmap : (Int.castRingHom (ZMod (2 ^ q))).mapMatrix
      (c • permBlockInt n + ((2 ^ q : ℕ) : ℤ) • K)
      = (Int.castRingHom (ZMod (2 ^ q))).mapMatrix (c • permBlockInt n) := by
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      hcast, Int.cast_add, Int.cast_mul, h0, zero_mul, add_zero]
  have hsmul : (Int.castRingHom (ZMod (2 ^ q))).mapMatrix (c • permBlockInt n)
      = (c : ZMod (2 ^ q)) •
        ((Int.castRingHom (ZMod (2 ^ q))).mapMatrix (permBlockInt n)) := by
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hcast,
      Int.cast_mul]
  have h1 : (Int.castRingHom (ZMod (2 ^ q)))
      ((c • permBlockInt n + ((2 ^ q : ℕ) : ℤ) • K).det)
      = (c : ZMod (2 ^ q)) ^ Fintype.card (PIdx n)
        * (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n).det) := by
    rw [RingHom.map_det, hmap, hsmul, Matrix.det_smul, ← RingHom.map_det]
  intro hzero
  have hz : (Int.castRingHom (ZMod (2 ^ q)))
      ((c • permBlockInt n + ((2 ^ q : ℕ) : ℤ) • K).det) = 0 := by
    rw [hzero, map_zero]
  rw [h1] at hz
  have hpow : IsUnit ((c : ZMod (2 ^ q)) ^ Fintype.card (PIdx n)) :=
    IsUnit.pow _ hc'
  rcases permBlockInt_det_eq n with hd | hd
  · rw [hd, map_one, mul_one] at hz
    exact IsUnit.ne_zero hpow hz
  · rw [hd, map_neg, map_one, mul_neg_one, neg_eq_zero] at hz
    exact IsUnit.ne_zero hpow hz

/-! ## 2. 模同余于单位倍数 ⇒ 秩下界 -/

/-- **单位倍数刚性（秩形式）**：素行子块与 `c • permBlockInt n` 模 `2^q`
同余（`q ≥ 1`、`c` 单位）的整数矩阵，其 ℚ 化秩至少为 `goldbachCount n`。
证明：同余给出 `L_sub = c • permBlockInt n + 2^q · K`，由 §1 子块行列式
非零，秩恰为块大小 `= goldbachCount n`，再经子块秩 ≤ 全秩。 -/
theorem rank_unit_smul_congr_ge (n : ℕ) {q : ℕ} (hq : 0 < q) {c : ℤ} (hc : IsUnit c)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q))
        = ((c * permBlockInt n ↑i ↑j : ℤ) : ZMod (2 ^ q))) :
    goldbachCount n ≤ Matrix.rank (L.map (fun z => (z : ℚ))) := by
  classical
  have hdvd : ∀ i j : PIdx n,
      ∃ k : ℤ, L ↑i ↑j - c * permBlockInt n ↑i ↑j = ((2 ^ q : ℕ) : ℤ) * k := by
    intro i j
    have h1 : (Int.cast (L ↑i ↑j - c * permBlockInt n ↑i ↑j) : ZMod (2 ^ q)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero, hcong i j]
    exact exists_eq_mul_right_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1)
  choose kk hkk using hdvd
  have hsub : (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1)))
      = c • permBlockInt n
        + ((2 ^ q : ℕ) : ℤ) • (Matrix.of fun i j : PIdx n => kk i j) := by
    funext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply]
    have h1 := sub_eq_iff_eq_add.mp (hkk i j)
    rw [h1]
    ring
  have hdetℤ : (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    have h1 := permBlock_unit_smul_congr_det_ne_zero n hq hc
      (Matrix.of fun i j : PIdx n => kk i j)
    rw [← hsub] at h1
    exact h1
  have hdetℚ : ((L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ))).det ≠ 0 := by
    have h1 := (Int.castRingHom ℚ).map_det
      (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1)))
    rw [RingHom.mapMatrix_apply] at h1
    have h2 : (Int.castRingHom ℚ)
        ((L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
          (Subtype.val : PIdx n → Fin (n + 1))).det) ≠ 0 :=
      Int.cast_ne_zero.mpr hdetℤ
    rw [h1] at h2
    exact h2
  have hrank_sub : Matrix.rank
      ((L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ)))
      = goldbachCount n := by
    rw [Matrix.rank_of_det_ne_zero hdetℚ, Fintype.card_coe]
    exact goldbachRowSet_card_eq_goldbachCount n
  have hle : Matrix.rank
      ((L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).map (fun z => (z : ℚ)))
      ≤ Matrix.rank (L.map (fun z => (z : ℚ))) := by
    have hle0 : Matrix.rank ((L.map (fun z => (z : ℚ))).submatrix
        (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1)))
        ≤ Matrix.rank (L.map (fun z => (z : ℚ))) :=
      Matrix.rank_submatrix_le (L.map (fun z => (z : ℚ)))
        (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))
    rw [← Matrix.submatrix_map]
    exact hle0
  exact (le_of_eq hrank_sub.symm).trans hle

/-! ## 3. 格点推论：同余于单位倍数 + 格点分解 ⇒ 格点秩下界 -/

/-- **格点推论（单位倍数版）**：若 `L` 的素行子块与 `c • permBlockInt n`
模 `2^q` 同余（`q ≥ 1`、`c` 单位）且带格点分解 `L = Zi/2^b + 2^q·Ki`，则
格点部分秩 `R ≥ goldbachCount n`。证明：`M2 = L − 2^q·Ki = Zi/2^b` 仍与
`c • permBlockInt n` 同余（`2^q·Ki ≡ 0`），由 §2 得
`goldbachCount n ≤ rank M2 = rank (Zi/2^b) = rank Zi ≤ R`。 -/
theorem goldbachCount_le_grid_rank_of_modCongr_unit (n : ℕ) {b q R : ℕ} (hq : 0 < q)
    {c : ℤ} (hc : IsUnit c)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q))
        = ((c * permBlockInt n ↑i ↑j : ℤ) : ZMod (2 ^ q)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    goldbachCount n ≤ R := by
  classical
  obtain ⟨M2, hM2⟩ : ∃ M2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      M2 = L - ((2 ^ q : ℕ) : ℤ) • Ki := ⟨_, rfl⟩
  have hM2ent : ∀ i j : Fin (n + 1),
      M2 i j = L i j - ((2 ^ q : ℕ) : ℤ) * Ki i j := by
    intro i j
    rw [hM2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  -- (a) ℚ 层：M2 = Zi / 2^b
  have hMent : ∀ i j : Fin (n + 1),
      ((M2 i j : ℤ) : ℚ) = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ) := by
    intro i j
    have h1 := hA i j
    rw [hM2ent i j]
    push_cast at h1 ⊢
    linarith
  have hMscale : (M2.map (fun z => (z : ℚ)))
      = (1 / ((2 ^ b : ℕ) : ℚ)) • (Zi.map (fun z => (z : ℚ))) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hMent i j]
    field_simp
  have hr1 : Matrix.rank (M2.map (fun z => (z : ℚ))) ≤ R := by
    rw [hMscale]
    refine le_trans (rank_smul_le _ _) hrank
  -- (b) M2 仍与 c • permBlockInt n 模 2^q 同余
  have hcong2 : ∀ i j : PIdx n,
      (M2 ↑i ↑j : ZMod (2 ^ q))
        = ((c * permBlockInt n ↑i ↑j : ℤ) : ZMod (2 ^ q)) := by
    intro i j
    have h0 : (Int.cast ((2 ^ q : ℕ) : ℤ) : ZMod (2 ^ q)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hM2ent ↑i ↑j, Int.cast_sub, Int.cast_mul, h0, zero_mul, sub_zero]
    exact hcong i j
  -- (c) 合流
  exact le_trans (rank_unit_smul_congr_ge n hq hc M2 hcong2) hr1

/-! ## 4. `c = 1` 特例与 `ModRigidity` 前提的一致性检查 -/

/-- **一致性检查**：`c = 1` 时，「模同余于展平」（`ModRigidity` 主推论的
前提）蕴含「模同余于单位倍数 `1 • permBlockInt n`」（本模块主推论的前提）——
两个推论的前提相容，本模块确为 `ModRigidity` 的推广。 -/
theorem modCongr_unit_of_congr (n : ℕ) {q : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q))) :
    ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q))
        = ((1 * permBlockInt n ↑i ↑j : ℤ) : ZMod (2 ^ q)) := by
  intro i j
  rw [one_mul, hcong i j]
  have hfe := congrFun (congrFun (flattenInt_submatrix_eq_perm n) i) j
  exact congrArg (fun z : ℤ => (z : ZMod (2 ^ q))) hfe

end GoldbachATG

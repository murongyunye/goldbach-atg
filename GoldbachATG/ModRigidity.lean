/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 模 2^q 同余刚性（ModRigidity）

`GridInstance`/`DiagPerturb` 证明了对精确展平的加性扰动不改变秩。本模块
给出一个更强、更普适的刚性：**任何**与展平在素数行子块上模 `2^q` 同余的
整数矩阵，其 ℚ 秩至少为 `goldbachCount n`——不需要任何贴近性或小扰动手段。

证明机制：素数子块 `L_sub = permBlockInt n + 2^q · K`，两边取
`ZMod (2^q)` 后扰动项消失，行列式同余于 `±1`；而 `2^q ≥ 2` 时 `±1 ≠ 0`
（`ZMod (2^q)` 非退化），故子块行列式非零、秩恰为 `goldbachCount n`，
再经子块秩 ≤ 全秩得下界。

推论（格点形式）：若 `L` 带格点分解 `L = Zi/2^b + 2^q·Ki` 且与展平模
`2^q` 同余，则 `M2 = L − 2^q·Ki = Zi/2^b` 仍与展平同余，于是
`goldbachCount n ≤ rank Zi ≤ R`。这把 `DivisibleRank` 的相图刚性
（`b ≥ 1, q ≥ 1` 无实例）从「精确展平 + 贴近性」推广到「仅模同余」：
**模 `2^q` 同余于展平的矩阵不存在低秩格点分解**。

主结果：
* `flattenInt_mod_congr_det_ne_zero`：素数子块行列式非零；
* `rank_flattenInt_mod_congr_ge`：模同余 ⇒ ℚ 秩 ≥ `goldbachCount n`；
* `goldbachCount_le_grid_rank_of_modCongr`：格点推论——同余 + 格点分解
  ⇒ 格点秩 `R ≥ goldbachCount n`。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.GridInstance
import GoldbachATG.ErrorTradeoff

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 素数子块行列式非零 -/

/-- **模同余刚性（行列式形式）**：若 `L` 在素数行子块上与 `flattenInt n`
模 `2^q` 同余（`q ≥ 1`），则素数子块行列式非零。证明：同余给出
`L_sub = permBlockInt n + 2^q·K`；取 `ZMod (2^q)` 后扰动项消失，
行列式同余于 `±1 ≠ 0`。 -/
theorem flattenInt_mod_congr_det_ne_zero (n : ℕ) {q : ℕ} (hq : 0 < q)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q))) :
    (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
  classical
  have hcast : ∀ z : ℤ, (Int.castRingHom (ZMod (2 ^ q))) z = (z : ZMod (2 ^ q)) := by
    intro z
    simp [Int.castRingHom]
  have h0 : (Int.cast ((2 ^ q : ℕ) : ℤ) : ZMod (2 ^ q)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdvd : ∀ i j : PIdx n,
      ∃ k : ℤ, L ↑i ↑j - flattenInt n ↑i ↑j = ((2 ^ q : ℕ) : ℤ) * k := by
    intro i j
    have h1 : (Int.cast (L ↑i ↑j - flattenInt n ↑i ↑j) : ZMod (2 ^ q)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero, hcong i j]
    exact exists_eq_mul_right_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1)
  choose kk hkk using hdvd
  have hsub : (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1)))
      = permBlockInt n + ((2 ^ q : ℕ) : ℤ) • (Matrix.of fun i j : PIdx n => kk i j) := by
    funext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply]
    have hfe : flattenInt n ↑i ↑j = permBlockInt n i j :=
      congrFun (congrFun (flattenInt_submatrix_eq_perm n) i) j
    have h1 := sub_eq_iff_eq_add.mp (hkk i j)
    rw [h1, hfe]
    ring
  have hmap : (Int.castRingHom (ZMod (2 ^ q))).mapMatrix
      (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1)))
      = (Int.castRingHom (ZMod (2 ^ q))).mapMatrix (permBlockInt n) := by
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hsub]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hcast, Int.cast_add,
      Int.cast_mul, h0, zero_mul, add_zero]
  have hcong' : (Int.castRingHom (ZMod (2 ^ q)))
      ((L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
        (Subtype.val : PIdx n → Fin (n + 1))).det)
      = (Int.castRingHom (ZMod (2 ^ q))) ((permBlockInt n).det) := by
    rw [RingHom.map_det, RingHom.map_det, hmap]
  rcases permBlockInt_det_eq n with h | h
  · intro h0'
    have h2 := hcong'.symm
    rw [h, map_one, h0', map_zero] at h2
    have h9 : (1 : ZMod (2 ^ q)) = 0 := h2
    rw [ZMod.one_eq_zero_iff] at h9
    have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
    omega
  · intro h0'
    have h2 := hcong'.symm
    rw [h, map_neg, map_one, h0', map_zero] at h2
    have h9 : (-(1 : ZMod (2 ^ q))) = 0 := h2
    rw [neg_eq_zero, ZMod.one_eq_zero_iff] at h9
    have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
    omega

/-! ## 2. 模同余 ⇒ 秩下界 -/

/-- **模同余刚性（秩形式）**：与展平在素数行子块上模 `2^q` 同余的整数
矩阵，其 ℚ 化秩至少为 `goldbachCount n`。 -/
theorem rank_flattenInt_mod_congr_ge (n : ℕ) {q : ℕ} (hq : 0 < q)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q))) :
    goldbachCount n ≤ Matrix.rank (L.map (fun z => (z : ℚ))) := by
  have hdetℤ : (L.submatrix (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 :=
    flattenInt_mod_congr_det_ne_zero n hq L hcong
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
      ≤ Matrix.rank (L.map (fun z => (z : ℚ))) :=
    by
      have hle0 : Matrix.rank ((L.map (fun z => (z : ℚ))).submatrix
          (Subtype.val : PIdx n → Fin (n + 1))
          (Subtype.val : PIdx n → Fin (n + 1)))
          ≤ Matrix.rank (L.map (fun z => (z : ℚ))) :=
        Matrix.rank_submatrix_le (L.map (fun z => (z : ℚ)))
          (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))
      rw [← Matrix.submatrix_map]
      exact hle0
  exact (le_of_eq hrank_sub.symm).trans hle

/-! ## 3. 格点推论：同余 + 格点分解 ⇒ 格点秩下界 -/

/-- **格点推论**：若 `L` 与展平模 `2^q` 同余（素数行子块上）且带格点分解
`L = Zi/2^b + 2^q·Ki`，则格点部分秩 `R ≥ goldbachCount n`。证明：
`M2 = L − 2^q·Ki = Zi/2^b` 仍与展平同余（`2^q·Ki ≡ 0`），由 §2 得
`goldbachCount n ≤ rank M2 = rank (Zi/2^b) = rank Zi ≤ R`。
这把相图刚性从「精确展平 + 贴近性」推广到「仅模同余」。 -/
theorem goldbachCount_le_grid_rank_of_modCongr (n : ℕ) {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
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
  -- (b) M2 仍与展平模 2^q 同余
  have hcong2 : ∀ i j : PIdx n,
      (M2 ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)) := by
    intro i j
    have h0 : (Int.cast ((2 ^ q : ℕ) : ℤ) : ZMod (2 ^ q)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hM2ent ↑i ↑j, Int.cast_sub, Int.cast_mul, h0, zero_mul, sub_zero]
    exact hcong i j
  -- (c) 合流
  exact le_trans (rank_flattenInt_mod_congr_ge n hq M2 hcong2) hr1

end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import GoldbachATG.SpectralPerturb

/-!
# SpectralPerturbInt —— 整环上的结构化扰动判据 + 模同余刚性组合

SpectralPerturb.lean 的结构化扰动判据建立在域上；本模块把其中不依赖域特有
结构的部分泛化到一般交换环 / 整环，并与模 `s` 同余刚性组合：当扰动谱幅度
整体落在理想 `(s)` 中且基线平移 `c` 是单位（ℤ 上即 `±1`）时，任意幺模相似
变换 `U * (diagonal d + c • 1) * U⁻¹` 恒非奇异。

主要结果：

* `similarity_det_eq_int`：整环版行列式相似不变性
  `det (U * M * U⁻¹) = det M`（仅需 `[CommRing K]` 与 `IsUnit U.det`）。
* `similarity_mulVec_zero_iff_int`：核关系的相似不变性（整环版）。
* `similarity_kernel_zero_int`：核刚性主定理的整环版
  （`[CommRing K] [IsDomain K]`，用 `mul_eq_zero` 替代域消去）。
* `similarity_congr_det_ne_zero`：**模同余 × 结构化扰动组合主定理**——
  `s ≥ 2`、`c` 是 ℤ 单位、`∀ j, s ∣ d j` 时
  `det (U * (diagonal d + c • 1) * U⁻¹) ≠ 0`。证明：det 化为
  `∏ (c + d j)`，取 `ZMod s` 后每项 `d j` 消失、剩下单位 `c` 的幂，非零。
* `similarity_congr_det_ne_zero_two_pow`：`s = 2^q`（`q ≥ 1`）特例，
  与 ModRigidity.lean 的模 `2^q` 同余刚性口径对齐。
* `similarity_congr_rank_card`：整环直接满秩版
  `rank (U * (diagonal d + c • 1) * U⁻¹) = card m`（`rank_of_det_ne_zero`
  在 `[CommRing] [IsDomain]` 下即可用，无需 ℚ 化桥）。
* `similarity_congr_rank_map_rat`：ℚ 化秩版本。

在格点相图中，`c` 对应基线置换块特征（镜置特征 `±1`），`d` 对应扰动谱
幅度；模 `2^q` 同余刚性保证扰动幅度整体被 `2^q` 吸收，组合判据说明该类
结构化扰动在任意幺模相似坐标下保持非奇异，割秩下界链闭合。
-/

namespace GoldbachATG

open scoped Matrix

section Similarity

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [CommRing K]

/-- 整环版行列式相似不变性：`IsUnit U.det` 时 `det (U * M * U⁻¹) = det M`。
域版用 `field_simp` 消单位，这里改用结合律 / 交换律 + `h1` 重排。 -/
theorem similarity_det_eq_int (U M : Matrix m m K) (hU : IsUnit U.det) :
    (U * M * U⁻¹).det = M.det := by
  have h1 : U.det * (U⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv U hU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  have key : (U.det * M.det) * (U⁻¹).det = M.det := by
    rw [mul_assoc, mul_comm M.det (U⁻¹).det, ← mul_assoc, h1, one_mul]
  rw [key]

/-- 整环版核空间相似不变性：核关系在相似变换下共轭转移。 -/
theorem similarity_mulVec_zero_iff_int (U M : Matrix m m K) (hU : IsUnit U.det)
    (v : m → K) :
    (M *ᵥ v = 0) ↔ ((U * M * U⁻¹) *ᵥ (U *ᵥ v) = 0) := by
  constructor
  · intro h
    rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul U hU,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul U hU,
      Matrix.mul_one] at h
    rw [← Matrix.mulVec_mulVec] at h
    have e : U⁻¹ *ᵥ (U *ᵥ (M *ᵥ v)) = M *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
    rw [← e, h, Matrix.mulVec_zero]

end Similarity

section Kernel

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [CommRing K] [IsDomain K]

/-- 整环版核刚性主定理：若每个谱平移 `d j + c ≠ 0`（ℤ 上由 `mul_eq_zero`
的整环消去保证），则结构化扰动 `U * (diagonal d + c • 1) * U⁻¹` 的核为零。 -/
theorem similarity_kernel_zero_int (d : m → K) {c : K}
    (hd : ∀ j, d j + c ≠ 0) (U : Matrix m m K) (hU : IsUnit U.det) (v : m → K)
    (h : (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹) *ᵥ v = 0) :
    v = 0 := by
  set W : Matrix m m K := Matrix.diagonal d + c • (1 : Matrix m m K) with hW
  have hWd : W = Matrix.diagonal (fun i => d i + c) := by
    rw [hW]
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  have hvp : U *ᵥ (U⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
  have hw : W *ᵥ (U⁻¹ *ᵥ v) = 0 := by
    rw [similarity_mulVec_zero_iff_int U W hU, hvp, h]
  have hpow : ∀ i, (U⁻¹ *ᵥ v) i = 0 := by
    intro i
    have hi : (W *ᵥ (U⁻¹ *ᵥ v)) i = (0 : m → K) i := congrFun hw i
    rw [hWd, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact mul_eq_zero.mp hi |>.resolve_left (hd i)
  have hw0 : U⁻¹ *ᵥ v = 0 := funext hpow
  rw [← hvp, hw0, Matrix.mulVec_zero]

/-- 整环版对角平移满秩：判据成立时扰动矩阵满秩。 -/
theorem similarity_rank_card_int (d : m → K) {c : K}
    (hd : ∀ j, d j + c ≠ 0) (U : Matrix m m K) (hU : IsUnit U.det) :
    (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹).rank
      = Fintype.card m := by
  have hdiag : Matrix.diagonal d + c • (1 : Matrix m m K)
      = Matrix.diagonal (fun i => d i + c) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  have hdet : (U * (Matrix.diagonal d + c • (1 : Matrix m m K)) * U⁻¹).det ≠ 0 := by
    rw [similarity_det_eq_int U _ hU, hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a (_ : a ∈ Finset.univ) => hd a
  exact Matrix.rank_of_det_ne_zero hdet

end Kernel

section CongrRigidity

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **模同余 × 结构化扰动组合主定理**：`s ≥ 2`，基线平移 `c` 是 ℤ 单位
（即 `±1`），扰动谱幅度整体落在理想 `(s)` 中，则任意幺模相似变换
`U * (diagonal d + c • 1) * U⁻¹` 的行列式非零。
证明：det 化为 `∏ (c + d j)`；取 `ZMod s` 后每项 `d j` 消失，行列式
同余于单位 `c` 的 `card m` 次幂，非零，矛盾。 -/
theorem similarity_congr_det_ne_zero {s : ℕ} (hs : 1 < s) {c : ℤ} (hc : IsUnit c)
    (d : m → ℤ) (hcong : ∀ j, (s : ℤ) ∣ d j) (U : Matrix m m ℤ)
    (hU : IsUnit U.det) :
    (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).det ≠ 0 := by
  classical
  have hdiag : Matrix.diagonal d + c • (1 : Matrix m m ℤ)
      = Matrix.diagonal (fun i => c + d i) := by
    rw [Matrix.smul_one_eq_diagonal]
    ext i j
    by_cases h : i = j
    · simp [h, add_comm]
    · simp [h]
  intro h0
  rw [similarity_det_eq_int U _ hU, hdiag, Matrix.det_diagonal] at h0
  have hcast : ∀ z : ℤ, (Int.castRingHom (ZMod s)) z = (z : ZMod s) := by
    intro z
    simp [Int.castRingHom]
  have hunit : IsUnit ((c : ZMod s)) :=
    IsUnit.map (Int.castRingHom (ZMod s) : ℤ →* ZMod s) hc
  have : Fact (1 < s) := ⟨hs⟩
  have hnz : ((c : ZMod s)) ^ Fintype.card m ≠ 0 := (hunit.pow _).ne_zero
  have hterm : ∀ i : m, ((d i : ZMod s)) = 0 := by
    intro i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hcong i
  have hmap : (Int.castRingHom (ZMod s))
      (Finset.prod Finset.univ (fun i : m => c + d i))
      = ((c : ZMod s)) ^ Fintype.card m := by
    rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (map_add (Int.castRingHom (ZMod s)) c (d i)).trans (by
      simp only [hcast, hterm i, add_zero])
  have hz : ((c : ZMod s)) ^ Fintype.card m = 0 := by
    rw [← hmap, h0, map_zero]
  exact hnz hz

/-- 组合判据的 `s = 2^q` 特例：扰动谱幅度模 `2^q` 归零（与
ModRigidity.lean 的模 `2^q` 同余刚性同口径），基线平移 `c = ±1`，
则幺模相似结构化扰动恒非奇异。 -/
theorem similarity_congr_det_ne_zero_two_pow {q : ℕ} (hq : 0 < q) {c : ℤ}
    (hc : IsUnit c) (d : m → ℤ) (hcong : ∀ j, ((d j : ZMod (2 ^ q))) = 0)
    (U : Matrix m m ℤ) (hU : IsUnit U.det) :
    (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).det ≠ 0 := by
  have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
  refine similarity_congr_det_ne_zero hlt hc d (fun j => ?_) U hU
  have hj := hcong j
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  exact hj

/-- 组合判据的整环直接满秩版：`rank_of_det_ne_zero` 在
`[CommRing] [IsDomain]` 下即可用，无需 ℚ 化桥。 -/
theorem similarity_congr_rank_card {s : ℕ} (hs : 1 < s) {c : ℤ} (hc : IsUnit c)
    (d : m → ℤ) (hcong : ∀ j, (s : ℤ) ∣ d j) (U : Matrix m m ℤ)
    (hU : IsUnit U.det) :
    (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).rank
      = Fintype.card m :=
  Matrix.rank_of_det_ne_zero
    (similarity_congr_det_ne_zero hs hc d hcong U hU)

/-- 组合判据的 ℚ 化秩版本：ℤ 行列式非零经 `RingHom.map_det` 桥接到
ℚ 化矩阵的行列式非零，再取满秩。 -/
theorem similarity_congr_rank_map_rat {s : ℕ} (hs : 1 < s) {c : ℤ} (hc : IsUnit c)
    (d : m → ℤ) (hcong : ∀ j, (s : ℤ) ∣ d j) (U : Matrix m m ℤ)
    (hU : IsUnit U.det) :
    Matrix.rank
      ((U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).map
        (fun z => (z : ℚ)))
      = Fintype.card m := by
  have hdet : (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).det ≠ 0 :=
    similarity_congr_det_ne_zero hs hc d hcong U hU
  have h1 := (Int.castRingHom ℚ).map_det
    (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹)
  rw [RingHom.mapMatrix_apply] at h1
  have h2 : (Int.castRingHom ℚ)
      (U * (Matrix.diagonal d + c • (1 : Matrix m m ℤ)) * U⁻¹).det ≠ 0 :=
    Int.cast_ne_zero.mpr hdet
  rw [h1] at h2
  exact Matrix.rank_of_det_ne_zero h2

end CongrRigidity

end GoldbachATG

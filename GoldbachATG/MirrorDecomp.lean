/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# 对合矩阵的谱投影分解与 Goldbach 镜像置换块（MirrorDecomp）

镜像置换块 `permBlockR n ℚ`（`p ↦ n − p` 的置换矩阵）是一个对合：`P * P = 1`。
本模块把这一对合的 `+1 / −1` 特征空间分解形式化，并把它实例化到 Goldbach 展平矩阵的
镜像结构上。

主结果：

* `involutionEven` / `involutionOdd`：对合 `P` 的 `+1`、`−1` 特征子空间；
* `involution_isCompl`：两者互补（`v = (v + P v)/2 + (v − P v)/2`，特征 ≠ 2）；
* `finrank_involutionEven_add_finrank_involutionOdd`：
  `finrank even + finrank odd = card m`；
* `range_one_add` / `range_one_sub`：`(1 + P)` 的像恰为偶空间，`(1 − P)` 的像恰为奇空间；
* **主定理** `rank_one_add_add_rank_one_sub`：任意对合 `P * P = 1` 有
  `rank (1 + P) + rank (1 − P) = card m`——两个谱投影的秩恰把全空间维数分尽；
* Goldbach 实例 `rank_one_add_permBlockQ_add_rank_one_sub_permBlockQ`：
  `rank (1 + P) + rank (1 − P) = goldbachCount n`。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.GridInstance
import Mathlib.Tactic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 对合矩阵的 `mulVec` 平方为恒等 -/

section General

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- 对合矩阵（`P * P = 1`）的 `mulVec` 作用是对合：`P *ᵥ (P *ᵥ v) = v`。 -/
theorem involution_mulVec {P : Matrix m m ℚ} (hP : P * P = 1) (v : m → ℚ) :
    P *ᵥ (P *ᵥ v) = v := by
  have h := Matrix.mulVec_mulVec (v := v) (M := P) (N := P)
  rw [hP, Matrix.one_mulVec] at h
  exact h

/-! ## 2. 对合的特征子空间 -/

/-- 对合 `P` 的 `+1` 特征空间（镜像偶空间）：被 `P` 固定的向量。 -/
def involutionEven (P : Matrix m m ℚ) : Submodule ℚ (m → ℚ) where
  carrier := {v | P *ᵥ v = v}
  zero_mem' := by
    show P *ᵥ (0 : m → ℚ) = 0
    rw [Matrix.mulVec_zero]
  add_mem' := by
    intro a b ha hb
    show P *ᵥ (a + b) = a + b
    rw [Matrix.mulVec_add, ha, hb]
  smul_mem' := by
    intro c a ha
    show P *ᵥ (c • a) = c • a
    rw [Matrix.mulVec_smul, ha]

/-- 对合 `P` 的 `−1` 特征空间（镜像奇空间）：被 `P` 取负的向量。 -/
def involutionOdd (P : Matrix m m ℚ) : Submodule ℚ (m → ℚ) where
  carrier := {v | P *ᵥ v = -v}
  zero_mem' := by
    show P *ᵥ (0 : m → ℚ) = -(0 : m → ℚ)
    rw [Matrix.mulVec_zero]
    simp
  add_mem' := by
    intro a b ha hb
    show P *ᵥ (a + b) = -(a + b)
    rw [Matrix.mulVec_add, ha, hb, neg_add]
  smul_mem' := by
    intro c a ha
    show P *ᵥ (c • a) = -(c • a)
    rw [Matrix.mulVec_smul, ha, smul_neg]

/-- **对合分解**：`+1` 特征空间与 `−1` 特征空间互补。

显式分解：`v = (v + P v)/2 + (v − P v)/2`；特征 ≠ 2 保证两者交为 `{0}`。 -/
theorem involution_isCompl {P : Matrix m m ℚ} (hP : P * P = 1) :
    IsCompl (involutionEven P) (involutionOdd P) := by
  have hPP : ∀ v : m → ℚ, P *ᵥ (P *ᵥ v) = v := involution_mulVec hP
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    have h1 : P *ᵥ v = v := hv
    have h2 : P *ᵥ v = -v := hv'
    have h3 : v = -v := h1.symm.trans h2
    funext x
    have hx := congrFun h3 x
    simp only [Pi.neg_apply] at hx
    have hx2 : v x + v x = 0 := by linear_combination hx
    have hx3 : (2 : ℚ) * v x = 0 := by rw [two_mul]; exact hx2
    exact (mul_eq_zero.mp hx3).resolve_left (by norm_num)
  · rw [codisjoint_iff_le_sup]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℚ) • (v + P *ᵥ v), ?_, (1 / 2 : ℚ) • (v - P *ᵥ v), ?_, ?_⟩
    · show P *ᵥ ((1 / 2 : ℚ) • (v + P *ᵥ v)) = (1 / 2 : ℚ) • (v + P *ᵥ v)
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, hPP, add_comm]
    · show P *ᵥ ((1 / 2 : ℚ) • (v - P *ᵥ v)) = -((1 / 2 : ℚ) • (v - P *ᵥ v))
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hPP, ← smul_neg, neg_sub]
    · funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

/-- **维数守恒**：对合的两个特征空间维数之和等于全空间维数 `card m`。 -/
theorem finrank_involutionEven_add_finrank_involutionOdd {P : Matrix m m ℚ}
    (hP : P * P = 1) :
    Module.finrank ℚ (involutionEven P) + Module.finrank ℚ (involutionOdd P)
      = Fintype.card m := by
  have h := Submodule.finrank_add_eq_of_isCompl (involution_isCompl hP)
  rw [h, Module.finrank_fintype_fun_eq_card]

/-! ## 3. 谱投影的像 -/

/-- `(1 + P) *ᵥ v = v + P *ᵥ v`。 -/
theorem one_add_mulVec {P : Matrix m m ℚ} (v : m → ℚ) :
    (1 + P) *ᵥ v = v + P *ᵥ v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]

/-- `(1 − P) *ᵥ v = v − P *ᵥ v`。 -/
theorem one_sub_mulVec {P : Matrix m m ℚ} (v : m → ℚ) :
    (1 - P) *ᵥ v = v - P *ᵥ v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- `(1 + P)` 的像恰为 `+1` 特征空间。 -/
theorem range_one_add {P : Matrix m m ℚ} (hP : P * P = 1) :
    (Matrix.mulVecLin (1 + P)).range = involutionEven P := by
  have hPP : ∀ v : m → ℚ, P *ᵥ (P *ᵥ v) = v := involution_mulVec hP
  apply le_antisymm
  · rintro x ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply]
    show P *ᵥ ((1 + P) *ᵥ v) = (1 + P) *ᵥ v
    rw [one_add_mulVec, Matrix.mulVec_add, hPP, add_comm]
  · intro e he
    rw [LinearMap.mem_range]
    have he' : P *ᵥ e = e := he
    refine ⟨(1 / 2 : ℚ) • e, ?_⟩
    rw [Matrix.mulVecLin_apply, one_add_mulVec, Matrix.mulVec_smul, he']
    have h2 : (1 / 2 : ℚ) • e + (1 / 2 : ℚ) • e = e := by
      rw [← add_smul]
      norm_num
    exact h2

/-- `(1 − P)` 的像恰为 `−1` 特征空间。 -/
theorem range_one_sub {P : Matrix m m ℚ} (hP : P * P = 1) :
    (Matrix.mulVecLin (1 - P)).range = involutionOdd P := by
  have hPP : ∀ v : m → ℚ, P *ᵥ (P *ᵥ v) = v := involution_mulVec hP
  apply le_antisymm
  · rintro x ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply]
    show P *ᵥ ((1 - P) *ᵥ v) = -((1 - P) *ᵥ v)
    rw [one_sub_mulVec, Matrix.mulVec_sub, hPP, neg_sub]
  · intro o ho
    rw [LinearMap.mem_range]
    have ho' : P *ᵥ o = -o := ho
    refine ⟨(1 / 2 : ℚ) • o, ?_⟩
    rw [Matrix.mulVecLin_apply, one_sub_mulVec, Matrix.mulVec_smul, ho']
    rw [smul_neg, sub_neg_eq_add]
    have h2 : (1 / 2 : ℚ) • o + (1 / 2 : ℚ) • o = o := by
      rw [← add_smul]
      norm_num
    exact h2

/-! ## 4. 主定理：谱投影秩和恒等式 -/

/-- **主定理（一般对合版）**：若 `P * P = 1`，则 `rank (1 + P) + rank (1 − P) = card m`。

证明：`rank (1 + P) = finrank (range (1 + P)) = finrank (偶空间)`，
`rank (1 − P) = finrank (奇空间)`，再用对合分解的维数守恒。 -/
theorem rank_one_add_add_rank_one_sub {P : Matrix m m ℚ} (hP : P * P = 1) :
    (1 + P).rank + (1 - P).rank = Fintype.card m := by
  rw [← Matrix.finrank_range_mulVecLin (1 + P), ← Matrix.finrank_range_mulVecLin (1 - P),
    range_one_add hP, range_one_sub hP]
  exact finrank_involutionEven_add_finrank_involutionOdd hP

end General

/-! ## 5. Goldbach 镜像置换块实例 -/

/-- `permBlockR n ℚ` 是对合矩阵：`P * P = 1`。 -/
theorem permBlockQ_mul_self (n : ℕ) : permBlockR n ℚ * permBlockR n ℚ = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hle : (i : ℕ) ≤ n := by
    have := i.val.isLt
    omega
  rw [Finset.sum_eq_single_of_mem (mirrorP n i) (Finset.mem_univ _)]
  · have h1 : permBlockR n ℚ i (mirrorP n i) = 1 := by
      simp only [permBlockR, mirrorP_val, reduceIte]
    rw [h1, one_mul]
    by_cases h : i = j
    · subst h
      show (if ((i : ℕ) = n - ((mirrorP n i : PIdx n) : ℕ)) then (1 : ℚ) else 0)
        = (if i = i then (1 : ℚ) else 0)
      rw [mirrorP_val, Nat.sub_sub_self hle]
      simp
    · have hne : ¬((j : ℕ) = n - ((mirrorP n i : PIdx n) : ℕ)) := by
        intro hj
        apply h
        apply Subtype.ext
        apply Fin.ext
        rw [mirrorP_val] at hj
        rw [hj, Nat.sub_sub_self hle]
      show (if ((j : ℕ) = n - ((mirrorP n i : PIdx n) : ℕ)) then (1 : ℚ) else 0)
        = (if i = j then (1 : ℚ) else 0)
      rw [ite_eq_right hne, ite_eq_right h]
  · intro k _ hk
    have hne : ¬((k : ℕ) = n - (i : ℕ)) := fun hh => hk (Subtype.ext (Fin.ext hh))
    simp only [permBlockR, ite_eq_right hne, zero_mul]

/-- **Goldbach 镜像谱分解**：镜像置换块的两个谱投影秩和恰为 `goldbachCount n`。 -/
theorem rank_one_add_permBlockQ_add_rank_one_sub_permBlockQ (n : ℕ) :
    (1 + permBlockR n ℚ).rank + (1 - permBlockR n ℚ).rank = goldbachCount n := by
  rw [rank_one_add_add_rank_one_sub (permBlockQ_mul_self n), Fintype.card_coe,
    goldbachRowSet_card_eq_goldbachCount]

end GoldbachATG

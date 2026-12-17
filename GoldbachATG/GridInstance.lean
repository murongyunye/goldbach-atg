/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 单点扰动实例机制（GridInstance）

格点相图（`DivisibleRank`）证明了精确展平点上的刚性：`b ≥ 1`、`q ≥ 1` 时
假设组无实例。本模块构造**最简单的非平凡实例族**：在精确展平的整数矩阵
`flattenInt n` 上加一个**单点扰动** `c • flattenInt n + singleEntry p mp`
（`mp` 是 `p` 的镜像指标），证明其 ℚ 化秩仍恰为 `goldbachCount n`——
单点扰动不改变秩。关键工具是镜像置换块的**核空间刚性**：
`c₁ • permBlockR + c₂ • singleEntry` 的核为零（`c₁ ≠ 0`、`c₁ + c₂ ≠ 0`），
因为置换块把任意向量搬到镜像指标上，而单点扰动恰好补上镜像位置的缺口。

主结果：
* `singleEntry` / `singleEntry_mulVec_apply`：单点矩阵及其 `mulVec` 逐点公式；
* `permBlockR` / `mirrorP` / `permBlockR_mulVec`：置换块的泛化版本与
  `mulVec` 逐点公式（`mulVec` 恰是「搬到镜像指标取值」）；
* `permBlockR_add_smul_single_mulVec_eq_zero`：核空间刚性——上述组合矩阵
  的核为零；
* `permBlockR_add_smul_single_det_ne_zero`：行列式非零推论；
* `rank_singlePerturb_eq`：**主定理**——单点扰动不改变展平的秩，
  `rank (ℚ化 (c • flattenInt n + singleEntry p mp)) = goldbachCount n`。

本文件全部证明完整，不新增公理。
-/
import GoldbachATG.DivisibleRank

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 单点矩阵与镜像指标 -/

/-- **单点矩阵**：仅 `(p, q)` 处为 1，其余为 0。 -/
def singleEntry {m : Type*} [DecidableEq m] {R : Type*} [Zero R] [One R]
    (p q : m) : Matrix m m R :=
  fun i j => if i = p ∧ j = q then (1 : R) else 0

/-- `singleEntry` 的 `mulVec` 逐点公式：把向量在 `q` 处的值搬到 `p`。 -/
theorem singleEntry_mulVec_apply {m : Type*} [DecidableEq m] [Fintype m] {R : Type*}
    [Semiring R] (p q : m) (v : m → R) (x : m) :
    (singleEntry p q *ᵥ v) x = if x = p then v q else 0 := by
  classical
  show ∑ y : m, singleEntry p q x y * v y = if x = p then v q else 0
  by_cases hx : x = p
  · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
    · simp [singleEntry, hx]
    · intro y _ hy
      simp [singleEntry, hx, hy]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [singleEntry]
    rw [ite_eq_right (fun h => hx h.1), zero_mul]

/-- 镜像指标：`PIdx n` 上的 `p ↦ n − p`（`mirror` 提升到素数行子类型）。 -/
def mirrorP (n : ℕ) (p : PIdx n) : PIdx n :=
  ⟨mirror n ↑p, mirror_mem_goldbachRowSet p.property⟩

/-- `mirrorP` 的值就是 `n − p`。 -/
theorem mirrorP_val (n : ℕ) (p : PIdx n) : (mirrorP n p : ℕ) = n - (p : ℕ) := rfl

/-- `mirrorP` 是对合。 -/
theorem mirrorP_involutive (n : ℕ) : Function.Involutive (mirrorP n) := fun p =>
  Subtype.ext (mirror_involutive n ↑p)

/-- 镜像置换块的泛域版本（`permBlockInt n` 即 `permBlockR n ℤ`）。 -/
def permBlockR (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (PIdx n) (PIdx n) R :=
  fun p q => if (q : ℕ) = n - (p : ℕ) then (1 : R) else 0

/-- `permBlockR` 的 `mulVec` 逐点公式：恰是「取镜像指标处的值」。 -/
theorem permBlockR_mulVec (n : ℕ) {R : Type*} [Semiring R]
    (v : PIdx n → R) (x : PIdx n) :
    (permBlockR n R *ᵥ v) x = v (mirrorP n x) := by
  show ∑ y : PIdx n, permBlockR n R x y * v y = v (mirrorP n x)
  rw [Finset.sum_eq_single_of_mem (mirrorP n x) (Finset.mem_univ _)]
  · simp only [permBlockR, mirrorP_val, reduceIte, one_mul]
  · intro y _ hy
    simp only [permBlockR]
    rw [ite_eq_right (show (y : ℕ) ≠ n - (x : ℕ) from fun h => hy (Subtype.ext (Fin.ext h))),
      zero_mul]

/-! ## 2. 核空间刚性 -/

/-- **核空间刚性**：`c₁ • permBlockR + c₂ • singleEntry`（`c₁ ≠ 0`、
`c₁ + c₂ ≠ 0`）的核为零。证明：矩阵作用在 `x` 上给出
`c₁ * v (mirrorP x) + c₂ * (if x = p then v q else 0)`；先逼出
`v q = 0`，再对任意 `y` 取 `x = mirrorP y` 逼出 `v y = 0`。 -/
theorem permBlockR_add_smul_single_mulVec_eq_zero (n : ℕ) {R : Type*} [Field R]
    {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc12 : c₁ + c₂ ≠ 0) (p q : PIdx n)
    (v : PIdx n → R)
    (hv : (c₁ • permBlockR n R + c₂ • singleEntry p q) *ᵥ v = 0) : v = 0 := by
  classical
  have hsplit : ∀ x : PIdx n,
      c₁ * v (mirrorP n x) + c₂ * (if x = p then v q else 0) = 0 := by
    intro x
    have h2 := hv
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at h2
    have h3 := congrFun h2 x
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, permBlockR_mulVec,
      singleEntry_mulVec_apply]
      using h3
  have hq0 : v q = 0 := by
    by_cases hpq : q = mirrorP n p
    · have h0 := hsplit p
      simp only [reduceIte] at h0
      rw [hpq, ← add_mul] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc12
      · rw [hpq]
        exact h
    · have hnp : mirrorP n q ≠ p := by
        intro h
        apply hpq
        rw [← h, mirrorP_involutive n q]
      have h0 := hsplit (mirrorP n q)
      rw [mirrorP_involutive n q, ite_eq_right hnp, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc₁
      · exact h
  funext y
  have h0 := hsplit (mirrorP n y)
  by_cases hy : mirrorP n y = p
  · rw [ite_eq_left hy, mirrorP_involutive n y, hq0, mul_zero, add_zero] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc₁
    · exact h
  · rw [ite_eq_right hy, mirrorP_involutive n y, mul_zero, add_zero] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc₁
    · exact h

/-- 行列式版本：核空间刚性 ⇒ 组合矩阵行列式非零。 -/
theorem permBlockR_add_smul_single_det_ne_zero (n : ℕ) {R : Type*} [Field R]
    {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc12 : c₁ + c₂ ≠ 0) (p q : PIdx n) :
    (c₁ • permBlockR n R + c₂ • singleEntry p q).det ≠ 0 := by
  intro h0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨v, hv0, hv⟩ := h0
  exact hv0 (permBlockR_add_smul_single_mulVec_eq_zero n hc₁ hc12 p q v hv)

/-! ## 3. 主定理：单点扰动不改变展平的秩 -/

/-- **主定理**：在精确展平的整数矩阵上加一个单点扰动
`c • flattenInt n + singleEntry p mp`（`mp` 是 `p` 的镜像指标），其 ℚ 化秩
仍恰为 `goldbachCount n`。上界走素数行支撑，下界走子块行列式（核空间刚性）。 -/
theorem rank_singlePerturb_eq (n : ℕ) (p : PIdx n) {c : ℤ} (hc : c ≠ 0)
    (hc1 : c + 1 ≠ 0) :
    Matrix.rank ((c • flattenInt n +
      singleEntry ((p : PIdx n) : Fin (n + 1))
        ((mirrorP n p : PIdx n) : Fin (n + 1))).map (fun z => (z : ℚ))) =
      goldbachCount n := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      M = c • flattenInt n + singleEntry ((p : PIdx n) : Fin (n + 1))
        ((mirrorP n p : PIdx n) : Fin (n + 1)) := ⟨_, rfl⟩
  rw [← hM]
  have hMentry : ∀ i j : Fin (n + 1), M i j = c * flattenInt n i j +
      singleEntry ((p : PIdx n) : Fin (n + 1))
        ((mirrorP n p : PIdx n) : Fin (n + 1)) i j := by
    intro i j
    rw [hM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  -- 上界：非零行都落在素数行集合
  have hub : Matrix.rank (M.map (fun z => (z : ℚ))) ≤ goldbachCount n := by
    rw [← goldbachRowSet_card_eq_goldbachCount]
    refine Matrix.rank_le_card_of_support_subset
      (M.map (fun z => (z : ℚ))) (goldbachRowSet n) ?_
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.mem_coe, goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    apply hi
    funext j
    have hz : flattenInt n i j = 0 := by
      rcases goldbachFlatten_entry_zero_or_one n i j with h0 | h1
      · simp [flattenInt, h0]
      · exfalso
        apply hnot
        have hmem := goldbachFlatten_apply_eq_one_iff.mp h1
        have hnpeq : n - (i : ℕ) = (j : ℕ) := by omega
        exact ⟨hmem.2.1, hnpeq ▸ hmem.2.2⟩
    have hpIn : Nat.Prime ((p : PIdx n) : ℕ) ∧ Nat.Prime (n - ((p : PIdx n) : ℕ)) := by
      simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        using p.property
    have hpp : i ≠ ((p : PIdx n) : Fin (n + 1)) := fun h => hnot (by rw [h]; exact hpIn)
    show (((M i j : ℤ) : ℚ) = 0)
    rw [hMentry i j, hz, mul_zero]
    simp [singleEntry, hpp]
  -- 子块恒等式
  have hperm : ∀ (i j : PIdx n), flattenInt n ↑i ↑j = permBlockR n ℤ i j :=
    fun i j => congrFun (congrFun (flattenInt_submatrix_eq_perm n) i) j
  have hsub : (M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))
      = (c : ℚ) • permBlockR n ℚ + (1 : ℚ) • singleEntry p (mirrorP n p) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, hMentry, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, singleEntry, permBlockR, hperm, Subtype.ext_iff,
      ]
    by_cases hq : (j : ℕ) = n - (i : ℕ)
    · by_cases hp : (i : ℕ) = (p : ℕ)
      · have hpP : i = p := Subtype.ext (Fin.ext hp)
        have hjmP : j = mirrorP n p :=
          Subtype.ext (Fin.ext (show (j : ℕ) = n - (p : ℕ) by omega))
        simp [hpP, hjmP, push_cast]
      · have hpN : i ≠ p := fun h => hp (by rw [h])
        simp [hq, hpN, push_cast]
    · by_cases hp : (i : ℕ) = (p : ℕ)
      · have hpP : i = p := Subtype.ext (Fin.ext hp)
        have hjmN : j ≠ mirrorP n p := by
          intro h
          apply hq
          have h1 : (j : ℕ) = (mirrorP n p : ℕ) := by rw [h]
          rw [mirrorP_val] at h1
          omega
        simp [hpP, hjmN, push_cast]
      · have hpN : i ≠ p := fun h => hp (by rw [h])
        simp [hq, hpN, push_cast]
  -- 子块行列式非零（核空间刚性）
  have hdet : ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1))).det ≠ 0 := by
    rw [hsub]
    refine permBlockR_add_smul_single_det_ne_zero (R := ℚ) (c₂ := (1 : ℚ)) n
      (Int.cast_ne_zero.mpr hc) ?_ p (mirrorP n p)
    intro h
    exact hc1 (by exact_mod_cast h)
  -- 下界：子块秩 = goldbachCount n
  have hrank_sub : Matrix.rank ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      = goldbachCount n := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
    exact goldbachRowSet_card_eq_goldbachCount n
  have hle : Matrix.rank ((M.map (fun z => (z : ℚ))).submatrix
      (Subtype.val : PIdx n → Fin (n + 1)) (Subtype.val : PIdx n → Fin (n + 1)))
      ≤ Matrix.rank (M.map (fun z => (z : ℚ))) :=
    Matrix.rank_submatrix_le _ (Subtype.val : PIdx n → Fin (n + 1))
      (Subtype.val : PIdx n → Fin (n + 1))
  refine le_antisymm hub ?_
  rw [← hrank_sub]
  exact hle

end GoldbachATG

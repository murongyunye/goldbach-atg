/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 多点镜像槽扰动（MultiPointPerturb）

把单点镜像槽扰动（`GridInstance` 的 `singleEntry`）推广到**多点镜像槽扰动**：
在镜像置换块 `permBlockR n` 上叠加一个多点扰动矩阵 `multiEntry T`——
每行 `x ∈ T` 的唯一扰动点落在该行的镜像槽 `mirrorP n x` 上，
扰动行集 `T` 是 `PIdx n` 的任意有限子集。核心不变量仍是镜像置换块的
**核空间刚性**：`c₁ • permBlockR + c₂ • multiEntry` 的核为零
（`c₁ ≠ 0`、`c₁ + c₂ ≠ 0`），因为逐点方程把
`x ∈ T` 逼成 `(c₁ + c₂) · v (mirrorP x) = 0`、`x ∉ T` 逼成
`c₁ · v (mirrorP x) = 0`，两种情况都给出 `v (mirrorP x) = 0`；
而 `mirrorP` 是对合、满射，故 `v = 0`。

主结果：
* `multiEntry` / `multiEntry_mulVec_apply`：多点扰动矩阵及其 `mulVec`
  逐点公式（把向量在 `mirrorP n x` 处的值搬到每个 `x ∈ T`）；
* `permBlockR_add_smul_multi_mulVec_eq_zero`：多点核空间刚性——核为零；
* `permBlockR_add_smul_multi_det_ne_zero`：行列式非零推论；
* `rank_multiPerturb_eq`：**rank 主定理**——多点扰动不改变展平的秩，
  `rank (ℚ化 (c • permBlockInt n + multiEntry T)) = goldbachCount n`。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.GridInstance

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 1. 多点扰动矩阵 -/

/-- **多点扰动矩阵**：行集 `T` 中每行的唯一扰动点落在镜像槽 `mirrorP n i`，
即 `(i, mirrorP n i)` 处为 1（`i ∈ T`），其余全为 0。 -/
def multiEntry {n : ℕ} (T : Finset (PIdx n)) {R : Type*} [Zero R] [One R] :
    Matrix (PIdx n) (PIdx n) R :=
  fun i j => if i ∈ T ∧ j = mirrorP n i then (1 : R) else 0

/-- `multiEntry` 的 `mulVec` 逐点公式：把向量在 `mirrorP n x` 处的值搬到每个
`x ∈ T`，`T` 外行输出零。 -/
theorem multiEntry_mulVec_apply {n : ℕ} (T : Finset (PIdx n)) {R : Type*} [Semiring R]
    (v : PIdx n → R) (x : PIdx n) :
    (multiEntry T *ᵥ v) x = if x ∈ T then v (mirrorP n x) else 0 := by
  classical
  show ∑ y : PIdx n, multiEntry T x y * v y = if x ∈ T then v (mirrorP n x) else 0
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem (mirrorP n x) (Finset.mem_univ _)]
    · simp [multiEntry, hx]
    · intro y _ hy
      simp [multiEntry, hx, hy]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [multiEntry]
    rw [ite_eq_right (fun h => hx h.1), zero_mul]

/-! ## 2. 多点核空间刚性 -/

/-- **多点核空间刚性**：`c₁ • permBlockR + c₂ • multiEntry T`（`c₁ ≠ 0`、
`c₁ + c₂ ≠ 0`）的核为零。逐点方程：`x ∈ T` 给出 `(c₁ + c₂) · v (mirrorP x) = 0`，
`x ∉ T` 给出 `c₁ · v (mirrorP x) = 0`——两种情况都逼出 `v (mirrorP x) = 0`；
`mirrorP` 是对合（满射），故 `v = 0`。 -/
theorem permBlockR_add_smul_multi_mulVec_eq_zero {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc12 : c₁ + c₂ ≠ 0)
    (T : Finset (PIdx n)) (v : PIdx n → R)
    (hv : (c₁ • permBlockR n R + c₂ • multiEntry T) *ᵥ v = 0) : v = 0 := by
  classical
  have hsplit : ∀ x : PIdx n,
      c₁ * v (mirrorP n x) + c₂ * (if x ∈ T then v (mirrorP n x) else 0) = 0 := by
    intro x
    have h2 := hv
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at h2
    have h3 := congrFun h2 x
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, permBlockR_mulVec,
      multiEntry_mulVec_apply] using h3
  have hgen : ∀ x : PIdx n, v (mirrorP n x) = 0 := by
    intro x
    by_cases hx : x ∈ T
    · have h0 := hsplit x
      rw [ite_eq_left hx, ← add_mul] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc12
      · exact h
    · have h0 := hsplit x
      rw [ite_eq_right hx, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc₁
      · exact h
  funext y
  have h0 := hgen (mirrorP n y)
  rw [mirrorP_involutive n y] at h0
  exact h0

/-- 行列式版本：多点核空间刚性 ⇒ 组合矩阵行列式非零。 -/
theorem permBlockR_add_smul_multi_det_ne_zero {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc12 : c₁ + c₂ ≠ 0)
    (T : Finset (PIdx n)) :
    (c₁ • permBlockR n R + c₂ • multiEntry T).det ≠ 0 := by
  intro h0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨v, hv0, hv⟩ := h0
  exact hv0 (permBlockR_add_smul_multi_mulVec_eq_zero hc₁ hc12 T v hv)

/-! ## 3. rank 主定理：多点扰动不改变展平的秩 -/

/-- **rank 主定理**：在镜像置换块上加多点扰动
`c • permBlockInt n + multiEntry T`，其 ℚ 化秩仍恰为 `goldbachCount n`——
扰动行数不影响秩。上界走行支撑（秩 ≤ 行数 = `goldbachCount n`），
下界走行列式非零（多点核空间刚性）。 -/
theorem rank_multiPerturb_eq (n : ℕ) (T : Finset (PIdx n))
    (hT : ∀ p ∈ T, ↑p ∈ goldbachRowSet n) {c : ℤ} (hc : c ≠ 0) (hc1 : c + 1 ≠ 0) :
    Matrix.rank ((c • permBlockInt n + multiEntry T (R := ℤ)).map (fun z => (z : ℚ))) =
      goldbachCount n := by
  classical
  have _hT := hT
  obtain ⟨M, hM⟩ : ∃ M : Matrix (PIdx n) (PIdx n) ℚ,
      M = (c • permBlockInt n + multiEntry T (R := ℤ)).map (fun z => (z : ℚ)) := ⟨_, rfl⟩
  rw [← hM]
  -- 上界：秩 ≤ 行数 = goldbachCount n
  have hub : Matrix.rank M ≤ goldbachCount n := by
    have h1 := Matrix.rank_le_card_of_support_subset M (Finset.univ : Finset (PIdx n))
      (fun i _ => Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_coe, goldbachRowSet_card_eq_goldbachCount] at h1
    exact h1
  -- 子块恒等式：ℚ 化后恰为 `(c:ℚ) • permBlockR n ℚ + 1 • multiEntry T`
  have hsub : M = (c : ℚ) • permBlockR n ℚ + (1 : ℚ) • multiEntry T (R := ℚ) := by
    rw [hM, one_smul]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      permBlockInt, permBlockR, multiEntry]
    by_cases hq : (j : ℕ) = n - (i : ℕ)
    · by_cases h1 : i ∈ T
      · have hj : j = mirrorP n i := Subtype.ext (Fin.ext hq)
        simp [hj, h1, push_cast]
      · simp [hq, h1, push_cast]
    · by_cases h1 : i ∈ T
      · have hjN : j ≠ mirrorP n i := by
          intro h
          exact hq (by rw [h]; exact mirrorP_val n i)
        simp [hq, h1, hjN, push_cast]
      · simp [hq, h1, push_cast]
  -- 行列式非零（多点核空间刚性）
  have hdet : M.det ≠ 0 := by
    rw [hsub]
    refine permBlockR_add_smul_multi_det_ne_zero (R := ℚ) (c₁ := (c : ℚ)) (c₂ := (1 : ℚ))
      (Int.cast_ne_zero.mpr hc) ?_ T
    intro h
    exact hc1 (by exact_mod_cast h)
  -- 下界：秩 = 行数 = goldbachCount n
  have hdown : goldbachCount n ≤ Matrix.rank M := by
    have h1 : Matrix.rank M = goldbachCount n := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
      exact goldbachRowSet_card_eq_goldbachCount n
    exact le_of_eq h1.symm
  exact le_antisymm hub hdown

end GoldbachATG

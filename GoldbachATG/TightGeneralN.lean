/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.TightBudgetLink
import GoldbachATG.RobustCutRank
import Mathlib.Tactic

namespace GoldbachATG

open scoped Classical BigOperators Matrix
noncomputable section

/-!
# Goldbach 一般 n 的非零误差紧实例（TightGeneralN）

本模块闭合研究文档「开放前沿 2」的一般 n 推广。取切分集
`T = goldbachRowSet n`，即全部 Goldbach 行；该集合在镜像 `p ↦ n - p` 下不变。

于是 `genKi n T` 在 Goldbach 行上是镜像置换矩阵，实化秩等于
`|T| = goldbachCount n`；`genZi n T` 逐项为零，实化秩为 0；
`genA n T` 恰为展平矩阵的实化，贴近平方误差为 0。

在正性前提 `0 < goldbachCount n` 下，取 `R = 0`、`K = goldbachCount n`，
得到与 `n = 4` 非零误差紧实例同形的一般 n 紧实例：
误差矩阵非零、格点秩严格小于总秩、分解式与贴近性成立，且真实秩取等。

本文件全部证明完整，不新增公理。
-/

/-- Goldbach 行集合的指标类型：满足 `p` 与 `n - p` 均为素数的 `Fin (n+1)` 元素。 -/
abbrev tight_row_idx (n : ℕ) := {p : Fin (n + 1) // p ∈ goldbachRowSet n}

/-- 镜像 `p ↦ n - p` 在 Goldbach 行指标上的自同构；对合性来自 `mirror_apply_mirror`。 -/
noncomputable def tight_mirror_equiv (n : ℕ) : tight_row_idx n ≃ tight_row_idx n where
  toFun x := ⟨mirror n x.1, mirror_mem_goldbachRowSet x.2⟩
  invFun x := ⟨mirror n x.1, mirror_mem_goldbachRowSet x.2⟩
  left_inv x := Subtype.ext (mirror_involutive n x.1)
  right_inv x := Subtype.ext (mirror_involutive n x.1)

/-- 镜像自同构是对合：连续作用两次回到原行。 -/
@[simp] theorem tight_mirror_equiv_apply_apply (n : ℕ) (x : tight_row_idx n) :
    tight_mirror_equiv n (tight_mirror_equiv n x) = x := by
  exact (tight_mirror_equiv n).left_inv x

/-- `genKi n (goldbachRowSet n)` 限制到 Goldbach 行指标上，就是镜像置换的
`0/1` 指示矩阵：在 `(x, y)` 处为 1 当且仅当 `y = mirror x`。 -/
theorem tight_genKi_rowSet_submatrix_apply (n : ℕ) (x y : tight_row_idx n) :
    (((genKi n (goldbachRowSet n)).map (fun z : ℤ => (z : ℝ))).submatrix
        (fun p : tight_row_idx n => p.1) (fun p : tight_row_idx n => p.1)) x y =
      if y = tight_mirror_equiv n x then (1 : ℝ) else 0 := by
  classical
  have hiff : (y.1 = mirror n x.1) ↔ y = tight_mirror_equiv n x := by
    constructor
    · intro hy
      exact Subtype.ext hy
    · intro hy
      rw [hy]
      rfl
  by_cases hy : y.1 = mirror n x.1
  · have hy' : y = tight_mirror_equiv n x := hiff.mp hy
    simp [Matrix.submatrix_apply, Matrix.map_apply, genKi, x.2, hy',
      tight_mirror_equiv]
  · have hy' : y ≠ tight_mirror_equiv n x := fun hh => hy (hiff.mpr hh)
    simp [Matrix.submatrix_apply, Matrix.map_apply, genKi, x.2, hy, hy']

/-- 全切分误差矩阵的实化秩恰为 `goldbachCount n`。上界由行支撑给出；
下界把 Goldbach 行块识别为镜像置换矩阵，用 `mulVec` 满射推出满秩。 -/
theorem tight_rank_genKi_rowSet (n : ℕ) :
    Matrix.rank ((genKi n (goldbachRowSet n)).map (fun z : ℤ => (z : ℝ))) = goldbachCount n := by
  classical
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (genKi n (goldbachRowSet n)).map (fun z : ℤ => (z : ℝ))
  let Kr : Matrix (tight_row_idx n) (tight_row_idx n) ℝ :=
    K.submatrix (fun p : tight_row_idx n => p.1) (fun p : tight_row_idx n => p.1)
  have hKr_apply : ∀ x y : tight_row_idx n,
      Kr x y = if y = tight_mirror_equiv n x then (1 : ℝ) else 0 := by
    intro x y
    simpa [Kr, K] using tight_genKi_rowSet_submatrix_apply n x y
  have hsurj : Function.Surjective (Matrix.mulVec Kr) := by
    intro w
    refine ⟨fun x => w (tight_mirror_equiv n x), ?_⟩
    funext x
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ y : tight_row_idx n,
        Kr x y * w (tight_mirror_equiv n y) =
          (if y = tight_mirror_equiv n x then w x else 0) := by
      intro y
      by_cases hy : y = tight_mirror_equiv n x
      · subst hy
        rw [hKr_apply x (tight_mirror_equiv n x)]
        simp [tight_mirror_equiv_apply_apply]
      · rw [hKr_apply x y]
        simp [hy]
    simp only [hterm]
    rw [Finset.sum_eq_single (tight_mirror_equiv n x)]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ (tight_mirror_equiv n x)) h
  have hrankKr : Matrix.rank Kr = Fintype.card (tight_row_idx n) := by
    exact (Matrix.mulVec_surjective_iff_rank_eq_card (M := Kr)).mp hsurj
  have hsub_le : Matrix.rank Kr ≤ Matrix.rank K := by
    simpa [Kr] using
      (Matrix.rank_submatrix_le_of_finite_width K
        (fun p : tight_row_idx n => p.1) (fun p : tight_row_idx n => p.1))
  have hle_full : Matrix.rank K ≤ (goldbachRowSet n).card := by
    refine Matrix.rank_le_card_of_support_subset K (goldbachRowSet n) ?_
    intro p hp
    rw [Function.mem_support] at hp
    by_contra hpS
    have hrow : K p = 0 := by
      funext q
      by_cases hpS' : p ∈ goldbachRowSet n
      · exact (hpS hpS').elim
      · by_cases hq : q = mirror n p <;> simp [K, Matrix.map_apply, genKi, hpS', hq]
    exact hp hrow
  have hle : Matrix.rank K ≤ goldbachCount n := by
    calc
      Matrix.rank K ≤ (goldbachRowSet n).card := hle_full
      _ = goldbachCount n := goldbachRowSet_card_eq_goldbachCount n
  have hge : goldbachCount n ≤ Matrix.rank K := by
    calc
      goldbachCount n = (goldbachRowSet n).card :=
        (goldbachRowSet_card_eq_goldbachCount n).symm
      _ = Fintype.card (tight_row_idx n) := (Fintype.card_coe (goldbachRowSet n)).symm
      _ = Matrix.rank Kr := hrankKr.symm
      _ ≤ Matrix.rank K := hsub_le
  change Matrix.rank K = goldbachCount n
  exact le_antisymm hle hge

/-- 全切分格点矩阵 `genZi n (goldbachRowSet n)` 逐项为零：
Goldbach 行上 `flattenInt` 与 `genKi` 相消，非 Goldbach 行上两者皆零。 -/
theorem tight_genZi_rowSet_zero (n : ℕ) : genZi n (goldbachRowSet n) = 0 := by
  classical
  have hflat_prime : ∀ {p : Fin (n + 1)}, p ∈ goldbachRowSet n → ∀ j : Fin (n + 1),
      flattenInt n p j = if j = mirror n p then (1 : ℤ) else 0 := by
    intro p hp j
    have hp' : Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ)) := by
      simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    have hfl := goldbachFlatten_apply_prime hp'.1 hp'.2 j
    by_cases hj : (j : ℕ) = n - (p : ℕ)
    · have hj' : j = mirror n p := by
        apply Fin.ext
        rw [mirror_val]
        exact hj
      have hfl1 : goldbachFlatten n p j = 1 := by
        rw [hfl]
        simp [hj]
      unfold flattenInt
      rw [hfl1, hj']
      simp
    · have hj' : j ≠ mirror n p := by
        intro h
        apply hj
        rw [h]
        exact mirror_val n p
      have hfl0 : goldbachFlatten n p j ≠ 1 := by
        rw [hfl]
        simp [hj]
      simp [flattenInt, hfl0, hj']
  have hflat_zero : ∀ {p : Fin (n + 1)}, p ∉ goldbachRowSet n → ∀ j : Fin (n + 1),
      flattenInt n p j = 0 := by
    intro p hp j
    have hnot : ¬ (Nat.Prime (p : ℕ) ∧ Nat.Prime (n - (p : ℕ))) := by
      simpa only [goldbachRowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    have hrow : (goldbachFlatten n).row p = 0 :=
      (goldbachFlatten_row_eq_zero_iff p).mpr hnot
    have hfl0 : goldbachFlatten n p j = 0 := by
      simpa using congrFun hrow j
    simp [flattenInt, hfl0]
  have hki_eq : ∀ {p : Fin (n + 1)}, p ∈ goldbachRowSet n → ∀ j : Fin (n + 1),
      genKi n (goldbachRowSet n) p j = if j = mirror n p then (1 : ℤ) else 0 := by
    intro p hp j
    unfold genKi
    by_cases hj : j = mirror n p <;> simp [hp, hj]
  have hki_zero : ∀ {p : Fin (n + 1)}, p ∉ goldbachRowSet n → ∀ j : Fin (n + 1),
      genKi n (goldbachRowSet n) p j = 0 := by
    intro p hp j
    simp [genKi, hp]
  ext p q
  by_cases hp : p ∈ goldbachRowSet n
  · unfold genZi
    rw [hflat_prime hp q, hki_eq hp q]
    by_cases hq : q = mirror n p <;> simp [hq]
  · unfold genZi
    rw [hflat_zero hp q, hki_zero hp q]
    norm_num

/-- **一般 n 的非零误差紧实例**：若 `0 < goldbachCount n`，取
`T = goldbachRowSet n`、`R = 0`、`K = goldbachCount n`，则误差矩阵非零，
格点秩严格小于总秩，分解式与平方贴近性成立，且真实秩取等
`goldbachCount n = R + K`。 -/
theorem tight_instance_of_goldbachCount_pos (n : ℕ) (hg : 0 < goldbachCount n) :
    ∃ (Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (R K : ℕ),
      Ki ≠ 0 ∧ R < goldbachCount n ∧
      (∀ i j, A i j = (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
        ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ)) ∧
      (∑ p, ∑ q, (A p q - goldbachFlatten n p q) ^ 2 < 1) ∧
      Matrix.rank (Zi.map (fun z : ℤ => (z : ℝ))) = R ∧
      Matrix.rank (Ki.map (fun z : ℤ => (z : ℝ))) = K ∧
      goldbachCount n = R + K := by
  classical
  let T : Finset (Fin (n + 1)) := goldbachRowSet n
  have hTcard : T.card = goldbachCount n := by
    simpa [T] using goldbachRowSet_card_eq_goldbachCount n
  have hZzero : genZi n T = 0 := by
    simpa [T] using tight_genZi_rowSet_zero n
  have hZrank : Matrix.rank ((genZi n T).map (fun z : ℤ => (z : ℝ))) = 0 := by
    rw [hZzero]
    simp
  have hKrank0 : Matrix.rank ((genKi n T).map (fun z : ℤ => (z : ℝ))) = goldbachCount n := by
    simpa [T] using tight_rank_genKi_rowSet n
  have hcardpos : 0 < T.card := by
    rw [hTcard]
    exact hg
  obtain ⟨p, hpT⟩ := Finset.card_pos.mp hcardpos
  have hKne : genKi n T ≠ 0 := by
    intro hzero
    have he1 : genKi n T p (mirror n p) = (1 : ℤ) := by
      simp [genKi, hpT]
    have he0 : genKi n T p (mirror n p) = 0 := by
      rw [hzero]
      simp
    rw [he1] at he0
    norm_num at he0
  have hdecomp :
      ∀ i j : Fin (n + 1),
        genA n T i j =
          ((genZi n T i j : ℤ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ) +
            ((2 ^ 0 : ℕ) : ℝ) * ((genKi n T i j : ℤ) : ℝ) := by
    intro i j
    simp only [genA, Matrix.map_apply, genZi, genKi]
    push_cast
    ring
  have hclose :
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        (genA n T p q - goldbachFlatten n p q) ^ 2 < 1 := by
    have hzero : ∀ p q : Fin (n + 1), genA n T p q - goldbachFlatten n p q = 0 := by
      intro p q
      simp only [genA, Matrix.map_apply, flattenInt_cast]
      ring
    simp [hzero]
  refine ⟨genZi n T, genKi n T, genA n T, 0, goldbachCount n,
    hKne, ?_, hdecomp, hclose, hZrank, hKrank0, ?_⟩
  · simpa using hg
  · omega

end
end GoldbachATG

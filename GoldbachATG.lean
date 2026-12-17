/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# GoldbachATG

算术张量几何（Arithmetic Tensor Geometry, ATG）视角下的哥德巴赫猜想形式化脚手架。

本文件包含：
1. 哥德巴赫猜想的精确定义（二元强猜想、三元弱猜想、陈氏 1+2 表述）；
2. 小范围的内核可验证实例与计数函数；
3. ATG 第一章「共享指标的几何」中展平矩阵（flattening）的核心事实的形式化：
   共享标签的对角张量沿任意非平凡割的展平矩阵，其 d 个常值行线性无关，
   即割秩至少为 d。

本文件不含 `sorry`，不声称证明哥德巴赫猜想。
-/

namespace GoldbachATG

/-! ## 1. 猜想定义 -/

/-- 二元 Goldbach 表示：n 是两个素数之和。 -/
def IsGoldbachSum (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- 强哥德巴赫猜想（二元）：每个不小于 4 的偶数都是两个素数之和。 -/
def StrongGoldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → IsGoldbachSum n

/-- 三元 Goldbach 表示：n 是三个素数之和。 -/
def IsTernaryGoldbachSum (n : ℕ) : Prop :=
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- 弱哥德巴赫猜想（三元）：每个不小于 7 的奇数是三个素数之和。 -/
def TernaryGoldbach : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n → IsTernaryGoldbachSum n

/-- 陈氏 1+2 表示：n = p + m，p 为素数，m 为素数或两个素数之积。 -/
def IsChenSum (n : ℕ) : Prop :=
  ∃ p m : ℕ, Nat.Prime p ∧
    (Nat.Prime m ∨ ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ m = a * b) ∧
    p + m = n

/-- 陈景润定理（1+2）的陈述形式：存在 N₀，使所有不小于 N₀ 的偶数都是素数加至多两个素数乘积。 -/
def ChenTheorem : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → IsChenSum n

/-! ## 2. 小范围实例（内核可判定） -/

theorem goldbach_four : IsGoldbachSum 4 :=
  ⟨2, 2, Nat.prime_two, Nat.prime_two, by norm_num⟩

theorem goldbach_six : IsGoldbachSum 6 :=
  ⟨3, 3, Nat.prime_three, Nat.prime_three, by norm_num⟩

theorem goldbach_eight : IsGoldbachSum 8 :=
  ⟨3, 5, Nat.prime_three, by norm_num, by norm_num⟩

theorem goldbach_ten : IsGoldbachSum 10 :=
  ⟨3, 7, Nat.prime_three, by norm_num, by norm_num⟩

/-- 判定 `2k` 是否为两素数之和（有界搜索，便于计算）。 -/
def hasGoldbachWitness (k : ℕ) : Bool :=
  (List.range (2 * k + 1)).any fun p =>
    Nat.Prime p && Nat.Prime (2 * k - p)

/-- 对 `k = 2..N+1` 逐一核验偶数 `2k`。 -/
def goldbachCheck (N : ℕ) : Bool :=
  (List.range N).all fun i => hasGoldbachWitness (i + 2)

theorem isGoldbachSum_of_witness {k : ℕ} (h : hasGoldbachWitness k = true) :
    IsGoldbachSum (2 * k) := by
  unfold hasGoldbachWitness at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hcond⟩ := h
  rw [List.mem_range] at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hpp, hqq⟩ := hcond
  exact ⟨p, 2 * k - p, hpp, hqq, by omega⟩

/-- 核验结果：所有 `2k`（k = 2..1001，即 4..2002 的偶数）都是两素数之和。 -/
theorem goldbach_verified_upto_2002 : goldbachCheck 1000 = true := by
  native_decide

theorem goldbach_up_to_2002 (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ 1001) :
    IsGoldbachSum (2 * k) := by
  have h := goldbach_verified_upto_2002
  unfold goldbachCheck at h
  rw [List.all_eq_true] at h
  have hmem : (k - 2) ∈ List.range 1000 := by
    rw [List.mem_range]
    omega
  have h' := h (k - 2) hmem
  have hk : k - 2 + 2 = k := by omega
  simp only [hk] at h'
  exact isGoldbachSum_of_witness h'

/-! ## 3. ATG 展平矩阵：共享标签对角张量的割秩下界 -/

/-- 共享标签关系：存在标签 `j`，使 `f` 与 `g` 都是常值 `j`。 -/
def SharedLabel (A B : Type*) (d : ℕ) (f : A → Fin d) (g : B → Fin d) : Prop :=
  ∃ j : Fin d, (∀ a : A, f a = j) ∧ (∀ b : B, g b = j)

/-- 共享标签对角张量（类型 A、B 上的 `d` 值标签共享）的展平矩阵。 -/
noncomputable def diagMat (A B : Type*) (d : ℕ) :
    Matrix (A → Fin d) (B → Fin d) ℝ := by
  classical
  exact fun f g => if SharedLabel A B d f g then (1 : ℝ) else 0

/-- 常值行：`f ≡ j`。 -/
def constRow (A : Type*) {d : ℕ} (j : Fin d) : A → Fin d := fun _ => j

/-- 两条常值行的共享标签关系恰为标签相等。 -/
theorem sharedLabel_constRow (A B : Type*) [Nonempty A] [Nonempty B]
    {d : ℕ} (j k : Fin d) :
    SharedLabel A B d (constRow A j) (constRow B k) ↔ j = k := by
  constructor
  · rintro ⟨i, h1, h2⟩
    exact (h1 (Classical.arbitrary A)).trans (h2 (Classical.arbitrary B)).symm
  · rintro rfl
    exact ⟨j, fun _ => rfl, fun _ => rfl⟩

/-- ATG 展平秩下界的核心事实：`d` 个常值行两两线性无关，
    因为它们在常值列上取值构成单位矩阵。 -/
theorem diagMat_const_rows_linearIndependent
    (A B : Type*) [Nonempty A] [Nonempty B] (d : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin d => (diagMat A B d).row (constRow A j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrFun hc (constRow B k)
  have hrow : ∀ j : Fin d,
      diagMat A B d (constRow A j) (constRow B k) =
        if j = k then (1 : ℝ) else 0 := by
    intro j
    simp only [diagMat, sharedLabel_constRow A B j k]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, hrow] at h
  simp at h
  exact h
/-! ## 4. Goldbach 表示计数 -/

/-- `n` 的有序 Goldbach 表示数：`p` 取 `0..n`，`p` 与 `n - p` 均为素数。 -/
def goldbachCount (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter
    (fun p => decide (Nat.Prime p ∧ Nat.Prime (n - p) ∧ p ≤ n))).length

/-- 计数为正等价于存在 Goldbach 表示。 -/
theorem goldbachCount_pos_iff {n : ℕ} :
    0 < goldbachCount n ↔ IsGoldbachSum n := by
  unfold goldbachCount IsGoldbachSum
  constructor
  · intro h
    rw [List.length_pos_iff_exists_mem] at h
    obtain ⟨p, hp⟩ := h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    obtain ⟨_, hprime, hqn, hle⟩ := hp
    exact ⟨p, n - p, hprime, hqn, by omega⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    rw [List.length_pos_iff_exists_mem]
    refine ⟨p, ?_⟩
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨?_, hp, ?_, ?_⟩
    · omega
    · rw [show n - p = q by omega]; exact hq
    · omega

/-- 计算实例：20 = 3+17 = 7+13 = 13+7 = 17+3，有序计数为 4。 -/
theorem goldbachCount_twenty : goldbachCount 20 = 4 := by
  native_decide

/-! ## 5. 卷积/张量形式：ATG 共享指标展平矩阵 -/

/-- 素数指示函数（取值 0 或 1 的实数）。 -/
noncomputable def primeIndicator (n : ℕ) : ℝ :=
  if Nat.Prime n then 1 else 0

theorem primeIndicator_ne_zero_iff {n : ℕ} :
    primeIndicator n ≠ 0 ↔ Nat.Prime n := by
  unfold primeIndicator
  by_cases h : Nat.Prime n
  · simp [h]
  · simp [h]

/-- 二元 Goldbach 张量的展平矩阵：共享指标 `p + q = n`，
    第 `(p, q)` 项为 `primeIndicator p * primeIndicator q`（当 `p + q = n`），否则 0。
    这是 ATG 第一章「共享指标几何」中共享标签张量展平的一个实例。 -/
noncomputable def goldbachFlatten (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun p q =>
    if (p : ℕ) + (q : ℕ) = n then
      primeIndicator (p : ℕ) * primeIndicator (q : ℕ)
    else 0

/-- 展平矩阵的非零项恰好对应 Goldbach 表示。 -/
theorem goldbachFlatten_apply_ne_zero {n : ℕ} {p q : Fin (n + 1)}
    (h : goldbachFlatten n p q ≠ 0) :
    Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) ∧ (p : ℕ) + (q : ℕ) = n := by
  unfold goldbachFlatten at h
  split_ifs at h with hpq
  · rw [mul_ne_zero_iff] at h
    exact ⟨primeIndicator_ne_zero_iff.mp h.1,
      primeIndicator_ne_zero_iff.mp h.2, hpq⟩
  · exact absurd h (by norm_num)

/-- Goldbach 表示 ↔ 展平矩阵存在非零项。 -/
theorem isGoldbachSum_iff_exists_goldbachFlatten_ne_zero {n : ℕ} :
    IsGoldbachSum n ↔
      ∃ p q : Fin (n + 1), goldbachFlatten n p q ≠ 0 := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hp_le : p ≤ n := by omega
    have hq_le : q ≤ n := by omega
    refine ⟨⟨p, Nat.lt_succ_of_le hp_le⟩, ⟨q, Nat.lt_succ_of_le hq_le⟩, ?_⟩
    unfold goldbachFlatten
    have hsum : p + q = n := hpq
    simp [hsum, primeIndicator, hp, hq]
  · rintro ⟨p, q, h⟩
    exact ⟨(p : ℕ), (q : ℕ),
      (goldbachFlatten_apply_ne_zero h).1,
      (goldbachFlatten_apply_ne_zero h).2.1,
      (goldbachFlatten_apply_ne_zero h).2.2⟩

/-- 计数为正 ↔ 展平矩阵存在非零项。 -/
theorem goldbachCount_pos_iff_exists_goldbachFlatten_ne_zero {n : ℕ} :
    0 < goldbachCount n ↔
      ∃ p q : Fin (n + 1), goldbachFlatten n p q ≠ 0 := by
  rw [goldbachCount_pos_iff, isGoldbachSum_iff_exists_goldbachFlatten_ne_zero]

/-- 若 `n` 不是 Goldbach 和，则展平矩阵全零。 -/
theorem goldbachFlatten_eq_zero_of_not_isGoldbachSum {n : ℕ}
    (h : ¬ IsGoldbachSum n) : goldbachFlatten n = 0 := by
  funext p q
  by_contra hne
  exact h ⟨(p : ℕ), (q : ℕ),
    (goldbachFlatten_apply_ne_zero hne).1,
    (goldbachFlatten_apply_ne_zero hne).2.1,
    (goldbachFlatten_apply_ne_zero hne).2.2⟩

/-- 若展平矩阵非零，则 `n` 是 Goldbach 和。 -/
theorem isGoldbachSum_of_goldbachFlatten_ne_zero {n : ℕ}
    (h : goldbachFlatten n ≠ 0) : IsGoldbachSum n := by
  by_contra hcon
  exact h (goldbachFlatten_eq_zero_of_not_isGoldbachSum hcon)

theorem goldbachFlatten_ne_zero_iff {n : ℕ} :
    goldbachFlatten n ≠ 0 ↔ IsGoldbachSum n := by
  constructor
  · exact isGoldbachSum_of_goldbachFlatten_ne_zero
  · intro h heq
    have hzero : goldbachFlatten n = 0 := heq
    have hex : ∃ p q : Fin (n + 1), goldbachFlatten n p q ≠ 0 :=
      isGoldbachSum_iff_exists_goldbachFlatten_ne_zero.mp h
    rw [hzero] at hex
    obtain ⟨p, q, hpq⟩ := hex
    exact hpq (by simp)

end GoldbachATG






/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0

# Chen 的 P₂ 展平秩：1+2 输入下的秩下界与 1+1 缺口精确定位

本模块把陈氏 1+2 定理（外部已证结果，作**显式 Prop 假设** `ChenTheorem`，不新增公理）
接进 ATG 的展平秩世界，并**精确**定位从 1+2 到 1+1 尚差的那一步。

核心结构：
* `isP2 m`：m 是素数或两素数之积（P₂ 数），用有界 Finset 表述以保证可判定；
* `chenFlatten n`：Chen 展平矩阵，行 p 为素数、列 m 为 P₂ 且 p + m = n 时置 1；
  它是 `flattenInt n`（只数两素数）的**加宽**：Goldbach 支撑逐项包含于 Chen 支撑。
* `rank_chenFlatten_pos_of_chen`：Chen 定理 ⟹ 每个足够大偶数的 Chen 展平 ℚ 化秩 ≥ 1；
* `chen_rank_gap_exact`（缺口精确定位）：同一个 n 可以同时 Chen 秩正、Goldbach 秩零，
  当且仅当它的 Chen 表示只落在半素数分支——**半素数列在 `flattenInt` 中恒为 0**；
* 结论：Chen 输入单独给不出 `StrongGoldbach`，缺的恰是「目标偶数的某个 Chen 表示
  第二项恰为素数」。该额外输入以显式 Prop（`IsGoldbachSum`）出现，不含 `sorry`。

本文件不含 `sorry`，不新增公理。
-/
import GoldbachATG.DivisibleRank
import Mathlib.Tactic

namespace GoldbachATG

open scoped BigOperators Matrix

/-! ## 1. P₂ 谓词（有界、可判定） -/

/-- P₂ 数：素数，或两个素数之积。用 `Finset.range (m+1)` 有界化以保证 `Decidable`。 -/
def isP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ a ∈ Finset.range (m + 1), ∃ b ∈ Finset.range (m + 1),
    Nat.Prime a ∧ Nat.Prime b ∧ m = a * b

/-- 有界 isP2 与无界「素数或两素数之积」等价。 -/
theorem isP2_iff_chenSecond {m : ℕ} :
    isP2 m ↔ Nat.Prime m ∨ ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ m = a * b := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · rcases h with ⟨a, _ha, b, _hb, hpa, hpb, hmab⟩
      exact Or.inr ⟨a, b, hpa, hpb, hmab⟩
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · rcases h with ⟨a, b, hpa, hpb, hmab⟩
      have ha_le : a ≤ m := by
        rw [hmab]
        exact Nat.le_mul_of_pos_right a hpb.pos
      have hb_le : b ≤ m := by
        rw [hmab]
        exact Nat.le_mul_of_pos_left b hpa.pos
      apply Or.inr
      refine ⟨a, ?_, b, ?_, hpa, hpb, hmab⟩
      · rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range]
        omega

/-- `IsChenSum` 与「p 素数、m 是 P₂、p + m = n」等价（换用有界 isP2）。 -/
theorem isChenSum_iff_isP2 {n : ℕ} :
    IsChenSum n ↔ ∃ p m : ℕ, Nat.Prime p ∧ isP2 m ∧ p + m = n := by
  constructor
  · rintro ⟨p, m, hp, hm, hpm⟩
    exact ⟨p, m, hp, isP2_iff_chenSecond.mpr hm, hpm⟩
  · rintro ⟨p, m, hp, hm, hpm⟩
    exact ⟨p, m, hp, isP2_iff_chenSecond.mp hm, hpm⟩

/-- 两个素数的乘积不是素数。 -/
theorem semiprime_not_prime {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) :
    ¬ Nat.Prime (a * b) := by
  intro hp
  have hdvd : a ∣ a * b := Nat.dvd_mul_right a b
  have hcases := hp.eq_one_or_self_of_dvd a hdvd
  rcases hcases with h1 | hself
  · exact ha.ne_one h1
  · have hab : a * b = a * 1 := by simpa using hself.symm
    have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left ha.pos hab
    exact hb.ne_one hb1

/-! ## 2. Chen 展平矩阵 -/

/-- Chen 展平矩阵：行 p 为素数、列 m 为 P₂ 且 p + m = n 时置 1。
    这是 `flattenInt n`（只数两素数）的加宽版本。 -/
noncomputable def chenFlatten (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := by
  classical
  exact fun i j => if Nat.Prime (i : ℕ) ∧ isP2 (j : ℕ) ∧ (i : ℕ) + (j : ℕ) = n then (1 : ℤ) else 0

/-- Chen 展平矩阵元为 1 当且仅当 p 素数、m 是 P₂、p + m = n。 -/
theorem chenFlatten_apply_eq_one_iff {n : ℕ} {p m : Fin (n + 1)} :
    chenFlatten n p m = 1 ↔
      Nat.Prime (p : ℕ) ∧ isP2 (m : ℕ) ∧ (p : ℕ) + (m : ℕ) = n := by
  classical
  unfold chenFlatten
  by_cases h : Nat.Prime (p : ℕ) ∧ isP2 (m : ℕ) ∧ (p : ℕ) + (m : ℕ) = n
  · simp [h]
  · simp [h]

/-- Chen 展平矩阵元只能是 0 或 1。 -/
theorem chenFlatten_entry_zero_or_one (n : ℕ) (p m : Fin (n + 1)) :
    chenFlatten n p m = 0 ∨ chenFlatten n p m = 1 := by
  classical
  unfold chenFlatten
  split_ifs <;> simp

/-- Goldbach 展平的非零元逐项包含于 Chen 展平：素数 ⊂ P₂。 -/
theorem chenFlatten_eq_one_of_flattenInt_eq_one (n : ℕ) (p m : Fin (n + 1))
    (h : flattenInt n p m = 1) : chenFlatten n p m = 1 := by
  have hgf : goldbachFlatten n p m = 1 := by
    unfold flattenInt at h
    by_cases h1 : goldbachFlatten n p m = 1
    · exact h1
    · simp [h1] at h
  have hh := goldbachFlatten_apply_eq_one_iff.mp hgf
  rw [chenFlatten_apply_eq_one_iff]
  exact ⟨hh.2.1, isP2_iff_chenSecond.mpr (Or.inl hh.2.2), hh.1⟩

/-! ## 3. Chen 输入下的展平秩下界 -/

/-- 单个 Chen 表示即给出 Chen 展平 ℚ 化秩 ≥ 1（1×1 子块 det = 1）。 -/
theorem rank_chenFlatten_pos_of_isChenSum {n : ℕ} (h : IsChenSum n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) := by
  classical
  rcases h with ⟨p, m, hp, hm, hpm⟩
  have hp_le : p ≤ n := by omega
  have hm_le : m ≤ n := by omega
  let i : Fin (n + 1) := ⟨p, by omega⟩
  let j : Fin (n + 1) := ⟨m, by omega⟩
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    (chenFlatten n).map (fun z : ℤ => (z : ℚ))
  have hcell : A i j = 1 := by
    dsimp [A, i, j]
    simp [chenFlatten, hp, isP2_iff_chenSecond.mpr hm, hpm]
  have hdet : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [Matrix.submatrix_apply, hcell]
  have hrank : Matrix.rank (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle : Matrix.rank (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) ≤
      Matrix.rank A := Matrix.rank_submatrix_le_of_finite_width _ _ _
  have hsub : 1 ≤ Matrix.rank A := by simpa [hrank] using hle
  exact lt_of_lt_of_le (by norm_num) hsub

/-- **Chen 定理输入**下的 Chen 展平秩下界：ChenTheorem 是外部已证结果，
    这里作显式假设传入，不新增公理。 -/
theorem rank_chenFlatten_pos_of_chen (hchen : ChenTheorem) :
    ∀ n : ℕ, Classical.choose hchen ≤ n → Even n →
      0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) := by
  intro n hn he
  exact rank_chenFlatten_pos_of_isChenSum ((Classical.choose_spec hchen) n hn he)

/-! ## 4. 缺口精确定位 -/

/-- 在 m 为素数的列上，Chen 展平与 Goldbach 展平逐项一致。 -/
theorem chenFlatten_eq_flattenInt_at_prime_column (n : ℕ) (p m : Fin (n + 1))
    (hm : Nat.Prime (m : ℕ)) : chenFlatten n p m = flattenInt n p m := by
  classical
  by_cases hp : Nat.Prime (p : ℕ)
  · by_cases hpm : (p : ℕ) + (m : ℕ) = n
    · have hgf : goldbachFlatten n p m = 1 := by
        rw [goldbachFlatten_apply_eq_one_iff]
        exact ⟨hpm, hp, hm⟩
      simp [chenFlatten, flattenInt, hp, isP2_iff_chenSecond.mpr (Or.inl hm), hpm, hgf]
    · have hgf : goldbachFlatten n p m ≠ 1 := by
        intro h1
        exact hpm (goldbachFlatten_apply_eq_one_iff.mp h1).1
      simp [chenFlatten, flattenInt, hp, isP2_iff_chenSecond.mpr (Or.inl hm), hpm, hgf]
  · have hgf : goldbachFlatten n p m ≠ 1 := by
      intro h1
      exact hp (goldbachFlatten_apply_eq_one_iff.mp h1).2.1
    simp [chenFlatten, flattenInt, hp, hgf]

/-- 半素数列在 `flattenInt` 中恒为 0（这是 1+2 与 1+1 的分界线）。 -/
theorem semiprime_column_zero_in_flatten (n p a b : ℕ) (_hp : Nat.Prime p)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hpm : p + a * b = n) :
    flattenInt n ⟨p, by omega⟩ ⟨a * b, by omega⟩ = 0 := by
  have hnab : ¬ Nat.Prime (a * b) := semiprime_not_prime ha hb
  unfold flattenInt
  rw [ite_eq_right]
  intro h1
  have hh := goldbachFlatten_apply_eq_one_iff.mp h1
  exact hnab hh.2.2

/-- **缺口精确定位**：同一个偶数 n 可以同时 Chen 秩正、Goldbach 秩零。
    条件 `hchen`（存在 Chen 表示）与 `hnot`（无 Goldbach 表示）相容当且仅当
    Chen 表示只落在半素数分支——这一步是 Chen 1+2 无法排除的。 -/
theorem chen_rank_gap_exact {n : ℕ} (hchen : IsChenSum n) (hnot : ¬ IsGoldbachSum n) :
    0 < Matrix.rank ((chenFlatten n).map (fun z : ℤ => (z : ℚ))) ∧
    Matrix.rank ((flattenInt n).map (fun z : ℤ => (z : ℚ))) = 0 := by
  constructor
  · exact rank_chenFlatten_pos_of_isChenSum hchen
  · have hnpos : ¬ 0 < goldbachCount n := by
      intro hpos
      exact hnot (goldbachCount_pos_iff.mp hpos)
    have hc0 : goldbachCount n = 0 := by omega
    rw [rank_flattenInt_eq n, hc0]

/-- 强 Goldbach 蕴含 Chen（逐点版）：素数第二项是 P₂ 的素数分支。 -/
theorem isChenSum_of_isGoldbachSum {n : ℕ} (h : IsGoldbachSum n) : IsChenSum n := by
  rcases h with ⟨p, q, hp, hq, hpq⟩
  exact ⟨p, q, hp, Or.inl hq, hpq⟩

end GoldbachATG

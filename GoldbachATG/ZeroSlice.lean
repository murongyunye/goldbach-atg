/-
Copyright (c) 2026 MathAgent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Goldbach 格点分解相图的 R = 0 切面（ZeroSlice）

格点分解相图三分支——纯格（`Ki = 0`）、模 `2^q` 同余（`ModRigidity`）、
贴近（`GranularRigidity`，平方 Frobenius 距离和 < 1）——在 **R = 0 切面**
（零秩格点部 `rank Zi ≤ 0`，即 `Zi = 0`）上全部失覆盖：只要粗格指数
`q ≥ 1`，三个分支的前提两两不可满足。本模块给出这一禁区的精确刻画：

* `zero_slice_rank_zero`：R = 0 的格点化——ℚ 化秩 ≤ 0 的 ℤ 矩阵必为零矩阵；
* `flattenInt_prime_mirror_one` / `goldbachFlatten_prime_mirror_one`：
  素行 `p` 的镜像列 `(p, n − p)` 上展平取值 1——R = 0 切面上唯一不可回避的
  「刚性种子」（素行子块是镜像置换块，镜像列正是置换的不动匹配点）；
* `zero_slice_close_absurd`（主定理）：`Zi = 0` ∧ 分解 `L = Zi/2^b + 2^q·Ki`
  ∧ `q ≥ 1` ∧ 贴近 ⇒ False。证明链：`Zi = 0` 使分解退化为 `L = 2^q·Ki`
  （ℤ 恒等式由 `Int.cast_injective` 从 ℝ 层分解式逐项读出）⇒ 吸附引理
  `flattenInt_eq_of_close` 把 `2^q·Ki` 钉死为 `flattenInt n` ⇒ 素行对
  `(p, n−p)` 处 `2^q·Ki = 1` ⇒ `2^q ∣ 1` ⇒ `q = 0`，与 `0 < q` 矛盾；
* `zero_slice_not_modCongr`：同一组前提下，`L` 与展平在素行子块上必不同余
  （`L = 2^q·Ki ≡ 0` 而 `flattenInt` 在 `(p, n−p)` 处为 1）——
  `goldbachCount_le_grid_rank_of_modCongr` 的同余前提在 R = 0 切面上恒假；
* `zero_slice_pure_grid_close_absurd`：纯格分支（`Zi = 0` 且 `Ki = 0`）⇒
  `L = 0`，而展平在素对处为 1，单项平方距离已达 1——贴近前提恒假；
* `zero_slice_partition_gap`（综合）：`rank Zi ≤ 0` 且 `q ≥ 1` 时，三分支
  前提的析取整体为假——R = 0 切面是相图三分支的共同禁区；`b` 在
  `Zi = 0` 时不进入任何分支判据（`0/2^b = 0`），禁区形状与 `b` 无关；
* `zero_slice_q_zero_reachable`（对偶正结果）：`q = 0` 时 R = 0 完全可达
  （`Zi = 0`、`Ki = flattenInt n`、`L = flattenInt n`：分解恒等式成立、
  ℚ 化秩恰为 0、贴近距离为 0）——禁区恰由 `q ≥ 1` 引起。

假设组一致性：否定型定理需要素行集合非空（`(goldbachRowSet n).Nonempty`，
即 `n` 有 Goldbach 素对；`n = 5` 的实例如 `goldbachRowSet_five`）。素行
集合为空时展平为零矩阵，R = 0 切面上贴近分支确有实例，故该前提必要。

本文件全部证明完整，不新增公理。
-/

import GoldbachATG.OpenRegion
import GoldbachATG.PhaseMap
import Mathlib.Tactic

namespace GoldbachATG

open scoped Classical BigOperators Matrix

/-! ## 0. 基本引理：素对种子与零秩格点化 -/

/-- **素对种子（ℤ 展平）**：素行 `p` 的镜像列上 `flattenInt n` 取值 1。 -/
theorem flattenInt_prime_mirror_one (n : ℕ) (p : PIdx n) :
    flattenInt n (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) = (1 : ℤ) := by
  have h1 := congrFun (congrFun (flattenInt_submatrix_eq_perm n) p)
    (⟨mirror n ↑p, mirror_mem_goldbachRowSet p.property⟩ : PIdx n)
  simpa [permBlockInt, mirror_val] using h1

/-- **素对种子（ℝ 展平）**：素行 `p` 的镜像列上 `goldbachFlatten n` 取值 1。 -/
theorem goldbachFlatten_prime_mirror_one (n : ℕ) (p : PIdx n) :
    goldbachFlatten n (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) = (1 : ℝ) := by
  rw [← flattenInt_cast n (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))),
    flattenInt_prime_mirror_one]
  simp

/-- **零秩格点化**：ℚ 化秩 ≤ 0 的 ℤ 矩阵必为零矩阵。一个非零矩阵元给出
1×1 子矩阵的非零行列式，从而秩 ≥ 1。 -/
theorem zero_slice_rank_zero {n : ℕ} (Zi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hr : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ 0) : Zi = 0 := by
  classical
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin (n + 1), Zi i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun i => funext fun j => hcon i j)
  have hdet : ((Zi.map (fun z => (z : ℚ))).submatrix
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa using hij
  have hrank1 : Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) = 1 := by
    rw [Matrix.rank_of_det_ne_zero hdet]
    simp
  have hle : Matrix.rank ((Zi.map (fun z => (z : ℚ))).submatrix
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))
      ≤ Matrix.rank (Zi.map (fun z => (z : ℚ))) :=
    Matrix.rank_submatrix_le _ _ _
  omega

/-! ## 1. 主定理：R = 0 切面禁贴近 -/

/-- **R = 0 切面禁贴近（主定理）**：零秩格点部 `Zi = 0`、格点分解
`L = Zi/2^b + 2^q·Ki`、粗格指数 `q ≥ 1` 时，`L` 与展平的平方 Frobenius
距离不可能小于 1——贴近分支在 R = 0 切面上整体为空。 -/
theorem zero_slice_close_absurd (n : ℕ) {b q : ℕ} (hq : 0 < q)
    (hp : (goldbachRowSet n).Nonempty)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hzero : Zi = 0)
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1) :
    False := by
  classical
  -- ℤ 层：Zi = 0 时分解退化为 L = 2^q · Ki
  have hLint : ∀ i j : Fin (n + 1), L i j = ((2 ^ q : ℕ) : ℤ) * Ki i j := by
    intro i j
    refine Int.cast_injective (α := ℝ) ?_
    rw [hA i j, hzero]
    simp
  have hL : L = ((2 ^ q : ℕ) : ℤ) • Ki := by
    funext i j
    simp [hLint i j]
  -- 吸附：2^q · Ki = flattenInt n
  have hId : ((2 ^ q : ℕ) : ℤ) • Ki = flattenInt n :=
    flattenInt_eq_of_close n _ (by rw [← hL]; exact hclose)
  -- 素行对处 2^q · Ki = 1，迫使 q = 0
  obtain ⟨p, hpP⟩ := hp
  have hmul : ((2 ^ q : ℕ) : ℤ) * Ki (p : Fin (n + 1))
      (mirror n (p : Fin (n + 1))) = 1 := by
    have h1 := congrFun (congrFun hId (p : Fin (n + 1))) (mirror n (p : Fin (n + 1)))
    rw [Matrix.smul_apply, smul_eq_mul,
      flattenInt_prime_mirror_one n ⟨p, hpP⟩] at h1
    exact h1
  have h2q : (1 : ℤ) < ((2 ^ q : ℕ) : ℤ) := by
    exact_mod_cast Nat.one_lt_pow (by omega) (by omega)
  have hc0 : (0 : ℤ) < ((2 ^ q : ℕ) : ℤ) := by omega
  rcases Int.lt_trichotomy (Ki (p : Fin (n + 1)) (mirror n (p : Fin (n + 1)))) 0
    with hk | hk | hk
  · have hneg : ((2 ^ q : ℕ) : ℤ) * Ki (p : Fin (n + 1))
        (mirror n (p : Fin (n + 1))) < 0 :=
      mul_neg_of_pos_of_neg hc0 hk
    linarith
  · rw [hk, mul_zero] at hmul
    omega
  · have hk1 : (1 : ℤ) ≤ Ki (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) := by omega
    have hge : ((2 ^ q : ℕ) : ℤ) * 1 ≤ ((2 ^ q : ℕ) : ℤ)
        * Ki (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) :=
      mul_le_mul_of_nonneg_left hk1 (le_of_lt hc0)
    rw [mul_one] at hge
    linarith

/-! ## 2. R = 0 切面必不同余 -/

/-- **R = 0 切面必不同余**：`Zi = 0`、`q ≥ 1` 时，`L = 2^q·Ki` 在素行子块上
模 `2^q` 恒为 0，而展平在素对 `(p, n−p)` 处为 1——`ModRigidity`
（`goldbachCount_le_grid_rank_of_modCongr`）的同余前提在 R = 0 切面上恒假。 -/
theorem zero_slice_not_modCongr (n : ℕ) {b q : ℕ} (hq : 0 < q)
    (hp : (goldbachRowSet n).Nonempty)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hzero : Zi = 0)
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q))) :
    False := by
  classical
  have hLint : ∀ i j : Fin (n + 1), L i j = ((2 ^ q : ℕ) : ℤ) * Ki i j := by
    intro i j
    refine Int.cast_injective (α := ℝ) ?_
    rw [hA i j, hzero]
    simp
  have h0z : (((2 ^ q : ℕ) : ℤ) : ZMod (2 ^ q)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨p, hpP⟩ := hp
  have hz1 : (flattenInt n (p : Fin (n + 1))
      (mirror n (p : Fin (n + 1))) : ZMod (2 ^ q)) = 1 := by
    rw [flattenInt_prime_mirror_one n ⟨p, hpP⟩]
    simp
  have h1 := hcong ⟨p, hpP⟩ ⟨mirror n p, mirror_mem_goldbachRowSet hpP⟩
  rw [hLint (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))), Int.cast_mul,
    h0z, zero_mul, hz1] at h1
  have h9 : (1 : ZMod (2 ^ q)) = 0 := h1.symm
  rw [ZMod.one_eq_zero_iff] at h9
  have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
  omega

/-- **零秩格点部必不同余于镜像置换块**：`Zi = 0`、`q ≥ 1` 时，`Zi` 的素行
子块模 `2^q` 恒为 0，而 `permBlockInt` 在镜像匹配点 `(p, n−p)` 处为 1。 -/
theorem zero_slice_zi_permBlock_not_congr (n : ℕ) {q : ℕ} (hq : 0 < q)
    (hp : (goldbachRowSet n).Nonempty)
    (Zi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hzero : Zi = 0) :
    ¬ ∀ i j : PIdx n,
      (Zi ↑i ↑j : ZMod (2 ^ q)) = (permBlockInt n i j : ZMod (2 ^ q)) := by
  classical
  obtain ⟨p, hpP⟩ := hp
  intro hcong
  have hz0 : (Zi (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) : ZMod (2 ^ q)) = 0 := by
    rw [hzero]
    simp
  have hz1 : (permBlockInt n ⟨p, hpP⟩ ⟨mirror n p, mirror_mem_goldbachRowSet hpP⟩ :
      ZMod (2 ^ q)) = 1 := by
    have h0 : permBlockInt n ⟨p, hpP⟩ ⟨mirror n p, mirror_mem_goldbachRowSet hpP⟩
        = (1 : ℤ) := by
      simp [permBlockInt, mirror_val]
    rw [h0]
    simp
  have h1 := hcong ⟨p, hpP⟩ ⟨mirror n p, mirror_mem_goldbachRowSet hpP⟩
  rw [hz0, hz1] at h1
  have h9 : (1 : ZMod (2 ^ q)) = 0 := h1.symm
  rw [ZMod.one_eq_zero_iff] at h9
  have hlt : 1 < (2 : ℕ) ^ q := Nat.one_lt_pow (by omega) (by omega)
  omega

/-! ## 3. 纯格分支：Ki = 0 + Zi = 0 时贴近不可能 -/

/-- **纯格分支失覆盖**：`Zi = 0` 且 `Ki = 0` 时分解恒等式迫使 `L = 0`，
而展平在素对 `(p, n−p)` 处为 1，单项平方距离已达 1——贴近前提恒假。 -/
theorem zero_slice_pure_grid_close_absurd (n : ℕ) {b q : ℕ}
    (hp : (goldbachRowSet n).Nonempty)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hzero : Zi = 0) (hkzero : Ki = 0)
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1) :
    False := by
  obtain ⟨p, hpP⟩ := hp
  have hL0 : L = 0 := by
    funext i j
    refine Int.cast_injective (α := ℝ) ?_
    rw [hA i j, hzero, hkzero]
    simp [Matrix.zero_apply]
  have hterm : (1 : ℝ) ≤ ((L (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) : ℝ)
      - goldbachFlatten n (p : Fin (n + 1)) (mirror n (p : Fin (n + 1)))) ^ 2 := by
    rw [hL0]
    simp [goldbachFlatten_prime_mirror_one n ⟨p, hpP⟩]
  have h0 : ∀ x y : Fin (n + 1),
      0 ≤ ((L x y : ℝ) - goldbachFlatten n x y) ^ 2 := fun _ _ => sq_nonneg _
  have hinner : ((L (p : Fin (n + 1)) (mirror n (p : Fin (n + 1))) : ℝ)
      - goldbachFlatten n (p : Fin (n + 1)) (mirror n (p : Fin (n + 1)))) ^ 2
      ≤ ∑ y : Fin (n + 1),
        ((L (p : Fin (n + 1)) y : ℝ) - goldbachFlatten n (p : Fin (n + 1)) y) ^ 2 :=
    Finset.single_le_sum (fun y _ => h0 (p : Fin (n + 1)) y) (Finset.mem_univ _)
  have houter : (∑ y : Fin (n + 1),
      ((L (p : Fin (n + 1)) y : ℝ) - goldbachFlatten n (p : Fin (n + 1)) y) ^ 2)
      ≤ ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((L x y : ℝ) - goldbachFlatten n x y) ^ 2 :=
    Finset.single_le_sum
      (f := fun x : Fin (n + 1) =>
        ∑ y : Fin (n + 1), ((L x y : ℝ) - goldbachFlatten n x y) ^ 2)
      (fun x _ => Finset.sum_nonneg (fun y _ => h0 x y)) (Finset.mem_univ _)
  linarith

/-! ## 4. 综合定理：R = 0 切面是三分支的共同禁区 -/

/-- **R = 0 切面综合禁区**：`rank Zi ≤ 0`（即 `Zi = 0`）且 `q ≥ 1` 时，
三分支前提的析取整体为假：贴近分支（平方距离 < 1）、模同余分支（素行子块
上 `L ≡ flattenInt mod 2^q`）、纯格分支（`Ki = 0` 且贴近）两两都不可满足。
`b` 在 `Zi = 0` 时不进入任何分支判据（`0/2^b = 0`），禁区形状与 `b` 无关。 -/
theorem zero_slice_partition_gap (n : ℕ) {b q : ℕ} (hq : 0 < q)
    (hp : (goldbachRowSet n).Nonempty)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hr : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ 0) :
    ¬ ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((L i j : ℝ) - goldbachFlatten n i j) ^ 2) < 1
      ∨ (∀ i j : PIdx n,
          (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
      ∨ (Ki = 0 ∧ (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          ((L i j : ℝ) - goldbachFlatten n i j) ^ 2) < 1)) := by
  have hzero := zero_slice_rank_zero Zi hr
  rintro (hclose | hcong | ⟨hkzero, hclose⟩)
  · exact zero_slice_close_absurd n hq hp L Zi Ki hA hzero hclose
  · exact zero_slice_not_modCongr n hq hp L Zi Ki hA hzero hcong
  · exact zero_slice_pure_grid_close_absurd n hp L Zi Ki hA hzero hkzero hclose

/-! ## 5. 对偶正结果：q = 0 时 R = 0 完全可达 -/

/-- **对偶正结果**：`q = 0` 时 R = 0 切面完全可达——取 `Zi = 0`、
`Ki = flattenInt n`、`L = flattenInt n`：分解恒等式（`2^0 = 1`）、
ℚ 化秩 0 ≤ 0、贴近距离恰为 0 < 1 全部成立。对照主定理：R = 0 切面的
禁区恰由粗格指数 `q ≥ 1` 引起。 -/
theorem zero_slice_q_zero_reachable (n : ℕ) :
    ∃ L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j : Fin (n + 1), (L i j : ℝ) =
          (Zi i j : ℝ) / ((2 ^ 1 : ℕ) : ℝ) + ((2 ^ 0 : ℕ) : ℝ) * (Ki i j : ℝ))
        ∧ Zi = 0
        ∧ Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ 0
        ∧ (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((L i j : ℝ) - goldbachFlatten n i j) ^ 2) < 1
        ∧ Ki = flattenInt n := by
  refine ⟨flattenInt n, 0, flattenInt n, ?_, rfl, ?_, ?_, rfl⟩
  · intro i j
    simp [flattenInt_cast]
  · rw [Matrix.map_zero]
    exact Matrix.rank_zero.le
    simp
  · simp [flattenInt_cast]

end GoldbachATG

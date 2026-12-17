/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.CountBound

/-!
# GoldbachATG.SharedLabel

形式化 goldbach-proofs Discussion #11250 **结果 D（模 2 证书的乘积支撑障碍）** 中
「shared-label 对角积支撑」必要条件在 Goldbach 支撑实例上的失效：

* 支撑实例 `goldbachSupport S = {(p, q, p+q) : p ∈ S, q ∈ S}`（`S` 为有限素数集，
  `2 ≤ |S|`），全部投影基数逐个计算：
  - `goldbach_support_card`：`|X| = n²`（`(p, q) ↦ (p, q, p+q)` 在 `S ×ˢ S` 上单射）；
  - `goldbach_support_pi_ab_card`：`|π_ab X| = n²`（`π_ab X = S ×ˢ S`）；
  - `goldbach_support_pi_ac_card` / `goldbach_support_pi_bc_card`：
    `|π_ac X| = |π_bc X| = n²`（`(p, s)` 由 `q = s − p` 唯一还原，即 `(p, q) ↦ (p, p+q)` 单射）；
  - `goldbach_support_pi_c_card`：`|π_c X| = m := |P + P|`；
  - `goldbach_support_pi_a_card` / `goldbach_support_pi_b_card`：`D_a = D_b = n`；
* `goldbachSumCard_lt_sq`：和集基数 `m = |P + P| < n²`——取 `S` 中两个不同元素
  `a ≠ b`，`(a, b)` 与 `(b, a)` 同和 `a + b`，故求和映射非单，像基数至多
  `n² − 1`；
* `goldbach_support_aS_eq` / `goldbach_support_aS_lt_one`：由投影基数恒等式
  `Q_ab = D_a·D_b/|π_ab X|` 等确定的标签域大小给出
  `a_S = |X|·Q_ab·Q_ac·Q_bc/(D_a·D_b·D_c) = m/n² < 1`；
* `goldbach_support_not_sharedLabel_prod`：组装——三条投影基数恒等式与整数性下界
  `a_S ≥ 1` 不能同时成立，即 Goldbach 支撑不满足 shared-label 对角积支撑必要条件
  （#11250 结果 D 的 Goldbach 支撑障碍实例）。

本文件全部定理均已闭合证明，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. 支撑实例与记号 -/

/-- Goldbach 支撑实例：对有限素数集 `S`（`|P| = n ≥ 2`），支撑
`X_P = {(p, q, p+q) : p ∈ S, q ∈ S}` 作为 `ℕ × ℕ × ℕ` 中的有限集。 -/
def goldbachSupport (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ S).image fun pq => (pq.1, pq.2, pq.1 + pq.2)

/-- 和集基数 `m = |P + P|`：`(p, q) ↦ p + q` 在 `S ×ˢ S` 上的像的基数。 -/
def goldbachSumCard (S : Finset ℕ) : ℕ :=
  ((S ×ˢ S).image fun pq => pq.1 + pq.2).card

/-- Goldbach 支撑的 `a_S` 值：`a_S = |X|·Q_ab·Q_ac·Q_bc/(D_a·D_b·D_c)`，其中
`Q_ab = 1`、`Q_ac = Q_bc = m/n`（投影基数恒等式确定的标签域大小）、
`D_a = D_b = n`、`D_c = m`，在 ℚ 中计算（避免整数除法截断）。 -/
def goldbachSupportAS (S : Finset ℕ) : ℚ :=
  ((goldbachSupport S).card : ℚ) * (1 : ℚ) *
    ((goldbachSumCard S : ℚ) / (S.card : ℚ)) *
    ((goldbachSumCard S : ℚ) / (S.card : ℚ)) /
    ((S.card : ℚ) * (S.card : ℚ) * (goldbachSumCard S : ℚ))

/-- ℚ 代数闭式：`n²·1·(m/n)·(m/n)/(n·n·m) = m/n²`（`n, m` 非零）。 -/
theorem goldbachSupportAS_div_helper (n m : ℚ) (hn : n ≠ 0) (hm : m ≠ 0) :
    n ^ 2 * (1 : ℚ) * (m / n) * (m / n) / (n * n * m) = m / n ^ 2 := by
  field_simp

/-- Goldbach 支撑成员的刻画：`x ∈ X_P ↔ ∃ p ∈ S, ∃ q ∈ S, x = (p, q, p + q)`。 -/
theorem mem_goldbachSupport {S : Finset ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ goldbachSupport S ↔ ∃ p ∈ S, ∃ q ∈ S, x = (p, q, p + q) := by
  constructor
  · intro hx
    simp only [goldbachSupport, Finset.mem_image] at hx
    obtain ⟨pq, hpq, rfl⟩ := hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact ⟨pq.1, hp, pq.2, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

/-- `2 ≤ |S|` 给出 `S` 中两个不同元素。 -/
theorem exists_ne_of_one_lt_card {S : Finset ℕ} (hn : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    Finset.one_lt_card_iff.mp (show 1 < S.card by omega)
  exact ⟨a, ha, b, hb, hab⟩

/-! ## 2. 投影像的重排引理 -/

/-- 投影像重排：`X_P` 上任意投影的像等于 `S ×ˢ S` 上对应复合映射的像——
因为 `(p, q) ↦ (p, q, p + q)` 是 `S ×ˢ S` 到 `X_P` 的双射。 -/
theorem goldbachSupport_image_eq {β : Type*} [DecidableEq β] (S : Finset ℕ)
    (h : ℕ × ℕ × ℕ → β) (k : ℕ × ℕ → β)
    (hcomp : ∀ pq : ℕ × ℕ, h (pq.1, pq.2, pq.1 + pq.2) = k pq) :
    (goldbachSupport S).image h = (S ×ˢ S).image k := by
  rw [goldbachSupport, Finset.image_image]
  exact Finset.image_congr (fun pq _ => hcomp pq)

/-! ## 3. 单射性引理 -/

/-- `(p, q) ↦ (p, q, p + q)` 在 `S ×ˢ S` 上单射。 -/
theorem goldbachSupport_diag_injOn (S : Finset ℕ) :
    Set.InjOn (fun pq : ℕ × ℕ => (pq.1, pq.2, pq.1 + pq.2))
      ((S ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x _ y _ hEq
  obtain ⟨p, q⟩ := x
  obtain ⟨p', q'⟩ := y
  simp only [Prod.mk.injEq] at hEq
  simp [hEq.1, hEq.2]

/-- `(p, q) ↦ (p, p + q)` 在 `S ×ˢ S` 上单射：`p` 与 `p + q` 唯一决定
`q = (p + q) − p`。 -/
theorem goldbachSupport_pi_ac_injOn (S : Finset ℕ) :
    Set.InjOn (fun pq : ℕ × ℕ => (pq.1, pq.1 + pq.2))
      ((S ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x _ y _ hEq
  obtain ⟨p, q⟩ := x
  obtain ⟨p', q'⟩ := y
  simp only [Prod.mk.injEq] at hEq
  have h1 : p = p' := hEq.1
  have h2 : q = q' := by
    have h := hEq.2
    rw [h1] at h
    omega
  simp [h1, h2]

/-- `(p, q) ↦ (q, p + q)` 在 `S ×ˢ S` 上单射：`q` 与 `p + q` 唯一决定
`p`。 -/
theorem goldbachSupport_pi_bc_injOn (S : Finset ℕ) :
    Set.InjOn (fun pq : ℕ × ℕ => (pq.2, pq.1 + pq.2))
      ((S ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x _ y _ hEq
  obtain ⟨p, q⟩ := x
  obtain ⟨p', q'⟩ := y
  simp only [Prod.mk.injEq] at hEq
  have h1 : q = q' := hEq.1
  have h2 : p = p' := by
    have h := hEq.2
    rw [h1] at h
    omega
  simp [h1, h2]

/-! ## 4. 投影基数 -/

/-- 对角积支撑的基数：`|X_P| = |S|²`。 -/
theorem goldbach_support_card (S : Finset ℕ) :
    (goldbachSupport S).card = S.card ^ 2 := by
  rw [goldbachSupport, Finset.card_image_of_injOn (goldbachSupport_diag_injOn S),
    Finset.card_product]
  ring

/-- ab 边投影基数：`|π_ab X_P| = |S|²`（`π_ab X_P = S ×ˢ S`）。 -/
theorem goldbach_support_pi_ab_card (S : Finset ℕ) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)).card
      = S.card ^ 2 := by
  rw [goldbachSupport_image_eq S (fun x => (x.1, x.2.1)) id (fun pq => rfl),
    Finset.image_id, Finset.card_product]
  ring

/-- ac 边投影基数：`|π_ac X_P| = |S|²`（`(p, s)` 由 `q = s − p` 唯一还原）。 -/
theorem goldbach_support_pi_ac_card (S : Finset ℕ) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => (x.1, x.2.2)).card
      = S.card ^ 2 := by
  rw [goldbachSupport_image_eq S (fun x => (x.1, x.2.2))
      (fun pq : ℕ × ℕ => (pq.1, pq.1 + pq.2)) (fun pq => rfl),
    Finset.card_image_of_injOn (goldbachSupport_pi_ac_injOn S), Finset.card_product]
  ring

/-- bc 边投影基数：`|π_bc X_P| = |S|²`。 -/
theorem goldbach_support_pi_bc_card (S : Finset ℕ) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => (x.2.1, x.2.2)).card
      = S.card ^ 2 := by
  rw [goldbachSupport_image_eq S (fun x => (x.2.1, x.2.2))
      (fun pq : ℕ × ℕ => (pq.2, pq.1 + pq.2)) (fun pq => rfl),
    Finset.card_image_of_injOn (goldbachSupport_pi_bc_injOn S), Finset.card_product]
  ring

/-- c 站投影基数：`|π_c X_P| = m = |P + P|`。 -/
theorem goldbach_support_pi_c_card (S : Finset ℕ) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => x.2.2).card
      = goldbachSumCard S := by
  rw [goldbachSupport_image_eq S (fun x => x.2.2)
      (fun pq : ℕ × ℕ => pq.1 + pq.2) (fun pq => rfl)]
  rfl

/-- a 站投影基数：`D_a = |π_a X_P| = |S|`。 -/
theorem goldbach_support_pi_a_card {S : Finset ℕ} (hS : S.Nonempty) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => x.1).card = S.card := by
  rw [goldbachSupport_image_eq S (fun x => x.1) Prod.fst (fun pq => rfl)]
  have himg : (S ×ˢ S).image Prod.fst = S := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hx1⟩
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      rw [← hx1]
      exact h1
    · intro hp
      obtain ⟨b, hbr⟩ := hS
      exact ⟨(p, b), Finset.mem_product.mpr ⟨hp, hbr⟩, rfl⟩
  rw [himg]

/-- b 站投影基数：`D_b = |π_b X_P| = |S|`。 -/
theorem goldbach_support_pi_b_card {S : Finset ℕ} (hS : S.Nonempty) :
    ((goldbachSupport S).image fun x : ℕ × ℕ × ℕ => x.2.1).card = S.card := by
  rw [goldbachSupport_image_eq S (fun x => x.2.1) Prod.snd (fun pq => rfl)]
  have himg : (S ×ˢ S).image Prod.snd = S := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hx1⟩
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      rw [← hx1]
      exact h2
    · intro hp
      obtain ⟨b, hbr⟩ := hS
      exact ⟨(b, p), Finset.mem_product.mpr ⟨hbr, hp⟩, rfl⟩
  rw [himg]

/-! ## 5. 和集基数：`m` 为正且严格小于 `n²` -/

/-- `m = |P + P| > 0`：`S` 非空给出 `a + a ∈ P + P`。 -/
theorem goldbachSumCard_pos {S : Finset ℕ} (hS : S.Nonempty) :
    0 < goldbachSumCard S := by
  obtain ⟨a, ha⟩ := hS
  have hmem : (a, a) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨ha, ha⟩
  exact Finset.card_pos.mpr ⟨a + a, Finset.mem_image_of_mem _ hmem⟩

/-- **和集严格小于平方**：`m = |P + P| < |S|²`。取 `a ≠ b ∈ S`：`(a, b)` 与
`(b, a)` 同和 `a + b`，故 `(p, q) ↦ p + q` 在 `S ×ˢ S` 上非单；删去 `(b, a)`
后像不变，得 `m ≤ |S|² − 1 < |S|²`。 -/
theorem goldbachSumCard_lt_sq (S : Finset ℕ) (hn : 2 ≤ S.card) :
    goldbachSumCard S < S.card ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_one_lt_card hn
  have hmem : (b, a) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hb, ha⟩
  have hcardT : ((S ×ˢ S).erase (b, a)).card = S.card * S.card - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_product]
  have hsq : 0 < S.card ^ 2 :=
    Nat.pow_pos (lt_of_lt_of_le zero_lt_two hn)
  have hTeq : (S ×ˢ S).image (fun pq : ℕ × ℕ => pq.1 + pq.2)
      = ((S ×ˢ S).erase (b, a)).image (fun pq : ℕ × ℕ => pq.1 + pq.2) := by
    refine le_antisymm ?_ (Finset.image_subset_image (Finset.erase_subset _ _))
    intro y hy
    simp only [Finset.mem_image] at hy ⊢
    obtain ⟨pq, hpq, rfl⟩ := hy
    by_cases hpqba : pq = (b, a)
    · subst hpqba
      refine ⟨(a, b), ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_product.mpr ⟨ha, hb⟩⟩
        rw [Prod.mk.injEq] at hEq
        exact hab hEq.1
      · show a + b = b + a
        exact Nat.add_comm a b
    · exact ⟨pq, Finset.mem_erase.mpr ⟨hpqba, hpq⟩, rfl⟩
  calc goldbachSumCard S
      = ((S ×ˢ S).image (fun pq : ℕ × ℕ => pq.1 + pq.2)).card := rfl
    _ = (((S ×ˢ S).erase (b, a)).image (fun pq : ℕ × ℕ => pq.1 + pq.2)).card := by
        rw [hTeq]
    _ ≤ ((S ×ˢ S).erase (b, a)).card := Finset.card_image_le
    _ = S.card * S.card - 1 := hcardT
    _ < S.card ^ 2 := by
        rw [pow_two]
        have hpos : 0 < S.card * S.card := by
          rw [← pow_two]
          exact hsq
        omega

/-! ## 6. `a_S` 的值：`m/n² < 1` -/

/-- `a_S` 的闭式：`a_S = |X|·1·(m/n)·(m/n)/(n·n·m) = m/n²`。 -/
theorem goldbach_support_aS_eq (S : Finset ℕ) (hn : 2 ≤ S.card) :
    goldbachSupportAS S = (goldbachSumCard S : ℚ) / (S.card : ℚ) ^ 2 := by
  have hn0 : (S.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : (S.card : ℕ) ≠ 0)
  have hm0 : (goldbachSumCard S : ℚ) ≠ 0 := by
    obtain ⟨a, ha, -, -⟩ := exists_ne_of_one_lt_card hn
    exact_mod_cast ne_of_gt (goldbachSumCard_pos ⟨a, ha⟩)
  simp only [goldbachSupportAS, goldbach_support_card, Nat.cast_pow]
  exact goldbachSupportAS_div_helper _ _ hn0 hm0

/-- **核心定理**：`a_S = m/n² < 1`——Goldbach 支撑违反整数性下界 `a_S ≥ 1`。 -/
theorem goldbach_support_aS_lt_one (S : Finset ℕ) (hn : 2 ≤ S.card) :
    goldbachSupportAS S < 1 := by
  rw [goldbach_support_aS_eq S hn, div_lt_one ?_]
  · exact_mod_cast goldbachSumCard_lt_sq S hn
  · have h : (0 : ℚ) < ((S.card ^ 2 : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (lt_of_lt_of_le zero_lt_two hn))
    rwa [Nat.cast_pow] at h

/-! ## 7. 组装：Goldbach 支撑不满足 shared-label 对角积支撑必要条件 -/

/-- 共享标签对角积支撑必要条件组（#11250 结果 D）：三条投影基数恒等式
`Q_ab = D_a·D_b/|π_ab X|`、`Q_ac = D_a·D_c/|π_ac X|`、`Q_bc = D_b·D_c/|π_bc X|`
（`D_a = |π_a X|`、`D_b = |π_b X|`、`D_c = |π_c X|` 由 `X` 本身决定）与整数性下界
`a_S = |X|·Q_ab·Q_ac·Q_bc/(D_a·D_b·D_c) ≥ 1`。 -/
def sharedLabelProdNecessary (X : Finset (ℕ × ℕ × ℕ)) (Qab Qac Qbc : ℚ) : Prop :=
    Qab = (((X.image fun x : ℕ × ℕ × ℕ => x.1).card : ℚ) *
        ((X.image fun x : ℕ × ℕ × ℕ => x.2.1).card : ℚ)) /
      ((X.image fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)).card : ℚ) ∧
    Qac = (((X.image fun x : ℕ × ℕ × ℕ => x.1).card : ℚ) *
        ((X.image fun x : ℕ × ℕ × ℕ => x.2.2).card : ℚ)) /
      ((X.image fun x : ℕ × ℕ × ℕ => (x.1, x.2.2)).card : ℚ) ∧
    Qbc = (((X.image fun x : ℕ × ℕ × ℕ => x.2.1).card : ℚ) *
        ((X.image fun x : ℕ × ℕ × ℕ => x.2.2).card : ℚ)) /
      ((X.image fun x : ℕ × ℕ × ℕ => (x.2.1, x.2.2)).card : ℚ) ∧
    1 ≤ (X.card : ℚ) * Qab * Qac * Qbc /
      (((X.image fun x : ℕ × ℕ × ℕ => x.1).card : ℚ) *
        ((X.image fun x : ℕ × ℕ × ℕ => x.2.1).card : ℚ) *
        ((X.image fun x : ℕ × ℕ × ℕ => x.2.2).card : ℚ))

/-- **组装定理**：Goldbach 支撑 `X_P` 上不存在满足三条投影基数恒等式且
`a_S ≥ 1` 的标签域大小 `Q_ab, Q_ac, Q_bc`——由恒等式强制
`Q_ab = 1`、`Q_ac = Q_bc = m/n`，代入得 `a_S = m/n² < 1`，与 `a_S ≥ 1` 矛盾。
即 Goldbach 支撑不满足 shared-label 对角积支撑必要条件（#11250 结果 D）。 -/
theorem goldbach_support_not_sharedLabel_prod (S : Finset ℕ) (hn : 2 ≤ S.card)
    (_hS : ∀ p ∈ S, Nat.Prime p) :
    ¬ ∃ Qab Qac Qbc : ℚ, sharedLabelProdNecessary (goldbachSupport S) Qab Qac Qbc := by
  rintro ⟨Qab, Qac, Qbc, ⟨h1, h2, h3, h4⟩⟩
  obtain ⟨a, ha, -, -⟩ := exists_ne_of_one_lt_card hn
  have hn0 : (S.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : (S.card : ℕ) ≠ 0)
  have hm0 : (goldbachSumCard S : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (goldbachSumCard_pos ⟨a, ha⟩)
  rw [goldbach_support_pi_a_card ⟨a, ha⟩, goldbach_support_pi_b_card ⟨a, ha⟩,
    goldbach_support_pi_ab_card S] at h1
  rw [goldbach_support_pi_a_card ⟨a, ha⟩, goldbach_support_pi_c_card S,
    goldbach_support_pi_ac_card S] at h2
  rw [goldbach_support_pi_b_card ⟨a, ha⟩, goldbach_support_pi_c_card S,
    goldbach_support_pi_bc_card S] at h3
  have hQab : Qab = 1 := by
    rw [h1, Nat.cast_pow, pow_two]
    exact div_self (mul_ne_zero hn0 hn0)
  have hQac : Qac = (goldbachSumCard S : ℚ) / (S.card : ℚ) := by
    rw [h2, Nat.cast_pow, pow_two]
    exact mul_div_mul_left _ _ hn0
  have hQbc : Qbc = (goldbachSumCard S : ℚ) / (S.card : ℚ) := by
    rw [h3, Nat.cast_pow, pow_two]
    exact mul_div_mul_left _ _ hn0
  rw [goldbach_support_pi_a_card ⟨a, ha⟩, goldbach_support_pi_b_card ⟨a, ha⟩,
    goldbach_support_pi_c_card S, hQab, hQac, hQbc] at h4
  -- h4 : 1 ≤ (|X|:ℚ) * 1 * (m/n) * (m/n) / (n·n·m)
  have h6 : ((goldbachSupport S).card : ℚ) * (1 : ℚ) *
      ((goldbachSumCard S : ℚ) / (S.card : ℚ)) *
      ((goldbachSumCard S : ℚ) / (S.card : ℚ)) /
      ((S.card : ℚ) * (S.card : ℚ) * (goldbachSumCard S : ℚ))
      = (goldbachSumCard S : ℚ) / (S.card : ℚ) ^ 2 := by
    rw [goldbach_support_card, Nat.cast_pow]
    exact goldbachSupportAS_div_helper _ _ hn0 hm0
  rw [h6] at h4
  have hlt : (goldbachSumCard S : ℚ) / (S.card : ℚ) ^ 2 < 1 := by
    rw [← goldbach_support_aS_eq S hn]
    exact goldbach_support_aS_lt_one S hn
  linarith

end GoldbachATG

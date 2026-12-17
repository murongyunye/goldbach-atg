/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG

/-!
# ATGInterface

算术张量几何（ATG）第一章「共享指标几何」中展平矩阵、割秩下界与共享标签关系的接口。
本文件不含 `sorry`，不新增公理。
-/

namespace GoldbachATG

/-! ## 1. SharedLabel 的自反、对称与传递性质 -/

/-- 共享标签关系在自反情形下退化为常值性：`f` 与自身共享标签当且仅当 `f` 常值。 -/
theorem sharedLabel_refl_iff_const {A : Type*} {d : ℕ} (f : A → Fin d) :
    SharedLabel A A d f f ↔ ∃ j : Fin d, ∀ a : A, f a = j := by
  constructor
  · rintro ⟨j, h1, _⟩
    exact ⟨j, h1⟩
  · rintro ⟨j, h1⟩
    exact ⟨j, h1, h1⟩

/-- 常值函数与自身共享标签。 -/
theorem sharedLabel_refl_of_const {A : Type*} {d : ℕ} (j : Fin d) :
    SharedLabel A A d (constRow A j) (constRow A j) :=
  ⟨j, fun _ => rfl, fun _ => rfl⟩

/-- `SharedLabel` 关于参数顺序对称。 -/
theorem sharedLabel_symm {A B : Type*} {d : ℕ} {f : A → Fin d} {g : B → Fin d}
    (h : SharedLabel A B d f g) : SharedLabel B A d g f := by
  obtain ⟨j, hf, hg⟩ := h
  exact ⟨j, hg, hf⟩

/-- `SharedLabel` 关于中间指标集非空时具有传递性。 -/
theorem sharedLabel_trans {A B C : Type*} [Nonempty B] {d : ℕ}
    {f : A → Fin d} {g : B → Fin d} {k : C → Fin d}
    (h1 : SharedLabel A B d f g) (h2 : SharedLabel B C d g k) :
    SharedLabel A C d f k := by
  obtain ⟨j, hfj, hgj⟩ := h1
  obtain ⟨l, hgl, hkl⟩ := h2
  have hjl : j = l := by
    have h1' := hgj (Classical.arbitrary B)
    have h2' := hgl (Classical.arbitrary B)
    exact h1'.symm.trans h2'
  subst hjl
  exact ⟨j, hfj, hkl⟩

/-- 在常值函数子类型上，`SharedLabel` 构成等价关系。 -/
theorem sharedLabel_equivalence_on_const {A : Type*} [Nonempty A] {d : ℕ} :
    Equivalence (fun f g : {f : A → Fin d // ∃ j : Fin d, ∀ a : A, f a = j} =>
      SharedLabel A A d f.1 g.1) where
  refl f := (sharedLabel_refl_iff_const f.1).mpr f.2
  symm := fun {_ _} h => sharedLabel_symm h
  trans := fun {_ _ _} h1 h2 => sharedLabel_trans h1 h2

/-- 常值行与常值列的取值：`diagMat A B d (constRow A j) (constRow B k) = δ_{jk}`。 -/
theorem diagMat_constRow_apply (A B : Type*) [Nonempty A] [Nonempty B]
    {d : ℕ} (j k : Fin d) :
    diagMat A B d (constRow A j) (constRow B k) =
      if j = k then (1 : ℝ) else 0 := by
  simp only [diagMat, sharedLabel_constRow A B j k]

/-! ## 2. diagMat 的非零行 / 非零列刻画 -/

/-- 行 `f` 非零当且仅当 `f` 是常值函数。 -/
theorem diagMat_row_ne_zero_iff {A B : Type*} [Nonempty B] {d : ℕ} (f : A → Fin d) :
    (diagMat A B d).row f ≠ 0 ↔ ∃ j : Fin d, ∀ a : A, f a = j := by
  constructor
  · intro hrow
    by_contra hnc
    apply hrow
    funext g
    simp only [Matrix.row_apply, diagMat]
    split_ifs with hsl
    · exfalso
      obtain ⟨j, hj, _⟩ := hsl
      exact hnc ⟨j, hj⟩
    · rfl
  · rintro ⟨j, hj⟩ hrow
    have hval := congrFun hrow (constRow B j)
    simp only [Matrix.row_apply] at hval
    have hshare : SharedLabel A B d f (constRow B j) := ⟨j, hj, fun _ => rfl⟩
    have h1 : diagMat A B d f (constRow B j) = 1 := by
      simp [diagMat, hshare]
    rw [h1] at hval
    norm_num at hval

/-- 行 `f` 为零当且仅当 `f` 非常值。 -/
theorem diagMat_row_eq_zero_iff {A B : Type*} [Nonempty B] {d : ℕ} (f : A → Fin d) :
    (diagMat A B d).row f = 0 ↔ ¬ ∃ j : Fin d, ∀ a : A, f a = j := by
  constructor
  · intro h0 hc
    exact (diagMat_row_ne_zero_iff f).mpr hc h0
  · intro hnc
    by_contra hne
    exact hnc ((diagMat_row_ne_zero_iff f).mp hne)

/-- 列 `g` 非零当且仅当 `g` 是常值函数。 -/
theorem diagMat_col_ne_zero_iff {A B : Type*} [Nonempty A] {d : ℕ} (g : B → Fin d) :
    (diagMat A B d).col g ≠ 0 ↔ ∃ j : Fin d, ∀ b : B, g b = j := by
  constructor
  · intro hcol
    by_contra hnc
    apply hcol
    funext f
    simp only [Matrix.col_apply, diagMat]
    split_ifs with hsl
    · exfalso
      obtain ⟨j, _, hj⟩ := hsl
      exact hnc ⟨j, hj⟩
    · rfl
  · rintro ⟨j, hj⟩ hcol
    have hval := congrFun hcol (constRow A j)
    simp only [Matrix.col_apply] at hval
    have hshare : SharedLabel A B d (constRow A j) g := ⟨j, fun _ => rfl, hj⟩
    have h1 : diagMat A B d (constRow A j) g = 1 := by
      simp [diagMat, hshare]
    rw [h1] at hval
    norm_num at hval

/-! ## 3. 割秩下界与精确秩：`Matrix.rank (diagMat A B d) = d` -/

/-- ATG 割秩下界：`diagMat A B d` 的秩至少为标签数 `d`。 -/
theorem diagMat_rank_ge (A B : Type*) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    (d : ℕ) :
    d ≤ Matrix.rank (diagMat A B d) := by
  classical
  have hli := diagMat_const_rows_linearIndependent A B d
  have hspan : Submodule.span ℝ
      (Set.range (fun j : Fin d => (diagMat A B d).row (constRow A j))) ≤
      Submodule.span ℝ (Set.range (diagMat A B d).row) := by
    apply Submodule.span_mono
    rintro x ⟨j, rfl⟩
    exact ⟨constRow A j, rfl⟩
  have hfin : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun j : Fin d => (diagMat A B d).row (constRow A j)))) = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hG : Module.finrank ℝ (Submodule.span ℝ (Set.range (diagMat A B d).row)) =
      Matrix.rank (diagMat A B d) := Matrix.finrank_span_range_row _
  have hle : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun j : Fin d => (diagMat A B d).row (constRow A j)))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (diagMat A B d).row)) :=
    Submodule.finrank_mono hspan
  rw [hfin] at hle
  rw [hG] at hle
  exact hle

/-- 秩上界：`diagMat A B d` 的非零行至多为 `d` 条常值行，故秩不超过 `d`。 -/
theorem diagMat_rank_le (A B : Type*) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    (d : ℕ) :
    Matrix.rank (diagMat A B d) ≤ d := by
  classical
  let s : Finset (A → Fin d) := Finset.univ.image (fun j : Fin d => constRow A j)
  have hz : Function.support (diagMat A B d).row ⊆ (s : Set (A → Fin d)) := by
    intro f hf
    rw [Finset.mem_coe]
    rw [Function.mem_support] at hf
    obtain ⟨j, hj⟩ := (diagMat_row_ne_zero_iff f).mp hf
    have hfeq : f = constRow A j := funext hj
    rw [hfeq]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have h := Matrix.rank_le_card_of_support_subset (diagMat A B d) s hz
  have hcard : s.card ≤ d := by
    calc s.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  exact le_trans h hcard

/-- 精确秩：对有限非空指标集，`diagMat A B d` 的秩恰为 `d`。 -/
theorem diagMat_rank_eq (A B : Type*) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    (d : ℕ) :
    Matrix.rank (diagMat A B d) = d :=
  le_antisymm (diagMat_rank_le A B d) (diagMat_rank_ge A B d)

/-- 秩不超过列指标总数 `d ^ |B|`（有限类型）。 -/
theorem diagMat_rank_le_cols (A B : Type*) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    (d : ℕ) :
    Matrix.rank (diagMat A B d) ≤ d ^ Fintype.card B := by
  classical
  have h := Matrix.rank_le_card_width (diagMat A B d)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

/-! ## 4. 标签嵌入与不同 `d` 下的秩单调性 -/

/-- 标签嵌入：`Fin d → Fin (d + 1)`。 -/
def labelEmbed {d : ℕ} (j : Fin d) : Fin (d + 1) :=
  ⟨j.1, Nat.lt_succ_of_lt j.2⟩

/-- 通过标签嵌入将函数 `f : A → Fin d` 提升为 `A → Fin (d + 1)`。 -/
def liftLabel {A : Type*} {d : ℕ} (f : A → Fin d) : A → Fin (d + 1) :=
  fun a => labelEmbed (f a)

/-- 共享标签关系在标签嵌入下保持等价（需两端指标集非空）。 -/
theorem sharedLabel_liftLabel_iff {A B : Type*} [Nonempty A] [Nonempty B] {d : ℕ}
    {f : A → Fin d} {g : B → Fin d} :
    SharedLabel A B (d + 1) (liftLabel f) (liftLabel g) ↔ SharedLabel A B d f g := by
  constructor
  · rintro ⟨k, hf, hg⟩
    have hk : k.1 < d := by
      have ha := congrArg Fin.val (hf (Classical.arbitrary A))
      rw [← ha]
      exact (f (Classical.arbitrary A)).2
    have hfj : ∀ a : A, f a = (⟨k.1, hk⟩ : Fin d) := by
      intro a
      apply Fin.ext
      have ha := congrArg Fin.val (hf a)
      simpa [liftLabel, labelEmbed] using ha
    have hgj : ∀ b : B, g b = (⟨k.1, hk⟩ : Fin d) := by
      intro b
      apply Fin.ext
      have hb := congrArg Fin.val (hg b)
      simpa [liftLabel, labelEmbed] using hb
    exact ⟨⟨k.1, hk⟩, hfj, hgj⟩
  · rintro ⟨j, hf, hg⟩
    exact ⟨labelEmbed j, fun a => congrArg labelEmbed (hf a), fun b => congrArg labelEmbed (hg b)⟩

/-- `diagMat A B d` 是 `diagMat A B (d+1)` 在标签嵌入下的子矩阵。 -/
theorem diagMat_eq_submatrix_liftLabel (A B : Type*) [Nonempty A] [Nonempty B] (d : ℕ) :
    (diagMat A B (d + 1)).submatrix (fun f : A → Fin d => liftLabel f)
        (fun g : B → Fin d => liftLabel g)
      = diagMat A B d := by
  funext f g
  simp only [Matrix.submatrix_apply, diagMat]
  by_cases h : SharedLabel A B d f g
  · have h' : SharedLabel A B (d + 1) (liftLabel f) (liftLabel g) :=
      (sharedLabel_liftLabel_iff).mpr h
    simp [h, h']
  · have h' : ¬ SharedLabel A B (d + 1) (liftLabel f) (liftLabel g) :=
      fun hh => h (sharedLabel_liftLabel_iff.mp hh)
    simp [h, h']

/-- 秩关于标签数 `d` 单调不减。 -/
theorem diagMat_rank_mono (A B : Type*) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    (d : ℕ) :
    Matrix.rank (diagMat A B d) ≤ Matrix.rank (diagMat A B (d + 1)) := by
  rw [← diagMat_eq_submatrix_liftLabel A B d]
  exact Matrix.rank_submatrix_le_of_finite_width (diagMat A B (d + 1))
    (fun f : A → Fin d => liftLabel f) (fun g : B → Fin d => liftLabel g)

/-! ## 5. 共享约束展平与 goldbachFlatten 的特化关系 -/

/-- 一般共享约束的展平矩阵：约束 `R a b` 成立时取 1，否则取 0。 -/
noncomputable def sharedConstraintFlatten {α β : Type*} (R : α → β → Prop) :
    Matrix α β ℝ := by
  classical
  exact fun a b => if R a b then (1 : ℝ) else 0

/-- `diagMat` 正是共享标签关系 `SharedLabel` 对应的共享约束展平矩阵。 -/
theorem diagMat_eq_sharedConstraintFlatten (A B : Type*) (d : ℕ) :
    diagMat A B d = sharedConstraintFlatten (fun f g => SharedLabel A B d f g) := by
  funext f g
  by_cases h : SharedLabel A B d f g
  · simp [diagMat, sharedConstraintFlatten, h]
  · simp [diagMat, sharedConstraintFlatten, h]

/-- `p + q = n` 约束的共享指标展平矩阵。 -/
noncomputable def sumConstraintFlatten (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  sharedConstraintFlatten (fun p q : Fin (n + 1) => (p : ℕ) + (q : ℕ) = n)

/-- 素数指示函数构成的对角权重矩阵。 -/
noncomputable def primeWeightDiag (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun p : Fin (n + 1) => primeIndicator (p : ℕ))

/-- `goldbachFlatten` 是 `p + q = n` 共享指标展平矩阵按两端素数权重加权的特化形式。 -/
theorem goldbachFlatten_eq_weight_mul_constraint (n : ℕ) (p q : Fin (n + 1)) :
    goldbachFlatten n p q =
      primeIndicator (p : ℕ) * sumConstraintFlatten n p q * primeIndicator (q : ℕ) := by
  by_cases hpq : (p : ℕ) + (q : ℕ) = n
  · simp [goldbachFlatten, sumConstraintFlatten, sharedConstraintFlatten, hpq]
  · simp [goldbachFlatten, sumConstraintFlatten, sharedConstraintFlatten, hpq]

/-- 矩阵形式：`goldbachFlatten n = D * C * D`，其中 `C` 为共享指标约束矩阵，`D` 为素数权重对角阵。 -/
theorem goldbachFlatten_eq_primeWeight_mul_sumConstraint (n : ℕ) :
    goldbachFlatten n = primeWeightDiag n * sumConstraintFlatten n * primeWeightDiag n := by
  ext p q
  rw [goldbachFlatten_eq_weight_mul_constraint n p q]
  simp [primeWeightDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- `p + q = n` 共享约束与预先给定的 `SharedLabel` 约束的兼容性。 -/
theorem sumConstraintFlatten_eq_one_iff {n : ℕ} {p q : Fin (n + 1)} :
    sumConstraintFlatten n p q = 1 ↔ (p : ℕ) + (q : ℕ) = n := by
  by_cases h : (p : ℕ) + (q : ℕ) = n
  · simp [sumConstraintFlatten, sharedConstraintFlatten, h]
  · simp [sumConstraintFlatten, sharedConstraintFlatten, h]

/-- `goldbachFlatten` 单个元素非零 ⇔ 对应的 `(p, q)` 给出一个 Goldbach 表示。 -/
theorem goldbachFlatten_apply_ne_zero_iff {n : ℕ} {p q : Fin (n + 1)} :
    goldbachFlatten n p q ≠ 0 ↔
      Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) ∧ (p : ℕ) + (q : ℕ) = n := by
  constructor
  · exact goldbachFlatten_apply_ne_zero
  · rintro ⟨hp, hq, hsum⟩
    unfold goldbachFlatten
    simp [hsum, primeIndicator, hp, hq]

/-- 展平矩阵存在非零项 ⇔ 存在 `p + q = n` 约束下的两个素数指标。 -/
theorem exists_goldbachFlatten_ne_zero_iff_exists_prime_sumConstraint {n : ℕ} :
    (∃ p q : Fin (n + 1), goldbachFlatten n p q ≠ 0) ↔
      ∃ p q : Fin (n + 1), sumConstraintFlatten n p q = 1 ∧
        Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) := by
  constructor
  · rintro ⟨p, q, h⟩
    have hpr := goldbachFlatten_apply_ne_zero h
    refine ⟨p, q, ?_, hpr.1, hpr.2.1⟩
    exact (sumConstraintFlatten_eq_one_iff).mpr hpr.2.2
  · rintro ⟨p, q, hsc, hp, hq⟩
    have hsum := (sumConstraintFlatten_eq_one_iff).mp hsc
    exact ⟨p, q, (goldbachFlatten_apply_ne_zero_iff).mpr ⟨hp, hq, hsum⟩⟩

/-- Goldbach 表示 ⇔ 共享和约束矩阵在素数指标上取 1。 -/
theorem isGoldbachSum_iff_exists_prime_sumConstraint {n : ℕ} :
    IsGoldbachSum n ↔
      ∃ p q : Fin (n + 1), sumConstraintFlatten n p q = 1 ∧
        Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) := by
  rw [isGoldbachSum_iff_exists_goldbachFlatten_ne_zero,
    exists_goldbachFlatten_ne_zero_iff_exists_prime_sumConstraint]

/-- 引用已有主定理：`goldbachFlatten n ≠ 0 ↔ IsGoldbachSum n`。 -/
theorem goldbachFlatten_nonzero_iff_isGoldbachSum {n : ℕ} :
    goldbachFlatten n ≠ 0 ↔ IsGoldbachSum n :=
  goldbachFlatten_ne_zero_iff

end GoldbachATG

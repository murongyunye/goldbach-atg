/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.KernelBound
import GoldbachATG.RankBound
import GoldbachATG

/-!
# SubspaceDet — 子空间行列式步（RefineBound 记录的缺口）

`RefineBound` 的诚实边界指出：Feng 乘积合并 `R/r ≥ (1−ε²)(q−log₂(1+ε))/(q+b)`
需要在 `B = Zr + Gr` 奇异时把整除行列式下界限制到 `rank B` 维的非零子空间。
本模块形式化这一步，全部在标准三公理内。

三块：

1. `exists_rank_submatrix_det_ne_zero`：任意域上秩 `d` 矩阵存在 `d×d` 子矩阵
   （行、列分别注入选取）行列式非零。注意 principal minor（同一指标作行列）
   对一般矩阵为假（如 `[[0,1],[0,0]]`），必须行、列分开选。
2. `submatrix_frobenius_le`：注入子矩阵的 Frobenius 平方和不超过原矩阵。
3. `rank_lower_bound_of_subspace`：非奇异 `d×d` 子矩阵继承 dyadic 格点分解
   与格点秩上界 → `2·q·d ≤ 2·(q+b)·R + d·log₂(C/d)`。相比
   `RankBound.rank_lower_bound_of_grid`，此定理不要求 `B` 可逆，也不要求
   `hexpo`（`2bd` 项在取对数后与 `2(q+b)(d-R)` 自动抵消）。
-/

open scoped Matrix

namespace GoldbachATG

/-! ## 1. 非奇异子矩阵的存在性 -/

set_option linter.style.haveILetI false in
/-- 任意域上秩 `d` 矩阵存在 `d×d` 子矩阵行列式非零，行指标 `f`、列指标 `g`
分别注入。证明：先用 `exists_linearIndependent'` 从行族选行空间基并重编号成
`Fin d`，截取这些行使行线性无关、列空间满；再从列族选列空间基重编号成
`Fin d`，所得子矩阵列线性无关，故行列式非零。 -/
theorem exists_rank_submatrix_det_ne_zero
    {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      Function.Injective f ∧ Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨ι, f, hf_inj, hspan_rows, hli_rows⟩ := exists_linearIndependent' K A.row
  letI : Finite ι := Finite.of_injective f hf_inj
  letI : Fintype ι := Fintype.ofFinite ι
  have hcardι : Fintype.card ι = A.rank := by
    have hfr : Module.finrank K (Submodule.span K (Set.range (A.row ∘ f))) = Fintype.card ι :=
      finrank_span_eq_card hli_rows
    rw [hspan_rows, A.finrank_span_range_row] at hfr
    exact hfr.symm
  let eι : Fin A.rank ≃ ι := (Fintype.equivFinOfCardEq hcardι).symm
  let fr : Fin A.rank → m := f ∘ eι
  have hfr_inj : Function.Injective fr := hf_inj.comp eι.injective
  have hli_rows_fin : LinearIndependent K (A.row ∘ fr) := by
    simpa [fr, Function.comp_def] using hli_rows.comp eι eι.injective
  let B : Matrix (Fin A.rank) n K := A.submatrix fr id
  have hli_B_rows : LinearIndependent K B.row := by
    change LinearIndependent K (fun i j => A (fr i) j)
    simpa only [Function.comp_def, Matrix.row_apply'] using hli_rows_fin
  have hB_rank : B.rank = A.rank := by
    simpa using hli_B_rows.rank_matrix
  have hspan_B_cols : Submodule.span K (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hB_rank]
    simp
  obtain ⟨κ, g, hg_inj, hspan_cols, hli_cols⟩ := exists_linearIndependent' K B.col
  letI : Finite κ := Finite.of_injective g hg_inj
  letI : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = A.rank := by
    have hfc : Module.finrank K (Submodule.span K (Set.range (B.col ∘ g))) = Fintype.card κ :=
      finrank_span_eq_card hli_cols
    rw [hspan_cols, hspan_B_cols] at hfc
    simpa using hfc.symm
  let eκ : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  let fg : Fin A.rank → n := g ∘ eκ
  have hfg_inj : Function.Injective fg := hg_inj.comp eκ.injective
  have hli_cols_fin : LinearIndependent K (B.col ∘ fg) := by
    simpa [fg, Function.comp_def] using hli_cols.comp eκ eκ.injective
  have hli_C_cols : LinearIndependent K (B.submatrix id fg).col := by
    change LinearIndependent K (fun j i => B i (fg j))
    simpa only [Function.comp_def, Matrix.col_apply'] using hli_cols_fin
  have hdetC : (B.submatrix id fg).det ≠ 0 := by
    exact (Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_col hli_C_cols))
  refine ⟨fr, fg, hfr_inj, hfg_inj, ?_⟩
  simpa [B, Matrix.submatrix_submatrix, Function.comp_def] using hdetC

/-! ## 2. 注入子矩阵的 Frobenius 能量单调 -/

/-- 注入行列选取的子矩阵，其元素平方和不超过原矩阵元素平方和。 -/
theorem submatrix_frobenius_le {s d : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (f g : Fin d → Fin s) (hf : Function.Injective f) (hg : Function.Injective g) :
    (∑ i : Fin d, ∑ j : Fin d, (M.submatrix f g) i j ^ 2)
      ≤ ∑ i : Fin s, ∑ j : Fin s, M i j ^ 2 := by
  classical
  let Q : Fin s → Fin s → ℝ := fun i j => M i j ^ 2
  have hinner : ∀ i : Fin s, (∑ j : Fin d, Q i (g j)) ≤ ∑ j : Fin s, Q i j := by
    intro i
    calc
      (∑ j : Fin d, Q i (g j))
          = Finset.sum ((Finset.univ : Finset (Fin d)).image g) (fun j => Q i j) := by
        symm
        apply Finset.sum_image
        intro a ha b hb hab
        exact hg hab
      _ ≤ ∑ j : Fin s, Q i j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp
        · intro x hx hxnot; exact sq_nonneg _
  have houter : (∑ i : Fin d, ∑ j : Fin s, Q (f i) j) ≤ ∑ i : Fin s, ∑ j : Fin s, Q i j := by
    calc
      (∑ i : Fin d, ∑ j : Fin s, Q (f i) j)
          = Finset.sum ((Finset.univ : Finset (Fin d)).image f) (fun i => ∑ j : Fin s, Q i j) := by
        symm
        apply Finset.sum_image
        intro a ha b hb hab
        exact hf hab
      _ ≤ ∑ i : Fin s, ∑ j : Fin s, Q i j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp
        · intro x hx hxnot; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (∑ i : Fin d, ∑ j : Fin d, (M.submatrix f g) i j ^ 2)
        = ∑ i : Fin d, ∑ j : Fin d, Q (f i) (g j) := by simp [Q, Matrix.submatrix_apply]
    _ ≤ ∑ i : Fin d, ∑ j : Fin s, Q (f i) j :=
      Finset.sum_le_sum fun i hi => hinner (f i)
    _ ≤ ∑ i : Fin s, ∑ j : Fin s, Q i j := houter
    _ = ∑ i : Fin s, ∑ j : Fin s, M i j ^ 2 := by simp [Q]

/-! ## 3. 子空间行列式下界（核心定理） -/

/-- **子空间 det 下界**：设非奇异 `d×d` 子矩阵 `B' = B.submatrix f g`，
其中 `B = Zr + Gr` 在 `2^{-b}` 格点与 `2^q` 整除误差上分解，`Zi` 的格点秩
不超过 `R`，`B'` 的 Frobenius 平方和不超过 `C`。则
`2·q·d ≤ 2·(q+b)·R + d·log₂(C/d)`。

相比 `RankBound.rank_lower_bound_of_grid`：① 不要求 `B` 本身可逆，只需一个
`d×d` 非奇异子矩阵；② 不需要 `hexpo`，因为整除下界用原始形式
`2^{(q+b)(d-R)} ≤ 2^{bd}|det B'|`，取对数后 `2bd` 与 `2(q+b)(d−R)` 自动抵消。
这正是 `RefineBound` 记录的「把 det 下界限制到 rank B 维子空间」缺口。 -/
theorem rank_lower_bound_of_subspace {s d b q R : ℕ} (C : ℝ)
    (_hs : 0 < s) (hd : 0 < d) (hRd : R ≤ d) (_hC : 0 < C)
    (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (f g : Fin d → Fin s) (_hf : Function.Injective f) (_hg : Function.Injective g)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hdet : ((Zr + Gr).submatrix f g).det ≠ 0)
    (hE : (∑ i : Fin d, ∑ j : Fin d, ((Zr + Gr).submatrix f g) i j ^ 2) ≤ C) :
    ((2 * q * d : ℕ) : ℝ)
      ≤ ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ) + (d : ℝ) * Real.logb 2 (C / (d : ℝ)) := by
  -- 子矩阵继承 dyadic 格点分解
  have hZ' : ∀ i j, (Zr.submatrix f g) i j = ((Zi.submatrix f g) i j : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
    intro i j
    exact hZ (f i) (g j)
  have hG' : ∀ i j, (Gr.submatrix f g) i j = ((2 ^ q : ℕ) : ℝ) * ((Ki.submatrix f g) i j : ℝ) := by
    intro i j
    exact hG (f i) (g j)
  -- 子矩阵 Z 的格点秩上界：rank(Zi'.map) ≤ rank(Zi.map) ≤ R
  have hrank' : Matrix.rank ((Zi.submatrix f g).map (fun z => (z : ℚ))) ≤ R := by
    have hmap : (Zi.submatrix f g).map (fun z => (z : ℚ))
        = (Zi.map (fun z => (z : ℚ))).submatrix f g := by
      ext i j
      rfl
    have hle : Matrix.rank ((Zi.submatrix f g).map (fun z => (z : ℚ)))
        ≤ Matrix.rank (Zi.map (fun z => (z : ℚ))) := by
      rw [hmap]
      exact Matrix.rank_submatrix_le_of_finite_width (Zi.map (fun z => (z : ℚ))) f g
    exact le_trans hle hrank
  -- 子矩阵行列式非零
  have hdet' : ((Zr.submatrix f g) + (Gr.submatrix f g)).det ≠ 0 := by
    have hsubadd : (Zr.submatrix f g) + (Gr.submatrix f g) = (Zr + Gr).submatrix f g := by
      ext i j
      rfl
    rwa [hsubadd]
  -- 步骤 1：整除行列式下界（原始形式，无 hexpo）
  have h1 := abs_det_ge_of_grid (Zi.submatrix f g) (Ki.submatrix f g)
    (Zr.submatrix f g) (Gr.submatrix f g) hZ' hG' hrank' hdet'
  -- 步骤 2：Frobenius / det 上界，按 C 缩放
  have hsum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ((Zr.submatrix f g) + (Gr.submatrix f g)) i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (((Zr.submatrix f g) + (Gr.submatrix f g)).det) ^ 2 ≤ (C / (d : ℝ)) ^ d := by
    have h3 := det_sq_le_pow_sum_sq_div_card ((Zr.submatrix f g) + (Gr.submatrix f g))
    rw [Fintype.card_fin] at h3
    refine le_trans h3 (pow_le_pow_left₀ (div_nonneg hsum (Nat.cast_nonneg d)) ?_ d)
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hd)).mpr (by
      simpa [Matrix.submatrix_apply, Matrix.add_apply] using hE)
  -- 步骤 3：对整除下界取 log₂（原始形式含 2^(bd) 因子）
  have hlog1 : Real.logb 2 ((2 : ℝ) ^ ((q + b) * (d - R)))
      ≤ Real.logb 2 ((2 : ℝ) ^ (b * d) * |((Zr.submatrix f g) + (Gr.submatrix f g)).det|) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by norm_num : (0 : ℝ) < 2) _) h1
  have hlogL1 : Real.logb 2 ((2 : ℝ) ^ ((q + b) * (d - R)))
      = (((q + b) * (d - R) : ℕ) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hlogR1 : Real.logb 2 ((2 : ℝ) ^ (b * d)
        * |((Zr.submatrix f g) + (Gr.submatrix f g)).det|)
      = ((b * d : ℕ) : ℝ)
        + Real.logb 2 |((Zr.submatrix f g) + (Gr.submatrix f g)).det| := by
    rw [Real.logb_mul]
    · rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    · exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
    · exact abs_ne_zero.mpr hdet'
  rw [hlogL1, hlogR1] at hlog1
  -- 步骤 4：对 det² 上界取 log₂
  have hlog2 : Real.logb 2 (((Zr.submatrix f g) + (Gr.submatrix f g)).det ^ 2)
      ≤ Real.logb 2 ((C / (d : ℝ)) ^ d) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (sq_pos_of_ne_zero hdet') h2
  have hlogL2 : Real.logb 2 (((Zr.submatrix f g) + (Gr.submatrix f g)).det ^ 2)
      = 2 * Real.logb 2 |((Zr.submatrix f g) + (Gr.submatrix f g)).det| := by
    rw [← sq_abs, Real.logb_pow]
    ring
  have hlogR2 : Real.logb 2 ((C / (d : ℝ)) ^ d)
      = (d : ℝ) * Real.logb 2 (C / (d : ℝ)) := by
    rw [Real.logb_pow]
  rw [hlogL2, hlogR2] at hlog2
  -- 步骤 5：联立两 log 不等式（消去 log|det|），再作自然数指数簿记
  have hcomb : 2 * (((q + b) * (d - R) : ℕ) : ℝ)
      ≤ 2 * (((b * d : ℕ) : ℝ)) + (d : ℝ) * Real.logb 2 (C / (d : ℝ)) := by
    linarith
  have e1 : (q + b) * (d - R) = (q + b) * d - (q + b) * R := by
    rw [Nat.mul_sub_left_distrib]
  have hle1 : (q + b) * R ≤ (q + b) * d := Nat.mul_le_mul_left (q + b) hRd
  rw [e1, Nat.cast_sub hle1] at hcomb
  push_cast at hcomb ⊢
  ring_nf at hcomb ⊢
  linarith

/-! ## 4. 奇异 B 的秩下界推论（自动取非奇异子矩阵） -/

/-- **奇异 B 的秩下界**：`B = Zr + Gr` 不必可逆，令 `d = B.rank`。若 `d > 0`
且 `R ≤ d`，取 `B` 的 `d×d` 非奇异子矩阵（自动存在），其 Frobenius 能量
不超过 `C`，则 `2·q·d ≤ 2·(q+b)·R + d·log₂(C/d)`。 -/
theorem rank_lower_bound_of_singular_grid {s b q R : ℕ} (C : ℝ)
    (hs : 0 < s) (hC : 0 < C)
    (Zi Ki : Matrix (Fin s) (Fin s) ℤ) (Zr Gr : Matrix (Fin s) (Fin s) ℝ)
    (hZ : ∀ i j, Zr i j = (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ))
    (hG : ∀ i j, Gr i j = ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R)
    (hF : ∑ i : Fin s, ∑ j : Fin s, (Zr + Gr) i j ^ 2 ≤ C)
    (hd : 0 < (Zr + Gr).rank) (hRd : R ≤ (Zr + Gr).rank) :
    ((2 * q * (Zr + Gr).rank : ℕ) : ℝ)
      ≤ ((2 * (q + b) : ℕ) : ℝ) * (R : ℝ)
        + ((Zr + Gr).rank : ℝ) * Real.logb 2 (C / ((Zr + Gr).rank : ℝ)) := by
  classical
  obtain ⟨f, g, hf, hg, hdet⟩ := exists_rank_submatrix_det_ne_zero (Zr + Gr)
  exact rank_lower_bound_of_subspace C hs hd hRd hC Zi Ki Zr Gr f g hf hg hZ hG hrank hdet
    (le_trans (submatrix_frobenius_le (Zr + Gr) f g hf hg) hF)

end GoldbachATG

/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.KernelBound
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# CauchyPrice — 素数 Cauchy 矩阵满秩(ATG price 下界的代数核)

源自 goldbach-proofs Discussion #11250 结果 A 的思路:Goldbach 张量
`T_P = Σ_{p,q∈P} e_p ⊗ e_q ⊗ e_{p+q}` 的 price 下界 `d_ab·log₂|P|` 的核心,
是把 `T_P` 限制到 Cauchy 矩阵 `(1/(p+q))_{p,q∈P}` 并证明其**精确满秩**
(det = ∏_{i<j}(p_j−p_i)² / ∏_{i,j}(p_i+p_j) ≠ 0)。

本模块用完全初等的**核空间多项式论证**证 det ≠ 0,不展开完整 det 公式:

* `cauchyMatrix_ker_eq_zero`:一般 ℚ 版。若 `C i j = 1/(x i + y j)`、
  `x`/`y` 各自单射且 `x i + y j ≠ 0`,则 `C *ᵥ v = 0 ⇒ v = 0`。
  机制:令 `g(t) := Σ_j v_j·∏_{k≠j}(t + y k)`(次数 ≤ n−1)。
  由 `(C *ᵥ v) i = 0` 两边乘 `P(x i) := ∏_k(x i + y k) ≠ 0` 得
  `g(x i) = 0`;`g` 有 `n` 个互异根而次数 ≤ n−1,故 `g = 0`;
  在 `t = −y j` 处求值,其它项因子归零,得
  `v_j·∏_{k≠j}(y_k − y_j) = 0`,由 `y` 互异每因子 ≠ 0,故 `v_j = 0`。
* `cauchyMatrix_det_ne_zero`:核为零 ⇒ det ≠ 0
  (`Matrix.exists_mulVec_eq_zero_iff` 逆否)。
* `primeCauchyMatrix_det_ne_zero`:素数表(互异素数)的 Cauchy 矩阵满秩。
* `cutFlattenMatrix` / `cutFlatten_rank_eq_card_image`:ab-cut 展平矩阵
  `(if s = f (i,j) then 1 else 0)` 的秩**恰为** `|image f|`——形式化
  「c-cut flattening 秩 = |P+P|」(讨论 A 注记:cut 秩高估 price)。

本文件全部证明完整,不新增公理。
-/

open scoped Matrix BigOperators

namespace GoldbachATG

open Polynomial

/-! ## 1. 一般 ℚ 版:Cauchy 矩阵的核空间为零 -/

/-- 一般 Cauchy 矩阵:`C i j = 1/(x i + y j)`。 -/
def cauchyMatrix {n : ℕ} (x y : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (1 : ℚ) / (x i + y j)

/-- 核论证辅助多项式:`q j = ∏_{k ≠ j} (X + C (y k))`,即 `P(t)/(t + y j)`
的多项式形态(免去多项式除法),次数 ≤ n−1。 -/
noncomputable def cauchyAuxPoly {n : ℕ} (y : Fin n → ℚ) (j : Fin n) : ℚ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X + C (y k))

/-- 核论证主多项式:`g(t) = Σ_j v_j · q_j(t)`,次数 ≤ n−1。 -/
noncomputable def cauchyKernelPoly {n : ℕ} (y v : Fin n → ℚ) : ℚ[X] :=
  ∑ j, C (v j) * cauchyAuxPoly y j

/-- 辅助多项式 `q j` 的次数 ≤ n−1。 -/
theorem cauchyAuxPoly_natDegree_le {n : ℕ} (y : Fin n → ℚ) (j : Fin n) :
    (cauchyAuxPoly y j).natDegree ≤ n - 1 := by
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  rw [Finset.sum_congr rfl fun k _ => Polynomial.natDegree_X_add_C (y k),
    Finset.sum_const, smul_eq_mul, Nat.mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- 主多项式 `g` 的次数 ≤ n−1。 -/
theorem cauchyKernelPoly_natDegree_le {n : ℕ} (y v : Fin n → ℚ) :
    (cauchyKernelPoly y v).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
    (n := n - 1) (f := fun j => C (v j) * cauchyAuxPoly y j) ?_
  intro j _
  calc (C (v j) * cauchyAuxPoly y j).natDegree
      ≤ (C (v j)).natDegree + (cauchyAuxPoly y j).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (n - 1) := by
        have hC : (C (v j)).natDegree = 0 := Polynomial.natDegree_C (v j)
        rw [hC, zero_add]
        exact cauchyAuxPoly_natDegree_le y j

/-- 核心定理:**Cauchy 矩阵的核空间为零**。`x`、`y` 各自单射且
`x i + y j ≠ 0` 时,`C *ᵥ v = 0 ⇒ v = 0`。

机制(核空间多项式论证):`g := Σ_j v_j·q_j` 次数 ≤ n−1;
`(C *ᵥ v) i = 0` 两边乘 `P(x i) ≠ 0` 得 `g(x i) = 0`(n 个互异根);
故 `g = 0`;在 `t = −y j` 处求值,仅剩 `v_j·∏_{k≠j}(y_k − y_j) = 0`,
由 `y` 互异每因子 ≠ 0,故 `v_j = 0`。 -/
theorem cauchyMatrix_ker_eq_zero {n : ℕ} (x y : Fin n → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i + y j ≠ 0) (v : Fin n → ℚ)
    (hv : cauchyMatrix x y *ᵥ v = 0) : v = 0 := by
  classical
  by_cases hn : n = 0
  · subst hn
    funext j
    exact absurd j.isLt (Nat.not_lt_zero _)
  -- 求值引理:eval t (q j) = ∏_{k≠j}(t + y k)
  have hqeval : ∀ (t : ℚ) (j : Fin n),
      (cauchyAuxPoly y j).eval t = ∏ k ∈ Finset.univ.erase j, (t + y k) := by
    intro t j
    simp only [cauchyAuxPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
  -- eval 是 RingHom(定义相等),用 map_sum / map_mul 交换求值与和/积
  have heCo : ∀ (t : ℚ) (p : ℚ[X]),
      Polynomial.eval t p = Polynomial.evalRingHom t p := fun _ _ => rfl
  -- 主展开:eval t g = Σ_k v_k · ∏_{l≠k}(t + y l)
  have he : ∀ t : ℚ, (cauchyKernelPoly y v).eval t
      = ∑ k, v k * ∏ l ∈ Finset.univ.erase k, (t + y l) := by
    intro t
    rw [cauchyKernelPoly, heCo t, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← heCo t (C (v k)), Polynomial.eval_C,
      ← heCo t (cauchyAuxPoly y k), hqeval]
  -- 乘积拆分:P(x i) = (x i + y j)·B j 与域上约去
  have hpe : ∀ (i j : Fin n),
      ∏ k ∈ Finset.univ, (x i + y k) = (x i + y j) * ∏ k ∈ Finset.univ.erase j, (x i + y k) :=
    fun i j => (Finset.mul_prod_erase Finset.univ (fun k => x i + y k) (Finset.mem_univ j)).symm
  have hcancel : ∀ (a B c : ℚ) (_ha : a ≠ 0), (a * B) * ((1 / a) * c) = B * c := by
    intro a B c ha
    rw [one_div, mul_mul_mul_comm, mul_inv_cancel₀ ha, one_mul]
  -- 矩阵—向量积展开
  have hmulvec : ∀ i, (cauchyMatrix x y *ᵥ v) i = ∑ j, (1 / (x i + y j)) * v j :=
    fun i => Matrix.mulVec_apply_eq_sum _ _ i
  -- ① n 个互异根:g(x i) = 0
  have hzero : ∀ i, (cauchyKernelPoly y v).eval (x i) = 0 := by
    intro i
    have hvi := congrFun hv i
    have h0 : ∑ j, (∏ k ∈ Finset.univ, (x i + y k)) * ((1 / (x i + y j)) * v j) = 0 := by
      rw [← Finset.mul_sum, ← hmulvec i, hvi, Pi.zero_apply, mul_zero]
    rw [he (x i)]
    refine Eq.trans ?_ h0
    exact Finset.sum_congr rfl fun j _ => by
      rw [hpe i j, hcancel _ _ _ (hxy i j)]
      exact mul_comm _ _
  -- ② 次数 < 根数 ⇒ g = 0
  have hdeg : (cauchyKernelPoly y v).natDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (cauchyKernelPoly_natDegree_le y v) ?_
    omega
  have hroot : cauchyKernelPoly y v = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx hzero hdeg
  -- ③ 在 t = −y j 处求值,孤立出 v j
  funext j
  have hnj : (cauchyKernelPoly y v).eval (-y j) = 0 := by rw [hroot]; simp
  have hsum0 : ∑ k, v k * ∏ l ∈ Finset.univ.erase k, (-y j + y l) = 0 := by
    rw [← he (-y j), hnj]
  have hterm : v j * ∏ l ∈ Finset.univ.erase j, (-y j + y l) = 0 := by
    rw [← Finset.sum_eq_single_of_mem
      (f := fun k => v k * ∏ l ∈ Finset.univ.erase k, (-y j + y l)) j (Finset.mem_univ j) ?_]
    · exact hsum0
    · intro k _ hk
      have hjmem : j ∈ Finset.univ.erase k :=
        Finset.mem_erase.2 ⟨Ne.symm hk, Finset.mem_univ j⟩
      have hprod : (∏ l ∈ Finset.univ.erase k, (-y j + y l)) = 0 :=
        Finset.prod_eq_zero hjmem (by simp)
      rw [hprod, mul_zero]
  have hne : ∏ l ∈ Finset.univ.erase j, (-y j + y l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl hzero
    have h1 : (-y j) = -(y l) := eq_neg_of_add_eq_zero_left hzero
    exact (Finset.mem_erase.mp hl).1 (hy (neg_inj.mp h1).symm)
  rcases mul_eq_zero.mp hterm with hj | hprod_eq
  · exact hj
  · exact absurd hprod_eq hne

/-- **Cauchy 矩阵精确满秩**:核为零 ⇒ `det ≠ 0`。 -/
theorem cauchyMatrix_det_ne_zero {n : ℕ} (x y : Fin n → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i + y j ≠ 0) : (cauchyMatrix x y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (cauchyMatrix_ker_eq_zero x y hx hy hxy v hmul)

/-! ## 2. 素数应用 -/

/-- **素数 Cauchy 矩阵满秩**:互异素数表 `p` 的 Cauchy 矩阵
`(1/(p i + p j))` 的行列式非零——ATG price 下界 `d_ab·log₂|P|` 的代数核。 -/
theorem primeCauchyMatrix_det_ne_zero {n : ℕ} (p : Fin n → ℕ)
    (hprime : ∀ i, Nat.Prime (p i)) (hdistinct : Function.Injective p) :
    (Matrix.of fun i j => (1 : ℚ) / (((p i : ℚ) + (p j : ℚ)))).det ≠ 0 := by
  have hx : Function.Injective (fun i => ((p i : ℕ) : ℚ)) := fun a b hab =>
    hdistinct (Nat.cast_injective hab)
  have hpos : ∀ i j : Fin n, ((p i : ℚ) + (p j : ℚ)) ≠ 0 := by
    intro i j h
    have h2 : ((p i + p j : ℕ) : ℚ) = 0 := by push_cast; exact h
    have h3 : (p i + p j : ℕ) = 0 := Nat.cast_eq_zero.mp h2
    have h4 : 2 ≤ p i := Nat.Prime.two_le (hprime i)
    omega
  exact cauchyMatrix_det_ne_zero (fun i => ((p i : ℕ) : ℚ))
    (fun i => ((p i : ℕ) : ℚ)) hx hx hpos

/-! ## 3. ab-cut 秩注记:c-cut flattening 秩 = |P+P| -/

/-- **ab-cut 展平矩阵**:`(i,j)` 行是 `f (i,j)` 处的指示向量
(`Pi.single (f (i,j)) 1`)。 -/
def cutFlattenMatrix {n m : ℕ} (f : Fin n × Fin n → Fin m) :
    Matrix (Fin n × Fin n) (Fin m) ℚ :=
  Matrix.of fun r s => if s = f r then (1 : ℚ) else 0

/-- **ab-cut 展平矩阵的秩恰为 |image f|**:行空间 = span{single (f (i,j))},
由 `Pi.single` 族的线性无关性,维数 = image 基数。形式化讨论 A 注记
「c-cut flattening 秩 = |P+P|」(cut 秩高估 price)。 -/
theorem cutFlatten_rank_eq_card_image {n m : ℕ} (f : Fin n × Fin n → Fin m) :
    (cutFlattenMatrix f).rank = (Finset.image f Finset.univ).card := by
  classical
  -- ① 每行是指示向量
  have hrow : ∀ r : Fin n × Fin n, (cutFlattenMatrix f).row r = Pi.single (f r) (1 : ℚ) := by
    intro r
    funext s
    simp [Matrix.row_apply, Matrix.of_apply, Pi.single_apply, cutFlattenMatrix]
  -- ② 图像指标上的 single 族线性无关(由 Fin m 上的标准族拉回)
  set u : {s : Fin m // s ∈ Finset.image f Finset.univ} → (Fin m → ℚ) :=
    fun s => Pi.single (s : Fin m) (1 : ℚ) with hu
  have hli : LinearIndependent ℚ u :=
    (Pi.linearIndependent_single_one (R := ℚ) (ι := Fin m)).comp Subtype.val
      Subtype.val_injective
  -- ③ 行的像集 = single 族在图像上的像集(故张成空间相同)
  have hrange : Set.range (cutFlattenMatrix f).row = Set.range u := by
    ext t
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩, by
        rw [← hr, hrow]⟩
    · rintro ⟨s, hs⟩
      obtain ⟨r, _, hfr⟩ := Finset.mem_image.mp s.property
      refine ⟨r, ?_⟩
      rw [← hs]
      simp only [hu]
      rw [hrow, hfr]
  -- ④ 秩 = finrank(张成(行像)) = finrank(张成(single 族像)) = |image|
  rw [← Matrix.finrank_span_range_row, hrange, finrank_span_eq_card hli, Fintype.card_coe]

end GoldbachATG

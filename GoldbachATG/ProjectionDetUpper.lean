/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG.FrobeniusProjection
import GoldbachATG.DetUpper
import Mathlib.Tactic

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-!
# ProjectionDetUpper — Feng §4.3 step 3 的投影路径行列式上界

本模块闭合研究文档 §7.1 第 3 步「投影论证」：设 `B = I - L` 是 r 阶实矩阵，
`ε ∈ [0,1]`，`s = rank B`，`P` 为 `B` 的行空间正交投影。

Feng 论文 (arXiv:2612.21913) §4.3 step 3 的链条是：

1. 投影分解 `‖I - B‖²_F = (r - s) + ‖P - B‖²_F`（直接复用
   `frobenius_projection_decomposition`，本模块不重写该恒等式）；
2. 由能量假设 `‖I - B‖²_F ≤ ε² r` 与 `s ≥ (1 - ε²) r` 得
   `‖P - B‖²_F ≤ ε² s`；
3. 用 Frobenius 三角不等式与 `‖P‖²_F = s` 得 `‖B‖²_F ≤ (1 + ε)² s`；
4. 对任意 `s × s` 子块用 `det_sq_le_pow_sum_sq_div_card` 得
   `det² ≤ (1 + ε)^(2s)`，再取平方根得到 `|det| ≤ (1 + ε)^s`。

第 3、4 步走的是 Frobenius/AM–GM 路径，没有使用算子范数或 Hadamard
行范数乘积的 API；但结论强度达到 Feng 该步所需的 `(1 + ε)^s` 子式上界。
所有证明均为标准三公理下的纯线性代数事实，不依赖哥德巴赫猜想。
-/

namespace GoldbachATG

noncomputable section

/-- Feng §4.3 step 3 的辅助事实：行空间正交投影矩阵 `P` 的 Frobenius 平方和
等于行空间维数，也就是 `B.rank`。证明逐行用 `e_i = P e_i + (e_i - P e_i)` 的
正交分解，再对 `i` 求和并与 `orthogonal_complement_energy` 配对。 -/
theorem rowSpaceOrthogonalProjection_frobenius_sq {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (∑ i, ∑ j, (rowSpaceOrthogonalProjection B i j) ^ 2) = (B.rank : ℝ) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := matrixRowSpace B
  let e : Fin r → EuclideanSpace ℝ (Fin r) := fun i => EuclideanSpace.basisFun (Fin r) ℝ i
  let p : Fin r → EuclideanSpace ℝ (Fin r) := fun i => W.starProjection (e i)
  have hrow : ∀ i, (∑ j, (rowSpaceOrthogonalProjection B i j) ^ 2) = ‖p i‖ ^ 2 := by
    intro i
    rw [euclidean_norm_sq_eq_sum_sq]
    simp [rowSpaceOrthogonalProjection, W, p, e]
  have hpyth : ∀ i, ‖e i‖ ^ 2 = ‖p i‖ ^ 2 + ‖e i - p i‖ ^ 2 := by
    intro i
    have hp_mem : p i ∈ W := by simp [p]
    have horth : e i - p i ∈ Wᗮ := by simp [p]
    have hinner : inner ℝ (p i) (e i - p i) = 0 := by
      exact ((W.mem_orthogonal (e i - p i)).1 horth (p i) hp_mem)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p i) (e i - p i) hinner
    have hsum : p i + (e i - p i) = e i := by abel
    rw [hsum] at h
    simpa [sq] using h
  have htotal : (∑ i, ‖p i‖ ^ 2) + (∑ i, ‖e i - p i‖ ^ 2) = (r : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (‖p i‖ ^ 2 + ‖e i - p i‖ ^ 2)) = ∑ i, ‖e i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hpyth i).symm
      _ = (r : ℝ) := by simp [e]
  have horth_energy : (∑ i, ‖e i - p i‖ ^ 2) = ((r - B.rank : ℕ) : ℝ) := by
    simpa [W, p, e] using orthogonal_complement_energy B
  have hsle : B.rank ≤ r := by simpa using (Matrix.rank_le_card_width B)
  have hcast : ((r - B.rank : ℕ) : ℝ) = (r : ℝ) - (B.rank : ℝ) := by
    exact Nat.cast_sub hsle
  calc
    (∑ i, ∑ j, (rowSpaceOrthogonalProjection B i j) ^ 2)
        = ∑ i, ‖p i‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hrow i
    _ = (B.rank : ℝ) := by
          rw [horth_energy, hcast] at htotal
          linarith

/-- Feng §4.3 step 3 的能量到投影残差步：若 `‖1 - B‖_F² ≤ ε² r` 且
`0 ≤ ε ≤ 1`，则 `‖P - B‖_F² ≤ ε² s`，其中 `s = rank B`。
直接复用 `frobenius_projection_decomposition`，关键是
`(1 - ε²)(r - s) ≥ 0`，由 `rank B ≤ r` 与 `ε ≤ 1` 得出。 -/
theorem proj_det_upper_of_frobenius {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (∑ i, ∑ j, ((1 - B) i j) ^ 2) ≤ ε ^ 2 * (r : ℝ)) :
    (∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2) ≤
      ε ^ 2 * (B.rank : ℝ) := by
  classical
  have hsle : B.rank ≤ r := by simpa using (Matrix.rank_le_card_width B)
  have hdecomp := frobenius_projection_decomposition B
  have hdecomp' :
      (∑ i, ∑ j, ((1 - B) i j) ^ 2) =
        ((r : ℝ) - (B.rank : ℝ)) +
          ∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2 := by
    simpa [Nat.cast_sub hsle] using hdecomp
  have hεsqle : ε ^ 2 ≤ 1 := by nlinarith
  have hdiff_nonneg : 0 ≤ (r : ℝ) - (B.rank : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hsle)
  have hmul_le : ε ^ 2 * ((r : ℝ) - (B.rank : ℝ)) ≤ (r : ℝ) - (B.rank : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right hεsqle hdiff_nonneg)
  nlinarith [hE, hdecomp', hmul_le]

/-- 与 Feng 区间互补的反向事实：`‖P - B‖_F² ≤ ε² s` 推出
`‖1 - B‖_F² ≤ ε² r` 需要 `ε ≥ 1`；在 Feng 的 `ε < 1` 区间该反向一般不成立。
此引理保留完整代数对应关系，避免在文档链里误用“双向等价”。 -/
theorem frobenius_energy_le_of_proj_residual_of_one_le {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) {ε : ℝ} (hε : 1 ≤ ε)
    (hF : (∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2) ≤
      ε ^ 2 * (B.rank : ℝ)) :
    (∑ i, ∑ j, ((1 - B) i j) ^ 2) ≤ ε ^ 2 * (r : ℝ) := by
  classical
  have hsle : B.rank ≤ r := by simpa using (Matrix.rank_le_card_width B)
  have hdecomp := frobenius_projection_decomposition B
  have hdecomp' :
      (∑ i, ∑ j, ((1 - B) i j) ^ 2) =
        ((r : ℝ) - (B.rank : ℝ)) +
          ∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2 := by
    simpa [Nat.cast_sub hsle] using hdecomp
  have hdiff_nonneg : 0 ≤ (r : ℝ) - (B.rank : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hsle)
  have hεsqge : 1 ≤ ε ^ 2 := by nlinarith
  have hmul_ge : (r : ℝ) - (B.rank : ℝ) ≤
      ε ^ 2 * ((r : ℝ) - (B.rank : ℝ)) := by
    simpa using (mul_le_mul_of_nonneg_right hεsqge hdiff_nonneg)
  nlinarith [hF, hdecomp', hmul_ge]

/-- Frobenius 范数三角步：`‖B‖_F² ≤ (1 + ε)² s`。由
`B = P - (P - B)`、`‖P‖_F² = s`、`‖P - B‖_F² ≤ ε² s` 得到。
这是 Feng §4.3 step 3 中算子范数界的 Frobenius 版本，足够驱动 det 上界。 -/
theorem frobenius_sq_le_of_proj_residual {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hF : (∑ i, ∑ j, ((rowSpaceOrthogonalProjection B - B) i j) ^ 2) ≤
      ε ^ 2 * (B.rank : ℝ)) :
    (∑ i, ∑ j, (B i j) ^ 2) ≤ (1 + ε) ^ 2 * (B.rank : ℝ) := by
  classical
  let P : Matrix (Fin r) (Fin r) ℝ := rowSpaceOrthogonalProjection B
  let R : Matrix (Fin r) (Fin r) ℝ := P - B
  let vf : Matrix (Fin r) (Fin r) ℝ → EuclideanSpace ℝ (Fin r × Fin r) :=
    fun M => WithLp.toLp 2 (fun p : Fin r × Fin r => M p.1 p.2)
  have hvf_norm_sq : ∀ M : Matrix (Fin r) (Fin r) ℝ,
      ‖vf M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
    intro M
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp [vf, Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_nonneg fun p hp => sq_nonneg _
  have hs_nonneg : 0 ≤ (B.rank : ℝ) := Nat.cast_nonneg _
  have hPsum : (∑ i, ∑ j, (P i j) ^ 2) = (B.rank : ℝ) := by
    simpa [P] using rowSpaceOrthogonalProjection_frobenius_sq B
  have hPnorm : ‖vf P‖ = Real.sqrt (B.rank : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (vf P)), hvf_norm_sq P, hPsum]
  have hRsum : (∑ i, ∑ j, (R i j) ^ 2) ≤ ε ^ 2 * (B.rank : ℝ) := by
    simpa [R, P] using hF
  have hRnorm_sq_le : ‖vf R‖ ^ 2 ≤ (ε * Real.sqrt (B.rank : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs_nonneg]
    rw [hvf_norm_sq R]
    exact hRsum
  have hRnorm : ‖vf R‖ ≤ ε * Real.sqrt (B.rank : ℝ) := by
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε0 (Real.sqrt_nonneg _))).mp hRnorm_sq_le
  have hBvec : vf B = vf P - vf R := by
    ext p
    simp [vf, R, P]
  have hBnorm_le : ‖vf B‖ ≤ (1 + ε) * Real.sqrt (B.rank : ℝ) := by
    calc
      ‖vf B‖ = ‖vf P - vf R‖ := by rw [hBvec]
      _ ≤ ‖vf P‖ + ‖vf R‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (B.rank : ℝ) + ε * Real.sqrt (B.rank : ℝ) := by
        rw [hPnorm]
        linarith [hRnorm]
      _ = (1 + ε) * Real.sqrt (B.rank : ℝ) := by ring
  have hrhs_nonneg : 0 ≤ (1 + ε) * Real.sqrt (B.rank : ℝ) := by positivity
  have hBnorm_sq_le : ‖vf B‖ ^ 2 ≤ ((1 + ε) * Real.sqrt (B.rank : ℝ)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mpr hBnorm_le
  calc
    (∑ i, ∑ j, (B i j) ^ 2) = ‖vf B‖ ^ 2 := (hvf_norm_sq B).symm
    _ ≤ ((1 + ε) * Real.sqrt (B.rank : ℝ)) ^ 2 := hBnorm_sq_le
    _ = (1 + ε) ^ 2 * (B.rank : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hs_nonneg]

/-- Frobenius 能量对子矩阵的单调性：按单射 `rows`、`cols` 取出的子矩阵，
其 Frobenius 平方和不超过原矩阵的 Frobenius 平方和。 -/
theorem submatrix_frobenius_sq_le {r s : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) (rows cols : Fin s ↪ Fin r) :
    (∑ i, ∑ j, (B (rows i) (cols j)) ^ 2) ≤ ∑ i, ∑ j, (B i j) ^ 2 := by
  classical
  have hcols : ∀ i : Fin r, (∑ j, (B i (cols j)) ^ 2) ≤ ∑ j, (B i j) ^ 2 := by
    intro i
    simpa using
      (Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ) (e := cols)
        cols.injective.injOn (by intro a ha; simp) (fun j hj => le_rfl)
        (fun j hj hnot => sq_nonneg (B i j)))
  have hrows : ∀ j : Fin r, (∑ i, (B (rows i) j) ^ 2) ≤ ∑ i, (B i j) ^ 2 := by
    intro j
    simpa using
      (Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ) (e := rows)
        rows.injective.injOn (by intro a ha; simp) (fun i hi => le_rfl)
        (fun i hi hnot => sq_nonneg (B i j)))
  calc
    (∑ i, ∑ j, (B (rows i) (cols j)) ^ 2)
        ≤ ∑ i, ∑ j, (B (rows i) j) ^ 2 :=
          Finset.sum_le_sum fun i hi => hcols (rows i)
    _ = ∑ j, ∑ i, (B (rows i) j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ∑ i, (B i j) ^ 2 := Finset.sum_le_sum fun j hj => hrows j
    _ = ∑ i, ∑ j, (B i j) ^ 2 := Finset.sum_comm

/-- Feng §4.3 step 3 的主 det 平方上界（Frobenius/AM–GM 档）：
设 `rows cols : Fin (rank B) ↪ Fin r` 选定一个 `s × s` 子块（s = rank B），
由能量假设得该子块 `det² ≤ (1 + ε)^(2s)`。满秩子块只是本引理的特例。
核心输入是 `det_sq_le_pow_sum_sq_div_card` 与前面的 Frobenius 三角步。 -/
theorem proj_det_sq_le_of_frobenius {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (rows cols : Fin B.rank ↪ Fin r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (∑ i, ∑ j, ((1 - B) i j) ^ 2) ≤ ε ^ 2 * (r : ℝ)) :
    (B.submatrix rows cols).det ^ 2 ≤ (1 + ε) ^ (2 * B.rank) := by
  classical
  let M : Matrix (Fin B.rank) (Fin B.rank) ℝ := B.submatrix rows cols
  have hF := proj_det_upper_of_frobenius B hε0 hε1 hE
  have hBf := frobenius_sq_le_of_proj_residual B hε0 hF
  have hMf : (∑ i, ∑ j, (M i j) ^ 2) ≤ ∑ i, ∑ j, (B i j) ^ 2 := by
    simpa [M] using submatrix_frobenius_sq_le B rows cols
  have hMf' : (∑ i, ∑ j, (M i j) ^ 2) ≤ (1 + ε) ^ 2 * (B.rank : ℝ) :=
    le_trans hMf hBf
  have hdet := det_sq_le_pow_sum_sq_div_card M
  have hdet' :
      M.det ^ 2 ≤ ((∑ i, ∑ j, (M i j) ^ 2) / (B.rank : ℝ)) ^ B.rank := by
    simpa [M] using hdet
  rcases Nat.eq_zero_or_pos B.rank with hzero | hpos
  · simp [hzero]
  · have hsRpos : 0 < (B.rank : ℝ) := by exact_mod_cast hpos
    have hbase : (∑ i, ∑ j, (M i j) ^ 2) / (B.rank : ℝ) ≤ (1 + ε) ^ 2 := by
      exact (div_le_iff₀ hsRpos).2 hMf'
    have hbase_nonneg : 0 ≤ (∑ i, ∑ j, (M i j) ^ 2) / (B.rank : ℝ) := by
      exact div_nonneg (Finset.sum_nonneg fun i hi =>
        Finset.sum_nonneg fun j hj => sq_nonneg (M i j)) (le_of_lt hsRpos)
    have hpow : ((∑ i, ∑ j, (M i j) ^ 2) / (B.rank : ℝ)) ^ B.rank
        ≤ ((1 + ε) ^ 2) ^ B.rank :=
      pow_le_pow_left₀ hbase_nonneg hbase B.rank
    calc
      (B.submatrix rows cols).det ^ 2 = M.det ^ 2 := by simp [M]
      _ ≤ ((∑ i, ∑ j, (M i j) ^ 2) / (B.rank : ℝ)) ^ B.rank := hdet'
      _ ≤ ((1 + ε) ^ 2) ^ B.rank := hpow
      _ = (1 + ε) ^ (2 * B.rank) := by rw [pow_mul]

/-- Feng §4.3 step 3 的最终子式上界：在能量假设下，任意选定的
`s × s` 子块（s = rank B，满秩子块为特例）满足
`|det| ≤ (1 + ε)^s`。由平方界开方得到，不引入算子范数或 Hadamard 行范数 API。 -/
theorem proj_abs_det_le_of_frobenius {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (rows cols : Fin B.rank ↪ Fin r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (∑ i, ∑ j, ((1 - B) i j) ^ 2) ≤ ε ^ 2 * (r : ℝ)) :
    |(B.submatrix rows cols).det| ≤ (1 + ε) ^ B.rank := by
  have hdet := proj_det_sq_le_of_frobenius B rows cols hε0 hε1 hE
  have hrhs_nonneg : 0 ≤ (1 + ε) ^ B.rank := pow_nonneg (by linarith) _
  have hsqeq : ((1 + ε) ^ B.rank) ^ 2 = (1 + ε) ^ (2 * B.rank) := by
    rw [← pow_mul, Nat.mul_comm]
  exact abs_le_of_sq_le_sq (by simpa [hsqeq] using hdet) hrhs_nonneg

end

end GoldbachATG

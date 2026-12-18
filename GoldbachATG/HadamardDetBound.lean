/-
  HadamardDetBound.lean
  ====================
  经典 Hadamard 行列式不等式（det² ≤ 各行 L2 范数平方之积）的形式化。

  本模块只用 Mathlib，不引入任何外部假设，公理仅标准三（propext /
  Classical.choice / Quot.sound），无占位声明。

  构造路径（Gram-Schmidt）：
    1. 把矩阵 A 的行看成欧氏空间 E = EuclideanSpace ℝ (Fin n) 的向量族 f。
    2. Mathlib 现成的 InnerProductSpace.gramSchmidtOrthonormalBasis_det 给出
       正交规范基 b 下 b.toBasis.det f = ∏ ⟪b i, f i⟫。
    3. 标准正交基下同一向量族的行列式就是 A.det（逐项 inner = 坐标，转置不改变 det）。
    4. 两个正交规范基之间的变换矩阵是正交矩阵，其 det 绝对值为 1。
       由 det_mul_det 得 |det A| = |∏ ⟪b i, f i⟫|。
    5. Cauchy-Schwarz（abs_real_inner_le_norm）+ ‖b i‖ = 1 给每个因子 ≤ ‖f i‖。
    6. 平方后把 ‖f i‖² 还原成逐行平方和（PiLp 坐标），收尾。

  诚实边界：这是 det 上界工具链的加强（严强于 DetUpper 的 AM-GM 版），
  本身不提供哥德巴赫正性证明，也不触碰 ForwardInput.bridge。
-/
import Mathlib

open scoped BigOperators

namespace GoldbachATG

noncomputable section

/-- 欧氏空间坐标的平方和等于范数平方。 -/
lemma euc_norm_sq_eq_sum_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp

/-- 标准基向量与任意向量的内积等于该向量的对应坐标。 -/
lemma euc_inner_basis_left {n : ℕ} (i j : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i) (WithLp.toLp 2 (A j)) = A j i := by
  rw [EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct]

/-- 任意向量与标准基向量的内积等于该向量的对应坐标。 -/
lemma euc_inner_basis_right {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    inner ℝ (b i) ((EuclideanSpace.basisFun (Fin n) ℝ) j) = (b i).ofLp j := by
  rw [EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct]

/-- 标准正交基下行向量族的行列式等于原矩阵行列式。 -/
lemma det_euc_std_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun i => WithLp.toLp 2 (A i)) = A.det := by
  rw [Module.Basis.det_apply]
  have hm : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
      (fun i => WithLp.toLp 2 (A i)) = A.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr (WithLp.toLp 2 (A j))) i = A j i
    have h := OrthonormalBasis.repr_apply_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      (WithLp.toLp 2 (A j)) i
    rw [← euc_inner_basis_left i j A]
    simpa using h
  rw [hm, Matrix.det_transpose]

/-- 两个正交规范基之间的变换行列式绝对值为 1。 -/
lemma abs_det_orthonormal_change {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    |b.toBasis.det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis| = 1 := by
  rw [Module.Basis.det_apply]
  let M : Matrix (Fin n) (Fin n) ℝ :=
    b.toBasis.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change |M.det| = 1
  have hMij (i j : Fin n) : M i j = (b i).ofLp j := by
    change (b.toBasis.repr ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i = (b i).ofLp j
    have h := OrthonormalBasis.repr_apply_apply b
      ((EuclideanSpace.basisFun (Fin n) ℝ) j) i
    rw [← euc_inner_basis_right b i j]
    simpa using h
  have hMM : M * M.transpose = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    change ∑ j : Fin n, M i j * M k j = (1 : Matrix (Fin n) (Fin n) ℝ) i k
    simp_rw [hMij]
    rw [Matrix.one_apply]
    have hinner : inner ℝ (b k) (b i) = ∑ j : Fin n, (b i).ofLp j * (b k).ofLp j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [← hinner]
    rw [(orthonormal_iff_ite.mp b.orthonormal) k i]
    simp [eq_comm]
  have hdetmul : M.det * M.transpose.det = (1 : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [← Matrix.det_mul, hMM]
  rw [Matrix.det_transpose, Matrix.det_one] at hdetmul
  have habs : |M.det| * |M.det| = 1 := by
    have hh := congrArg abs hdetmul
    simpa [abs_mul] using hh
  nlinarith [abs_nonneg M.det]

/-- 行列式绝对值不超过各行欧氏范数之积。 -/
lemma abs_det_le_prod_row_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i : Fin n, ‖WithLp.toLp 2 (A i)‖ := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have hchange : |b.toBasis.det b0.toBasis| = 1 := abs_det_orthonormal_change b
  have hstd : b0.toBasis.det f = A.det := det_euc_std_basis A
  have hmat : b.toBasis.toMatrix f =
      b.toBasis.toMatrix (b0.toBasis : Fin n → EuclideanSpace ℝ (Fin n)) * b0.toBasis.toMatrix f := by
    rw [Module.Basis.toMatrix_mul_toMatrix]
  have hdetrel : b.toBasis.det f = b.toBasis.det b0.toBasis * A.det := by
    rw [← hstd]
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply]
    rw [hmat, Matrix.det_mul]
  have hgs := InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim f
  have hrel : b.toBasis.det b0.toBasis * A.det = ∏ i : Fin n, inner ℝ (b i) (f i) :=
    hdetrel.symm.trans hgs
  have habs : |A.det| = |∏ i : Fin n, inner ℝ (b i) (f i)| := by
    have hh := congrArg abs hrel
    rw [abs_mul, hchange, one_mul] at hh
    exact hh
  rw [habs]
  rw [Finset.abs_prod]
  gcongr with i
  calc
    |inner ℝ (b i) (f i)| ≤ ‖b i‖ * ‖f i‖ := abs_real_inner_le_norm _ _
    _ = 1 * ‖f i‖ := by rw [b.orthonormal.norm_eq_one i]
    _ = ‖f i‖ := one_mul _

/-- Hadamard 行列式不等式：det² 不超过各行平方和之积。 -/
theorem abs_det_sq_le_prod_row_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  have h := abs_det_le_prod_row_norm A
  have hsq : |A.det| ^ 2 ≤ (∏ i : Fin n, ‖WithLp.toLp 2 (A i)‖) ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg _))).mpr h
  rw [sq_abs] at hsq
  calc
    A.det ^ 2 ≤ (∏ i : Fin n, ‖WithLp.toLp 2 (A i)‖) ^ 2 := hsq
    _ = ∏ i : Fin n, (‖WithLp.toLp 2 (A i)‖) ^ 2 := by
      rw [Finset.prod_pow]
    _ = ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
      apply Finset.prod_congr rfl
      intro i hi
      simpa using euc_norm_sq_eq_sum_sq (WithLp.toLp 2 (A i))

end

end GoldbachATG

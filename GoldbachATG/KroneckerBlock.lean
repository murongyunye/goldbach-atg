/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG
import GoldbachATG.TensorBlockIso

open scoped BigOperators Kronecker
open Matrix

/-!
# KroneckerBlock

联合任务书 Part B / Step 1 的多共享指标 Kronecker 推广（承接 `TensorBlockIso` 的单指标形态）：

* `kronecker_frobenius_sq`：两矩阵 Kronecker 积的元素平方和 = 各因子元素平方和之积
  `∑ ∑ (A ⊗ₖ B)² = (∑ ∑ A²)·(∑ ∑ B²)`。这是 Step 2 归一化 `‖Y‖²_F` 在张量积下的乘法性。
* `kron_submatrix_constRow_eq_one`：两个共享指标展平 `diagMat A₁ B₁ d₁ ⊗ₖ diagMat A₂ B₂ d₂`
  在「常值行 × 常值列」子矩阵上恰是 `I_{d₁·d₂}`——不同块互不重叠，推广单指标的 `I_d` 结构。
* `kron_submatrix_constRow_rank`：该子块秩 = `d₁·d₂`（= `r₁·r₂`），即多指标展平秩为各指标之积。
* `kron_frobenius_sq_eq_prod`：两个 diagMat 张量积的 Frobenius 平方和 = `d₁·d₂`；
  与子块秩 `d₁·d₂` 一致，给出 Step 2 中 `‖Y‖²_F = r` 的归一化关系（双指标版本）。

本文件不含 `sorry`，不新增公理，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
-/

namespace GoldbachATG

/-! ## 1. Kronecker 积的 Frobenius 平方乘法性 -/

/-- 两矩阵 Kronecker 积的元素平方和 = 各因子元素平方和之积。
    这是 Frobenius 范数在 Kronecker 积下的乘法性（平方版本，纯求和恒等式）。 -/
theorem kronecker_frobenius_sq {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (A : Matrix ι κ ℝ) (B : Matrix ι' κ' ℝ) :
    (∑ i : ι × ι', ∑ j : κ × κ', ((A ⊗ₖ B) i j)^2) =
      (∑ i : ι, ∑ j : κ, (A i j)^2) *
        (∑ i : ι', ∑ j : κ', (B i j)^2) := by
  calc
    (∑ i : ι × ι', ∑ j : κ × κ', ((A ⊗ₖ B) i j)^2)
        = ∑ i1 : ι, ∑ i2 : ι', ∑ j1 : κ, ∑ j2 : κ',
            (A i1 j1)^2 * (B i2 j2)^2 := by
              simp [Fintype.sum_prod_type, pow_two, mul_left_comm, mul_comm]
    _ = ∑ i1 : ι, ∑ j1 : κ, ∑ i2 : ι', ∑ j2 : κ',
            (A i1 j1)^2 * (B i2 j2)^2 := by
              congr 1
              ext i1
              rw [Finset.sum_comm]
    _ = (∑ i : ι, ∑ j : κ, (A i j)^2) *
          (∑ i : ι', ∑ j : κ', (B i j)^2) := by
              symm
              rw [Finset.sum_mul]
              simp_rw [Finset.sum_mul, Finset.mul_sum]

/-! ## 2. 双共享指标的常值子块 = 单位阵 -/

/-- 两个共享指标展平 `diagMat A₁ B₁ d₁ ⊗ₖ diagMat A₂ B₂ d₂`
    在（常值行 × 常值列）子矩阵上恰是单位阵 `I_{d₁·d₂}`。
    由 `kroneckerMap_submatrix_submatrix` 与单指标的 `I_d` 结构联合得到。 -/
theorem kron_submatrix_constRow_eq_one (A₁ B₁ A₂ B₂ : Type*)
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (d₁ d₂ : ℕ) :
    ((diagMat A₁ B₁ d₁) ⊗ₖ (diagMat A₂ B₂ d₂)).submatrix
        (Prod.map (constRow A₁) (constRow A₂))
        (Prod.map (constRow B₁) (constRow B₂)) =
      (1 : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℝ) := by
  rw [← kroneckerMap_submatrix_submatrix]
  rw [diagMat_submatrix_constRow_eq_one, diagMat_submatrix_constRow_eq_one]
  exact one_kronecker_one

/-- 上述常值子块的秩 = `d₁·d₂`，即两共享指标展平秩为各展平秩之积。 -/
theorem kron_submatrix_constRow_rank (A₁ B₁ A₂ B₂ : Type*)
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (d₁ d₂ : ℕ) :
    Matrix.rank (((diagMat A₁ B₁ d₁) ⊗ₖ (diagMat A₂ B₂ d₂)).submatrix
        (Prod.map (constRow A₁) (constRow A₂))
        (Prod.map (constRow B₁) (constRow B₂))) = d₁ * d₂ := by
  rw [kron_submatrix_constRow_eq_one]
  simp

/-! ## 3. Frobenius 归一化：‖diagMat ⊗ diagMat‖²_F = d₁·d₂ -/

/-- 两个共享指标展平的 Kronecker 积，其元素平方和 = `d₁·d₂`。
    结合 `kronecker_frobenius_sq` 与单指标的 `diagMat_frobenius_sq`，
    恰等于子块秩 `d₁·d₂`——即 Step 2 中 `‖Y‖²_F = r` 的归一化关系（双指标版本）。 -/
theorem kron_frobenius_sq_eq_prod (A₁ B₁ A₂ B₂ : Type*)
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (d₁ d₂ : ℕ) :
    (∑ i : (A₁ → Fin d₁) × (A₂ → Fin d₂),
       ∑ j : (B₁ → Fin d₁) × (B₂ → Fin d₂),
        (((diagMat A₁ B₁ d₁) ⊗ₖ (diagMat A₂ B₂ d₂)) i j)^2) = d₁ * d₂ := by
  rw [kronecker_frobenius_sq]
  rw [diagMat_frobenius_sq, diagMat_frobenius_sq]

end GoldbachATG

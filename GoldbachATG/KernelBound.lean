/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# KernelBound — 定量核空间步

Feng《Arithmetic Tensor Geometry and the Cost of Sharing Information》(arXiv:2612.21913)
§4.3 的 step 1：若 B = Z + G（两站误差模型），则 rank B ≥ (1 − ε²)·r。
其机制是一个纯线性代数事实：**核空间每维由一份单位能量支付**。

本模块把这个机制形式化为独立引理：设 L 是 r×r 实矩阵，Frobenius 能量
∑_{i,j} Lᵢⱼ² ≤ C。令 B = 1 − L。则

* ker(B) 的维数 d 满足 d ≤ C（**能量预算**）；
* 结合秩—零化度 d + rank B = r，得 r − C ≤ rank B。

证明机制：ker(B) 上 B 恒等，故 L x = x；取 ker(B)（经 ℓ² 等距嵌入）的
标准正交基 {u₁,…,u_d}，每个 ‖u_i‖ = 1 给出 ‖L x_i‖² = 1；对每一行做
Bessel 不等式 ∑_i ⟪u_i, L_j⟫² ≤ ‖L_j‖² = ∑_k L_jk²，再对行求和交换即
∑_i ‖L x_i‖² = d ≤ ∑_{j,k} L_jk² ≤ C。

对应文献精化界：rank B ≥ (1 − ε²)·r 中 (1 − ε²)·r = r − ε²·r，
此处 C 扮演 ε²·r（‖L‖_F² ≤ ε²·r 的特例）。
-/

open scoped Matrix

namespace GoldbachATG

/-- **定量核空间步（能量预算）**：设 `L : Matrix (Fin r) (Fin r) ℝ` 的
Frobenius 能量 `∑ i, ∑ j, L i j ^ 2 ≤ C`。则 `1 - L` 的秩至少为
`r - C`（实数意义）。

机制：`ker (1 - L)` 的维数 `d` 由 `d` 个单位正交向量的能量 `‖L x_i‖² = 1`
支付；逐行 Bessel 把这 `d` 份能量放进预算 `C`；秩—零化度收尾。 -/
theorem rank_sub_one_ge_of_energy {r : ℕ} (L : Matrix (Fin r) (Fin r) ℝ) (C : ℝ)
    (hE : ∑ i, ∑ j, L i j ^ 2 ≤ C) :
    ((Fintype.card (Fin r) : ℝ) - C) ≤ ((1 - L).rank : ℝ) := by
  classical
  set B : Matrix (Fin r) (Fin r) ℝ := 1 - L with hBdef
  set K' : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    (B.mulVecLin.ker).map (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap with hK'
  set d := Module.finrank ℝ ↥K' with hd
  -- ① 维数账：B.rank + d = r
  have hdk : Module.finrank ℝ ↥(B.mulVecLin.ker) = d := by
    rw [hd, hK', LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm]
  have hrk : (B.rank : ℕ) + d = Fintype.card (Fin r) := by
    have h1 := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, hdk, Module.finrank_pi ℝ] at h1
    exact h1
  -- ② 核的标准正交基（ℓ² 嵌入像）
  set KB := stdOrthonormalBasis ℝ ↥K' with hKB
  set u : Fin d → EuclideanSpace ℝ (Fin r) :=
    fun i => ((KB i : ↥K') : EuclideanSpace ℝ (Fin r)) with hu
  have hone : Orthonormal ℝ u := by
    constructor
    · intro i
      simp only [hu]
      rw [Submodule.norm_coe]
      exact KB.orthonormal.norm_eq_one i
    · intro i j hij
      simp only [hu]
      rw [← Submodule.coe_inner]
      exact KB.orthonormal.inner_eq_zero hij
  -- ③ 核向量上 L 恒等：L x = x（x_i := (u i).ofLp）
  have hzero : ∀ i, B.mulVec ((u i).ofLp) = 0 := by
    intro i
    have hmem : ((KB i : ↥K') : EuclideanSpace ℝ (Fin r)) ∈ K' := Submodule.coe_mem _
    obtain ⟨y, hy, hfl⟩ := Submodule.mem_map.mp hmem
    have h2 : (u i).ofLp = y := by
      simp only [hu]
      rw [← hfl, LinearEquiv.coe_toLinearMap, WithLp.coe_symm_linearEquiv, WithLp.toLp_ofLp]
    rw [h2, ← Matrix.mulVecLin_apply]
    exact LinearMap.mem_ker.mp hy
  have hLeq : ∀ (i : Fin d) (k : Fin r), (L *ᵥ (u i).ofLp) k = (u i).ofLp k := by
    intro i k
    have h0 := congrFun (hzero i) k
    rw [hBdef, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  -- ④ 单位能量：∑_j (L x_i)²_j = ‖x_i‖² = 1
  have hunit : ∀ i, ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 = (1 : ℝ) := by
    intro i
    have hnorm : ‖u i‖ ^ 2 = ∑ j, ((u i).ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ => by simp only [Real.norm_eq_abs, sq_abs]
    have h2 : ‖u i‖ ^ 2 = 1 := by
      simp only [hu]
      rw [Submodule.norm_coe, KB.orthonormal.norm_eq_one, one_pow]
    have h1 : ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 = ∑ j, ((u i).ofLp j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hLeq i j]
    rw [h1, ← hnorm, h2]
  -- ⑤ 逐行 Bessel：∑_i ⟪u_i, L_j⟫² ≤ ∑_k L_jk²
  have hrow : ∀ j : Fin r,
      ∑ i, (inner ℝ (u i) (WithLp.toLp 2 (fun k => L j k))) ^ 2 ≤ ∑ k, L j k ^ 2 := by
    intro j
    have hb := hone.sum_inner_products_le
      (s := Finset.univ) (x := (WithLp.toLp 2 (fun k => L j k) : EuclideanSpace ℝ (Fin r)))
    simp only [Real.norm_eq_abs, sq_abs] at hb
    have hnorm2 :
        ‖(WithLp.toLp 2 (fun k => L j k) : EuclideanSpace ℝ (Fin r))‖ ^ 2 = ∑ k, L j k ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun k _ => by simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm2] at hb
    exact hb
  -- ⑥ 能量预算：d ≤ C
  have hsum : ∑ i, ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 = (d : ℝ) := by
    have h3 : ∑ i, ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 = ∑ i : Fin d, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ => hunit i
    rw [h3]
    simp
  have hbound : ∑ i, ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 ≤ C := by
    calc ∑ i, ∑ j, (L *ᵥ (u i).ofLp) j ^ 2 = ∑ j, ∑ i, (L *ᵥ (u i).ofLp) j ^ 2 := Finset.sum_comm
      _ ≤ ∑ j, ∑ k, L j k ^ 2 := Finset.sum_le_sum fun j _ => hrow j
      _ ≤ C := hE
  have hdE : (d : ℝ) ≤ C := by
    rw [← hsum]
    exact hbound
  -- ⑦ 收尾：r − C ≤ rank B
  rw [Fintype.card_fin]
  have h2' : (B.rank : ℝ) + (d : ℝ) = (r : ℝ) := by
    have h2 := hrk
    rw [Fintype.card_fin] at h2
    exact_mod_cast h2
  linarith [h2', hdE]

end GoldbachATG

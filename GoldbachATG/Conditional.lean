/-
Copyright (c) 2026 murongyunye and contributors
SPDX-License-Identifier: Apache-2.0
-/
import GoldbachATG
import GoldbachATG.GranularRigidity
import GoldbachATG.ModRigidity

/-!
# Conditional — 外部假设接口 × ATG 方法的条件形式化

ATG 方法（格点相图、模同余刚性、粒度吸附、割秩界）是本仓库的本地贡献；
强哥德巴赫的最终推进需要数论深水区的结果（素数分布、GRH 类密度估计）。
本模块把这类**外部已证结论**以显式假设接口的形式引入：

* `densityHyp δ`：表示数密度下界 `goldbachCount n ≥ δ·n / (log n)²`
  （GRH **单独只给例外集上界** `E(X) ≪ X^(1/2+ε)`，不足以逐点推出此式；
  该全称下界需额外谱假设——Li–Liu 2026 Hypothesis S 或零对关联假设 PC，
  见 `docs/BRIDGE-PREREQUISITES-ANALYSIS.md`；有限 n 由数值验证覆盖；
  singular series 主项启发式给出 δ ≈ 2C₂ ≈ 1.32）。

引入方式刻意采用**假设参数**而非 `axiom` 命令：所有定理在实例化假设后
才为真，公理审计保持 `[propext, Classical.choice, Quot.sound]`，
与 Goldbach-Proofs 社区「允许 import `ResearchSupport.GRH` 五定理」的
实践兼容——将来替换为具体 import 即可去假设化。

三个方向的拼接：

1. **条件强哥德巴赫**：`densityHyp δ` + `δ > 0` ⇒ 每个 `n ≥ 4` 是素数和
   （`StrongGoldbach` 的条件形式）——外部密度假设承担全部数论重量。
2. **条件割秩界（贴近侧）**：密度假设 + 粒度吸附刚性 ⇒ 任何带格点分解
   且贴近展平的近似的格点部分秩 `R ≥ δ·n/(log n)²`。
3. **条件割秩界（同余侧）**：密度假设 + 模 `2^q` 同余刚性 ⇒ 同式。

方向 2/3 是 ATG 方法独有的结论：**不需要**假设 `A` 本身是展平——
刚性定理只要求近似落在格点分解的相图区域内，密度假设只用于把
`goldbachCount n` 从外部信息变成显式下界。
-/

namespace GoldbachATG

/-! ## 1. 密度假设接口 -/

/-- **密度假设接口**（外部已证结果的引入点）：存在绝对常数 `δ > 0` 使
每个 `n ≥ 4` 的有序 Goldbach 表示数满足 `goldbachCount n ≥ δ·n/(log n)²`。

GRH 单独只给例外集上界 `E(X) ≪ X^(1/2+ε)`，不足以推出对每个偶数成立的正密度下界；
当前公开文献中该全称下界需额外谱假设（Li–Liu 2026 的 Hypothesis S）或零对关联假设 PC，
详见 `docs/BRIDGE-PREREQUISITES-ANALYSIS.md`。有限 n 由数值验证覆盖；
启发式（singular series 主项 `2·C₂`）给出 δ ≈ 1.32。 -/
def densityHyp (δ : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → δ * n / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ)

/-- 密度假设的直接实例化（包装便于组合）。 -/
theorem goldbachCount_ge_of_density {δ : ℝ} (hδ : densityHyp δ) {n : ℕ} (h4 : 4 ≤ n) :
    δ * n / (Real.log n) ^ 2 ≤ (goldbachCount n : ℝ) :=
  hδ n h4

/-- 密度假设 ⇒ 展平秩的下界（ℝ 层）：`goldbachFlatten n` 的秩就是
`goldbachCount n`，故密度假设直接变成秩下界。 -/
theorem rank_flatten_ge_of_density {δ : ℝ} (hδ : densityHyp δ) {n : ℕ} (h4 : 4 ≤ n) :
    δ * n / (Real.log n) ^ 2 ≤ ((Matrix.rank (goldbachFlatten n) : ℕ) : ℝ) := by
  rw [← goldbachCount_eq_rank]
  exact goldbachCount_ge_of_density hδ h4

/-! ## 2. 条件强哥德巴赫 -/

/-- **条件强哥德巴赫**：密度假设 + `δ > 0` ⇒ 每个 `n ≥ 4` 是两素数之和。
证明链：密度下界为正 ⇒ `goldbachCount n > 0` ⇒ `goldbachConv n > 0`
⇒ 存在素数对见证（`goldbachConv_pos_iff_exists`）⇒ `IsGoldbachSum n`。
全部数论重量由外部假设承担；本地只做接口拼接。 -/
theorem goldbach_of_density {δ : ℝ} (hδpos : 0 < δ) (hδ : densityHyp δ)
    {n : ℕ} (h4 : 4 ≤ n) : IsGoldbachSum n := by
  have h1n : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) h4
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h4)
  have hlogpos : (0 : ℝ) < Real.log n :=
    Real.log_pos (Nat.cast_lt.mpr h1n)
  have hdivpos : (0 : ℝ) < δ * n / (Real.log n) ^ 2 :=
    div_pos (mul_pos hδpos hnpos) (pow_pos hlogpos 2)
  have hcnt : 0 < goldbachCount n :=
    Nat.cast_pos.mp (lt_of_lt_of_le hdivpos (hδ n h4))
  have hconv : 0 < goldbachConv n := by
    rw [goldbachConv_eq_goldbachCount]
    exact hcnt
  obtain ⟨p, hp, hpp, hqp⟩ := (goldbachConv_pos_iff_exists n).mp hconv
  exact ⟨p, n - p, hpp, hqp, by have := Finset.mem_range.mp hp; omega⟩

/-- **条件 `StrongGoldbach`**：密度假设 + `δ > 0` ⇒ 强哥德巴赫猜想。
这是本路线的条件主定理：把猜想归约为单一密度假设，而该假设可由
GRH（外部已证）或渐近密度理论（部分已证）承担。 -/
theorem strongGoldbach_of_density {δ : ℝ} (hδpos : 0 < δ) (hδ : densityHyp δ) :
    StrongGoldbach := fun _n h4 _ => goldbach_of_density hδpos hδ h4

/-! ## 3. 条件割秩界（ATG 刚性 × 外部密度） -/

/-- **条件割秩界（贴近侧）**：若近似矩阵 `L` 带格点分解
`L = Zi/2^b + 2^q·Ki`（`q ≥ 1`）且平方 Frobenius 距离展平 `< 1`，
则密度假设给出格点部分秩下界
`δ·n/(log n)² ≤ R`。
证明：粒度吸附刚性（`goldbachCount_le_grid_rank_of_close`）给
`goldbachCount n ≤ R`，密度假设给 `δ·n/(log n)² ≤ goldbachCount n`，
两式拼接。 -/
theorem R_ge_of_density_of_close (n : ℕ) {δ : ℝ} (hδ : densityHyp δ) (h4 : 4 ≤ n)
    {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j, (L i j : ℝ) =
      (Zi i j : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) * (Ki i j : ℝ))
    (hclose : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((L i j : ℝ) - goldbachFlatten n i j) ^ 2 < 1)
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) :=
  (hδ n h4).trans
    (Nat.cast_le.mpr
      (goldbachCount_le_grid_rank_of_close n hq L Zi Ki hA hclose hrank))

/-- **条件割秩界（同余侧）**：若近似矩阵 `L` 带格点分解且素数行子块与
展平模 `2^q` 同余（`q ≥ 1`），则密度假设给出格点部分秩下界
`δ·n/(log n)² ≤ R`。
同余刚性不需要贴近性假设——比贴近侧覆盖更大的相图区域。 -/
theorem R_ge_of_density_of_modCongr (n : ℕ) {δ : ℝ} (hδ : densityHyp δ) (h4 : 4 ≤ n)
    {b q R : ℕ} (hq : 0 < q)
    (L Zi Ki : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ i j : Fin (n + 1), ((L i j : ℤ) : ℚ)
      = ((Zi i j : ℤ) : ℚ) / ((2 ^ b : ℕ) : ℚ)
        + ((2 ^ q : ℕ) : ℚ) * ((Ki i j : ℤ) : ℚ))
    (hcong : ∀ i j : PIdx n,
      (L ↑i ↑j : ZMod (2 ^ q)) = (flattenInt n ↑i ↑j : ZMod (2 ^ q)))
    (hrank : Matrix.rank (Zi.map (fun z => (z : ℚ))) ≤ R) :
    δ * n / (Real.log n) ^ 2 ≤ (R : ℝ) :=
  (hδ n h4).trans
    (Nat.cast_le.mpr
      (goldbachCount_le_grid_rank_of_modCongr n hq L Zi Ki hA hcong hrank))

end GoldbachATG

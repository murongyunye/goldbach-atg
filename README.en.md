# goldbach-atg

> Language: **English** | [中文](README.md)

A Lean 4 + Mathlib formalization of Goldbach's conjecture from the perspective of **Arithmetic Tensor Geometry (ATG)**: 80 submodules (80 `.lean` files under `GoldbachATG/`, plus the root module `GoldbachATG.lean`, 81 files in total), all theorems with zero `sorry`.
The theory chain's axiom audit shows dependence only on the standard three axioms `[propext, Classical.choice, Quot.sound]`; 9 additional finite numerical verification declarations use `native_decide` (oracle computation checks, not part of the theory chain, classified separately — see "Axiom Audit").

**Honest boundary**: the strong Goldbach conjecture remains an open problem. This repository is verifiable formal progress (structured perturbations, modular congruence rigidity, error budgets, and phase-map partitioning), not a complete proof. All original proofs are independent — nothing is transplanted or renamed from external work.

## Build

```pwsh
# Windows (this repository's development environment)
$env:DOTNET_EnableDiagnostics = "0"
.\.toolchain\lean-4.37.0-windows\bin\lake.exe build GoldbachATG
# or the generic path
lake build GoldbachATG
```

Dependencies: Lean 4.37.0 stable (see `lean-toolchain`, commit `8ace68f`) and mathlib4 @ `435c53e` (see `lakefile.toml`). The first build fetches and compiles mathlib (allow roughly 8 GB of disk space and a sizable amount of time).

## Core idea

Treat the indicator function of prime pairs as a tensor over two information sites, "parity + translated mirror". The flattened matrix `goldbachFlatten n` (1 at prime pairs) has structure: its prime-row sub-block is the mirror permutation block `permBlockInt`. Any dyadic grid approximation of the flattening, `A = Zi/2^b + 2^q·Ki` (an integer-matrix decomposition), is constrained by three layers of rigidity, yielding either a lower bound for `goldbachCount n` (the prime-pair count) or a counterexample verdict:

1. **Closeness rigidity** (GranularRigidity): if the squared Frobenius distance between `A` and the flattening is < 1 and `q ≥ 1`, then the decomposition must equal the flattening itself, and `goldbachCount n ≤ R` (unconditional, no spectral hypothesis needed).
2. **Modular congruence rigidity** (ModRigidity): if the prime-row sub-block is congruent to the flattening sub-block mod `2^q`, then the determinant is nonzero, giving the same lower bound.
3. **Open region** (OpenRegion): the phase-map region where all three rigidity premises fail is nonempty, and the rigidity lower bound fails there (an explicit counterexample instance).

The error budget `goldbachCount n ≤ R + K` (ErrorTradeoff/BudgetTight) is attained with equality on instances: `R` is the "stable rank" budget and `K` the perturbation-rank budget; the phase-map synthesis (PhaseMap) gives the complete map and refined bounds for three rigidity partitions × two budgets.

## Module map

**Definitions and flattening foundations**
- `GoldbachATG.lean` — exact definitions of the conjectures (strong binary / weak ternary / Chen's 1+2), the counting function, and the flattening matrix
- `Convolution.lean` — convolution and the prime-pair indicator
- `Rank.lean` — `goldbachRowSet` / `goldbachCount` / the prime-row set
- `Unordered.lean` — unordered pairs and symmetrization
- `LocalSupport.lean` — the mirror map `mirror` and local support
- `Spectral.lean` — `flattenInt` (integer flattening) and rank identities
- `RobustCutRank.lean` — robust cut rank
- `GridGoldbach.lean` — grid decomposition and counting upper bounds

**Determinant bounds and divisibility rigidity**
- `DetUpper.lean` — the AM–GM determinant upper bound
- `DetLower.lean` — self-contained determinant row splitting and divisibility lower bounds (2-exponent bookkeeping)
- `RankBound.lean` — rank lower bounds (det lower bound × det upper bound)
- `DivisibleRank.lean` — mirror permutation blocks, ℤ/2^q perturbation rigidity, lattice phase-map theorems

**Instances and tightness**
- `GridInstance.lean` — single-point perturbation instance: rank = goldbachCount exactly
- `ErrorTradeoff.lean` — the error budget `goldbachCount n ≤ R + K`
- `BudgetTight.lean` / `BudgetTightGeneral.lean` — budget-bound equality instances (general prime-row splits)
- `ZeroSlice.lean` — the Zi = 0 slice: all three rigidity premises fail, q may be 0
- `OpenRegion.lean` — explicit counterexample that the open region is nonempty

**Perturbations and rigidity**
- `DiagPerturb.lean` — diagonal perturbations
- `ModRigidity.lean` — mod 2^q congruence rigidity
- `GranularRigidity.lean` — lattice adhesion (closeness < 1)
- `SpectralPerturb.lean` — similarity invariance of structured perturbations `U·(diagonal d + c·1)·U⁻¹`
- `SpectralPerturbInt.lean` — integral-domain criterion combined with mod 2^q congruence
- `MultiPointPerturb.lean` — multi-point perturbation kernel-space rigidity
- `CongrUnit.lean` — congruence rigidity generalized to unit-multiple baselines
- `MirrorDecomp.lean` — ±1 eigenspace decomposition of the mirror involution `mirrorP` (`range(1+P)` and `range(1−P)` as complementary direct sum, rank-sum identity); a spectral-decomposition tool for permutation blocks
- `KernelBound.lean` — the quantitative kernel-space step (energy-payment Bessel argument)
- `CauchyPrice.lean` — full rank of the prime Cauchy matrix `(1/(p+q))` (polynomial kernel argument) + the exact identity ab-cut flattening rank = |image f|
- `SharedLabel.lean` — projection-cardinality spectrum of Goldbach support + `a_S = m/n² < 1`: the shared-label diagonal-product support condition fails
- `SingularSeries.lean` — positivity of the finite Hardy–Littlewood singular series + a separation theorem: "positivity of the main term ≠ positivity of the count"

**Phase maps and synthesis**
- `PhaseMap.lean` — synthesis of three rigidity partitions × two budgets, and refined bounds
- `Implications.lean` — implications among rigidity conclusions
- `AlphaLeakage.lean` — distinct first primes split into Goldbach rank and semiprime rows, with a smaller factor bound for 1+1.75.
- `EvenPointwise.lean`, `ReflectedDivisor.lean`, `UnitProgressions.lean` — Mangoldt correlation caps, divisor splitting and unit restrictions.
- `CubicObstruction.lean`, `RoughWindowRank.lean` — cubic obstruction in one residue class, fifth-root cap for a masked sum only, and a weighted central rank bound. Pointwise positivity remains open.
- `Conditional.lean` — `densityHyp δ` is a lower bound only for **even** `n ≥ 4`. Pointwise callers now supply `he : Even n` after `h4 : 4 ≤ n`. A positive density bound remains an assumption.
- `DensityBoundary.lean` and `AsymptoticAnalyticBridge.lean` — `AnalyticEventuallyInput.cutoff` starts the even tail. `EventuallyFiniteVerifier h` checks only even integers in `[4, h.cutoff)` for the same δ supplied by the bridge. See the [regression tests](tests/DensityParity.lean).
- `ForwardReduction.lean` — forward-reduction skeleton: `0 < goldbachCount n ↔ 0 < rank (ℚ-cast (flattenInt n))`, making the missing "analytic input ⇒ rank ≥ 1" bridge an explicit `ForwardInput` structure field (a non-circular interface), and giving `StrongGoldbach ↔ rank-positive for all n`
- `WeightedBridge.lean` — weighted bridge: connecting external circle-method results to the ATG rank world — `rank_pos_of_logCorr_pos` (positivity of a weighted logarithmic convolution ⇒ flattening rank > 0, non-circular), `logCorrForwardInput` (a `ForwardInput` instance taking `0 < goldbachLogCorr n` as input), `ArcDecomposition` + `rank_pos_eventually_of_arc_bounds` (compressing a major-arc `c·n` lower bound and a minor-arc `−(c/2)n` lower bound into rank positivity for all sufficiently large even numbers; the gap sits exactly in the external analytic statement "minor-arc saving")
- `ExceptionalSet.lean` — exceptional-set interface: `goldbachExceptions X` (the set of even numbers up to X with no Goldbach representation), `exceptionHyp θ` (E(X) ≤ X^θ, the input GRH can genuinely supply, θ = 1/2 + ε), `rank_pos_iff_not_mem_exceptions` (an even number in range is non-exceptional ⇔ flattening rank > 0, unconditional), `goldbachExceptions_empty_iff_strong` (empty exceptional set ⇔ strong Goldbach); connects GRH exceptional-set bounds to the ATG rank world and corrects the overclaim "GRH ⇒ density lower bound everywhere"
- `GRHPlusSBridge.lean` — the GRH + Hypothesis S conditional bridge (Li–Liu route): `AnalyticDensityInput` (an external analytic input package, `bridge : GRH → S → {δ // 0<δ ∧ densityHyp δ}`), `strongGoldbach_of_analytic` (external GRH+S ⇒ StrongGoldbach), `forwardInput_of_analytic` (loading external input into the ForwardInput bridge), `gridRank_ge_of_analytic_close/modCongr` (adding ATG rigidity to get lattice rank lower bounds); does not prove GRH/S/the conjecture, only fixes the interface and connects it to the ATG rank world
- `OpenRegionUnbounded.lean` — generalization of the open-region counterexample: `openRegion_unbounded` (for any n with a Goldbach representation, ∃ b≥1, q≥1, Ki≠0 satisfying decomposition + non-closeness + `rank(Zi)≤0<goldbachCount n`, all three rigidity premises failing), `openRegion_not_modCongr` (prime rows non-congruent in ZMod 2), `forwardInput_of_openRegion` (loading open-region arithmetic input into ForwardInput, with the bridge coming from ATG itself); proves the open region has no lower bound and the bridge must be supplied by external input
- `TightBudgetLink.lean` — generalization of error-budget equality: `tight_budget_rank_equality` (for any n there exist Zi, Ki, A satisfying decomposition + closeness and `goldbachCount n = rank(Ziℝ) + rank(Kiℝ)` with real ranks), `tight_one_le_budgetK_of_nonzero_error` (Ki≠0 ⇒ K≥1), `TightBudgetInput` + `budget_tight_forwardInput` (loading the tight-budget structure into the forward-reduction main chain)
- `LiuNormCondition.lean` — concretization of the Hypothesis S operator-norm condition: `LiuSpectralData` (purely analytic fields, non-circular), `liuEta`/`liuDelta`/`liuHypothesisS` (`∀ᶠ N, Even N → η_N≤1/4 ∧ ‖T_N‖≤δ_N/(2η(1−η))`, the form of Theorem 6.1 in the paper), local arithmetic lemmas `liuEta_pos`/`liu_eta_le_quarter_iff`/`liu_norm_bound_simplify`, `liuInput`/`strongGoldbach_of_liu` connecting back to the main chain; turning the empty Prop `spectral` into a checkable analytic statement
- `ExceptionalRank.lean` — Montgomery–Vaughan exceptional-set density zero ⇒ density-version rank ≥ 1: `densityZeroHyp` (Goldbach exceptions among even numbers have density zero, an explicit Prop hypothesis rather than an axiom, stronger than the GRH power saving), `exists_large_goldbach_even`/`exists_large_rank_pos` (rank-positive even numbers exist above any threshold), `infinitely_many_goldbach_evens`, `densityZeroHyp_iff_exceptions_ratio`, `densityZeroHyp_of_strong`; honest boundary: density one ≠ all even numbers
- `ChenP2Rank.lean` — the P₂ flattening rank of Chen's 1+2 and exact localization of the gap: `isP2` (prime or product of two primes), `chenFlatten` (prime rows + P₂ columns, in contrast to the prime columns of `flattenInt`), `rank_chenFlatten_pos_of_isChenSum`/`rank_chenFlatten_pos_of_chen` (Chen's theorem as an explicit `ChenTheorem` hypothesis; the external library only states it, unproved), `chenFlatten_eq_flattenInt_at_prime_column`, `semiprime_column_zero_in_flatten`, and the gap theorem `chen_rank_gap_exact` (on even numbers that are Chen but not Goldbach, Chen rank > 0 while Goldbach rank = 0, exactly isolating the step "the second term must be prime")
- `OuterTensorSlice.lean` — row/column support of outer-product spans (an independent re-proof of the mathematical content of `AtgSlice` in [Discussion #11360](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11360)): `outerTensorSpan_rows_mem_cols` proves by `Submodule.span_induction` that every member of `span {u⊗v}` has all rows in V and all columns in U (**one direction only**; the converse is not claimed). ATG reduces global rank-one tensor expansion to a foundational row/column-support lemma.
- `SupportWeightShift.lean` — Lipschitz control of rank thresholds by support weight (independent re-proof of #11360 `AtgShift`): `supportWeight_rank_threshold_shift`, `R p t ≤ R q (t + ∑_{j∈B}|p_j−q_j|)` (`finrank_mono` + `span_mono` + `sum_le_sum`). The abstract skeleton of RobustCutRank/KernelBound error-budget lemmas.
- `SignMatrixBarrier.lean` — a monotonicity barrier for sign-matrix restrictions (independent re-proof of #11360 `AtgBarrier`, self-contained without external TensorLayout): on the 2×2 board, `white` and `stripeBoard` are mutually `BoardRes`, so any `BoardRes`-monotone functional `H` satisfies `H white = H stripeBoard` (`board_no_separation`), while the pointwise sums are 4 vs 0 (`board_totals`). Formalizes the ATG price/parity barrier: a purely rank-type monotone quantity cannot recover signed correlation sums.
- `SignDetection.lean` — from the monotonicity barrier to a decidable sign-detection criterion (following `SignMatrixBarrier`): `boardRes_sum_formula` shows the pointwise sum along a pure-factor orbit depends only on two row values; `signSum_detect_row_cancel` (sum = 0 ⟺ the two pure-factor rows cancel) gives a decidable condition; `separates_iff_nonmono_witness` (H separates white/stripe ⟺ there is an explicit `BoardRes` non-monotonic witness), `signSum_nonmono`, `signSum_reachable_all` (the pointwise sum along the white orbit ranges over all of ℝ while the rank stays constant). Makes "sign detection requires a non-monotone quantity" decidable, consistent with the Chen flattening rank/count separation.
- `RowScaleCriterion.lean` — dimension generalization of rank blindness (the theoretical basis of the decidable condition): matrix-izing `BoardRes` is left multiplication by a diagonal pure-row factor; `rank_row_scale_eq` (nonzero diagonal scaling preserves rank) and `rank_row_scale_le` show the rank is constant along the whole sign-scaling orbit, applying directly to the real flattening `flattenInt n`; `rank_white_eq_stripe` (white/stripe have equal rank in any dimension); `board_sum_formula` + `white_sum_row_cancel` (a general board-weighted sum is 0 ⟺ the row-factor sum is 0). Extends the 2×2 toy criterion to arbitrary dimensions, showing rank alone cannot recover the signed structure of `goldbachCount`.
- `FlattenRowSign.lean` — `RowScaleCriterion` specialized to the real flattening (a concrete rank-blindness instance): `flattenQ n` (the ℚ-cast finite version of `flattenInt n`); `rank_flatten_row_scale_eq` (applying any nonzero row factor s to the flattening keeps rank = `goldbachCount n`); `primeSignFlip n` (prime rows = `goldbachRowSet n` take −1, the rest +1) and `rank_prime_sign_flip_eq` (flipping the sign of all Goldbach-representation rows changes the pointwise sum but not the rank or count). A concrete instance of "rank cannot see signed structure" on the real flattening.
- `GlobalChenRank.lean` — global 1+2 splicing and the 1+a spectrum (external results as explicit Prop hypotheses, no new axioms): `GlobalChenTheorem` (∀ n≥4 even, with no "sufficiently large" threshold), `global_of_eventual_and_finite` (analytic threshold + finite verification ⇒ the splicing kernel of the universal statement), `globalChen_of_eventual_and_finite`/`globalChen_of_chen`/`chen_of_globalChen`, `strongGoldbach_of_eventual_and_finite`, `rank_chenFlatten_pos_of_globalChen` (for every even number, the ℚ-cast Chen flattening has rank ≥ 1), `globalChen_gap_at`; `IsOnePlusAlphaSum k d n` (n = p + r·q, r^k ≤ q^d, a = (k+d)/k) unifies 1+2 (1,1) / 1+1.9 (10,9) / 1+1.75 (4,3) / 1+1.894 (500,447), giving `isChenSum_of_isOnePlusAlpha`, `onePlusAlpha_witness_branch` (r=1 is directly Goldbach / r prime means r·q is not prime), `onePlusAlpha_gap_exact` (for any k, d including 1+1.75, on even numbers without a Goldbach representation the Chen rank is positive while the Goldbach rank is zero; the size constraint does not shrink the rank-blind gap).
- `FrobeniusProjection.lean` — an independent re-proof of Feng §4.3's projection-decomposition identity (pure Mathlib, zero external hypotheses): `euclidean_norm_sq_eq_sum_sq`, `rowVec`/`matrixRowSpace`/`rowSpaceOrthogonalProjection` (the row space and its orthogonal-projection matrix), `rowVec_mem_matrixRowSpace`/`finrank_matrixRowSpace`/`rowVec_norm_sq`, `one_sub_rowVec_norm_sq`, `projection_sub_rowVec_norm_sq`, `row_pythagorean_identity` (row-wise Pythagorean decomposition), `orthogonal_complement_energy` (the first term = r − rank B), main theorem `frobenius_projection_decomposition` (`∑∑(1−B)² = (r − B.rank) + ∑∑(P−B)²`, the optimal residual lower bound for approximating the identity with r−rank free parameters)
- `ProjectionDetUpper.lean` — an independent re-proof of Feng §4.3 step 3's projection-path determinant upper bound (pure Mathlib, zero external hypotheses, reusing `FrobeniusProjection` + `DetUpper`): `rowSpaceOrthogonalProjection_frobenius_sq` (`‖P‖²_F = rank B`), `proj_det_upper_of_frobenius` (energy hypothesis `‖1−B‖²_F ≤ ε²r ∧ 0≤ε≤1 ⇒ ‖P−B‖²_F ≤ ε²·rank B`), the complementary-interval reverse `frobenius_energy_le_of_proj_residual_of_one_le`, Frobenius triangle `frobenius_sq_le_of_proj_residual` (`‖B‖²_F ≤ (1+ε)²s`), subblock monotonicity `submatrix_frobenius_sq_le`, main bound `proj_det_sq_le_of_frobenius` (`det² ≤ (1+ε)^(2s)`), and finally `proj_abs_det_le_of_frobenius` (`|det| ≤ (1+ε)^s`, reaching the strength Feng's step requires)
- `ThreeSiteBoundary.lean` — the ATG three-site applicability boundary (Feng §4.4): `tensorY` (4 support points with even parity) and `tensorU` (`+ (0,0,1)`, 5 points) all have site-vs-rest flattening rank = 2 (`flatten_ab`/`flatten_ac`/`flatten_bc` + `rank_eq_two_of_det_ne_zero`), yet the discrete price proxy (support cardinality) is 4 < 5 — the main theorem `flatten_rank_blind_to_price`: at ≥3 sites, flattening-rank tests miss the price difference; the local two-site Goldbach main line is unaffected by this boundary
- `NonzeroErrorTight.lean` — closes "open frontier 2": at n=4 an explicit tight instance with `Ki≠0`, `R=0<goldbachCount 4=1`, verifying `rank Zi + rank Ki = goldbachCount 4` (`nonzero_error_tight_instance`); take `T={2}` to move the unique Goldbach row from the lattice side to the error side, with `Zi=0`, `Ki` a single unit row, `A=flattenInt` realized (closeness error 0), and the error budget pinning down `goldbachCount 4=1`
- `TightGeneralN.lean` — a tight instance for general n (generalizing NonzeroErrorTight from n=4 to arbitrary even numbers): under the positivity premise `hg : 0 < goldbachCount n`, construct a tight decomposition — take the full split `T = goldbachRowSet n`, `genZi=0`, `genKi` realized with rank = `goldbachCount n` (identifying Goldbach rows as a mirror permutation matrix, proving full rank via `mulVec` surjectivity). Main theorem `tight_instance_of_goldbachCount_pos` gives `Ki≠0 ∧ R=0<goldbachCount n ∧ rank(Ziℝ)+rank(Kiℝ)=goldbachCount n ∧ ‖A−flatten‖²<1`; pure Mathlib, positivity is an explicit premise rather than a proved theorem
- `FengConstant.lean` — deriving Feng §4.3's exact constant from an energy budget (pure Mathlib, zero external hypotheses): the C–S/Minkowski step `frobenius_sq_le_of_error_budget` (`‖1−B‖²_F ≤ ε²s ⇒ ‖B‖²_F ≤ (1+ε)²s`), `logb_frobenius_gain` (`log₂((1+ε)²s/s)/2 = log₂(1+ε)`); the main theorem `goldbachCount_feng_exact` automatically specializes `RefineBound`'s abstract gain `q−log₂(C/s)/2` to Feng's `q−log₂(1+ε)` — the caller only needs the scalar bound `log₂(1+ε) ≤ q`, while the Frobenius upper bound `C=(1+ε)²(n+1)` and its positivity come from the energy budget; inherits RankBound's invertible/lattice/exponential premises (honest boundary)
- `SubspaceDet.lean` — the subspace determinant step, closing the gap recorded in `RefineBound` (pure Mathlib, zero external hypotheses): `exists_rank_submatrix_det_ne_zero` (over a general field, a rank-d matrix has a d×d nonsingular submatrix, with rows f and columns g chosen separately — principal minors fail for general matrices), `submatrix_frobenius_le` (Frobenius energy monotonicity of an injected submatrix), the core `rank_lower_bound_of_subspace` (a nonsingular submatrix inherits the dyadic lattice decomposition and lattice rank ≤ R ⇒ `2·q·d ≤ 2(q+b)R + d·log₂(C/d)`, **dropping hexpo**: taking the log of the raw divisibility bound `2^{(q+b)(d−R)} ≤ 2^{bd}|det|` cancels `2bd` automatically), `rank_lower_bound_of_singular_grid` (automatically taking d = B.rank, B need not be invertible); stronger than RankBound (no hexpo needed), but still a conditional theorem of "there exists a dyadic nonsingular submatrix + an energy upper bound C"
- `SingularFeng.lean` — Feng §4.3's complete refined ratio (singular B, no hexpo, pure Mathlib with zero external hypotheses): `goldbachCount_feng_singular` splices SubspaceDet's singular determinant lower bound, KernelBound's energy kernel-space step `(1−ε²)(n+1) ≤ rank B`, FengConstant's Frobenius upper bound `C=(1+ε)²(n+1)`, and RefineBound's log rearrangement/refined ratio into `(1−ε²)·goldbachCount n·(q−log₂(C/rank B)/2)/(q+b) ≤ R`, **removing both hdet (B invertible) and hexpo**; `goldbachCount_feng_singular_full_rank` degenerates at `rank B=n+1` to Feng's exact constant `q−log₂(1+ε)` with premises strictly weaker than FengConstant (no det≠0, no hexpo). Honest boundary: still requires an energy budget, `rank B>0`, `R≤rank B`, `q+b>0` and nonnegative gain; not an unconditional proof
- `FengRankPos.lean` — removes `SingularFeng`'s `rank B>0` premise (pure Mathlib, zero external hypotheses): `rank_pos_of_energy_budget_lt_one` derives `0<rank B` from the same energy budget `‖1−B‖²_F ≤ ε²(n+1)` and `0≤ε<1` via KernelBound's kernel-space step; main theorem `goldbachCount_feng_singular_no_hd` removes the `hd` premise entirely — for `ε<1` it derives rank B>0 from §1 then applies SingularFeng, for `ε≥1` the left side is non-positive and R≥0 makes it trivial. The caller only needs an energy budget, `R≤rank B`, `q+b>0`, nonnegative gain; still a conditional refinement, not an unconditional positivity proof
- `HadamardDetBound.lean` — the classical Hadamard determinant inequality (det² ≤ the product of squared L2 norms of the rows, pure Mathlib): view the row-vector family as vectors in Euclidean space, using the Gram–Schmidt orthonormal-basis determinant identity + that the determinant of a change between two orthonormal bases has absolute value 1 + Cauchy–Schwarz to get `abs_det_le_prod_row_norm`, then squaring to recover the row-wise sum of squares as `abs_det_sq_le_prod_row_sum_sq`; strictly stronger than DetUpper's AM–GM version (AM ≥ GM). Honest boundary: a strengthening of the determinant upper-bound toolchain, does not touch ForwardInput.bridge and provides no positivity
- `HadamardEnergy.lean` — the relation between Hadamard's row-wise bound and DetUpper's AM–GM global bound (connecting the two determinant toolchains, formalizing the §6.56 "strictly stronger" claim): `prod_row_sum_sq_le_pow_sum_sq_div_card` (product of row-wise squared sums ≤ (total energy/n)^n, AM–GM), `det_sq_le_amgm_via_hadamard` (the Hadamard path independently derives the AM–GM determinant upper bound, a second proof), `det_sq_le_prod_of_row_energy` (row-wise budgets cᵢ ⇒ det² ≤ ∏cᵢ), `prod_row_energy_le_pow_of_sum_le` (row-wise budget sum ≤ C ⇒ ∏cᵢ ≤ (C/n)^n, both sides are 1 when n=0). Honest boundary: an internal relation theorem of the determinant toolchain, does not touch ForwardInput.bridge and provides no positivity
- `UnitRestriction.lean` — the "unit restriction vs. raw sum" interface borrowed from the reference repo's MA10 (pure Mathlib, zero external hypotheses): `raw_eq_unit_add_nonUnit` (raw sum = unit-restricted sum + non-unit sum, a tautology for any complementary predicate split), `raw_eq_unit_iff_nonUnit_eq_zero`; for `N=12` it formalizes the pointwise counterexample from the reference `ma10_bridge.lean` — `typeIIPairsPure_one_twelve = {(2,2)}`, `reflectedUnit` as `(N−mn).Coprime N`, `not_reflectedUnit_12` (¬Coprime 8 12), hence `rawSum_twelve_one`, `unitRestrictedSum_twelve_zero`, `raw_ne_unitRestricted_twelve`. Honest boundary: this repo's WeightedBridge uses the goldbachLogCorr path with no splitDot/rawTypeII notion, so the hazard is absent here; the module only fixes an interface constraint, does not touch ForwardInput.bridge and provides no positivity
- `RefineBound.lean` — an unconditional natural-dimension instance
- `CountBound.lean` — prime-count upper bound and mod-2 structure
- `Residue.lean` / `Weight.lean` — residue classes and weights

**Computational verification**
- `ATGInterface.lean`, `BoundedCheck.lean`, `BoundedCheck20000.lean` — small-range kernel-verifiable instances

## Independent literature cross-reference

External material and citation relationships from the research process (all based on official repositories, preprints, and papers; see [`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md) §7 for the item-by-item verification record):

### Papers and preprints

- **Feng, *Arithmetic Tensor Geometry and the Cost of Sharing Information*** (USC), arXiv:2612.21913 (stat.AP, 2026-12-14). §4.3 independently re-proves three inequalities corresponding to this repository's RankBound/DetUpper/rank_lower_bound (kernel-space step, determinant exponent bookkeeping, projection upper bound), with consistent combined results; §4.4's three-site flattening-rank failure warning does not apply to this repository's two-site flattening. This repository's `KernelBound.lean` (quantitative kernel-space step `rank B ≥ r − C`) formalizes its step 1.

### GitHub repositories and discussions (Goldbach-Proofs collaboration ecosystem)

- [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) Discussion #11250 (2026-12-16): the exact squeeze of ATG price for the Goldbach tensor `T_P`, `d_ab·log₂|P| ≤ H(T_P;x) ≤ (d_ac+d_bc)·log₂|P|`, the 1+2 lower bound, and the mod-2 certificate barrier. This repository absorbs two formalizable cores:
  - Result A's algebraic core (the prime Cauchy matrix `(1/(p+q))` has full rank) → `CauchyPrice.lean`;
  - Result D's Goldbach support instance (projection-cardinality identity + `a_S = m/n² < 1` exclusion) → `SharedLabel.lean`.
- [Ruqing1963/6N-goldbach-autocorrelation](https://github.com/Ruqing1963/6N-goldbach-autocorrelation): "positivity of the HL singular-series main term ≠ positivity of the count". This repository's `SingularSeries.lean` makes it rigorous: a separation theorem where the finite singular series `S_X(n) ≥ c_X > 0` coexists with `goldbachCount 2 = 0`.
- [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla): a Lean formalization of the binary Corrádi–Kátai conjecture (2026-12-08, with an axiom audit).
- [OurGoldbachProofs/char2-twin-primes-goldbach](https://github.com/OurGoldbachProofs/char2-twin-primes-goldbach): a reduction report on polynomial twin primes and strong binary Goldbach over characteristic-two finite fields (2026-12-14).
- [429349613/fq-char2-superpoly-chowla](https://github.com/429349613/fq-char2-superpoly-chowla): v1.0.0 (118 Lean 4.36 modules) — uniform moving-shift twin primes and strong binary Goldbach over a fixed finite field; collaboration discussion in its Issue #1.
- [zhu-chen/ProofMesh](https://github.com/zhu-chen/ProofMesh): collaboration infrastructure (beta); [goldbach-proofs-cli](https://github.com/Goldbach-Proofs/goldbach-proofs-cli).

### Preprint archive

- Eltgroth, *Dynamical Neglectons: A Taxonomy of Invisible Obstructions*, Zenodo DOI [10.5281/zenodo.19140974](https://doi.org/10.5281/zenodo.19140974) (2026-03-20). Its §5 sieve-tower/transfer-operator configuration is isomorphic to the local `flattenInt`/`mirror` contraction construction; assessed as a category-language restatement of the classical exceptional-zero reduction, with no new lemmas to absorb (recorded in the research document §7).

## Axiom Audit

The **theory chain** (all theorems and definitions except the 9 finite numerical verification declarations below) depends only on the following, verified by `#print axioms`:

```
[propext, Classical.choice, Quot.sound]
```

Zero `sorry`, no extra axioms. The **finite numerical verification declarations** (`native_decide`, Lean's oracle computation checks, not part of the theory chain, classified separately), 9 in total:

- Root module `GoldbachATG.lean`: `goldbach_verified_upto_2002`, `goldbach_up_to_2002` (even numbers 4..2002 verified), `goldbachCount_twenty` (the count verification `goldbachCount 20 = 4`);
- `BoundedCheck.lean`: `goldbach_verified_upto_20002` and the derived `goldbach_up_to_20002`, `goldbach_even_up_to_20002`;
- `BoundedCheck20000.lean`: `goldbach_verified_upto_40002` and the derived `goldbach_up_to_40002`, `goldbach_even_up_to_40002`.

One-command recheck (after building; the script scans the root module and all submodules, currently covering 772/772 declarations):

```pwsh
.\scripts\audit.ps1    # scans all modules with #print axioms; FAILs on insufficient coverage
```

Method and history are in [`AUDIT.md`](AUDIT.md); the research log (proof notes, compilation pitfalls, design decisions for each module) is in [`docs/GOLDBACH-ATG-RESEARCH.md`](docs/GOLDBACH-ATG-RESEARCH.md).
The forward-reduction interface, the ruled-out weak hypotheses, and the gate screening of three candidate bridges (including results from the numerical falsification script `scripts/screen_candidates.py`) are in [`docs/FORWARD-REDUCTION.md`](docs/FORWARD-REDUCTION.md).
The current state of copyright headers, import name conflicts, and a unified-license recommendation (pending maintainer decision) are in [`docs/CONFLICTS-AND-LICENSE.md`](docs/CONFLICTS-AND-LICENSE.md).
Continuous integration (Linux `lake build` + axiom audit + `native_decide` boundary checks) is in [`.github/workflows/ci.yml`](.github/workflows/ci.yml).

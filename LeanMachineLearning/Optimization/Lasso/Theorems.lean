/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Dynamic
public import LeanMachineLearning.Optimization.Lasso.LCP
public import LeanMachineLearning.Optimization.Lasso.MirrorFlow
public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.Optimization.Lasso.Bounds.Delta
public import LeanMachineLearning.Optimization.Lasso.Bounds.Energy
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Theorems on the Lasso Regularization Path

This file states the main theorem layer for the lasso regularization path
formalization.  Declarations are ordered by proof dependency:

1. path quantities;
2. Section 4.6 positive-path estimates;
3. positive approximate and monotone theorems;
4. Section 5 signed-to-positive reductions;
5. signed approximate and monotone theorems.

This topological order is intentional.  In particular, signed theorems appear
after `lasso_objective_reduction` and `dln_dynamics_reduction`, because their
informal proofs depend on those reductions.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
set_option linter.unusedFintypeInType false

/-- The value of `positiveLassoObjective` at the origin is `0`: the quadratic loss vanishes
(since both `⟨0, M0⟩` and `⟨r,0⟩` are `0`) and so does the `L¹` penalty. Used to bound the
"junk" branch of `posLassoMin`'s nested infimum by a genuine feasible point. -/
lemma positiveLassoObjective_zero (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) :
    positiveLassoObjective M r lambda μ 0 = 0 := by
  dsimp [positiveLassoObjective, lassoObjective, quadraticLoss]
  simp

omit [Fintype ι] in
/-- The origin is coordinatewise nonnegative. -/
lemma Nonnegative_zero : Nonnegative (0 : EuclideanSpace ℝ ι) := by
  intro i; simp

/--
`lassoMin` is attained at any selected minimizer, i.e. equals the value of the objective there.
This is the standard "an attained infimum equals the minimizer's value" fact
(`ciInf_le`/`le_ciInf`), specialized to `lassoObjective`; reusable for both the signed and
(via `posLassoMin_eq_of_isPositiveLassoMinimizer` below) the positive lasso.
-/
lemma lassoMin_eq_of_isLassoMinimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) (hx : IsLassoMinimizer M r lambda μ x) :
    lassoMin M r lambda μ = lassoObjective M r lambda μ x := by
  have hbdd : BddBelow (Set.range (lassoObjective M r lambda μ)) :=
    ⟨lassoObjective M r lambda μ x, by
      rintro _ ⟨z, rfl⟩; exact isMinOn_iff.mp hx z (Set.mem_univ z)⟩
  exact le_antisymm (ciInf_le hbdd x) (le_ciInf (fun y => isMinOn_iff.mp hx y (Set.mem_univ y)))

/--
`posLassoMin` is attained at any selected positive minimizer, i.e. equals the value of the
objective there.

Informal proof: `posLassoMin M r lambda μ` unfolds to `⨅ y, g y` where `g y = ⨅ (_h :
Nonnegative y), positiveLassoObjective M r lambda μ y`. For nonnegative `y`, `g y` collapses to
`positiveLassoObjective M r lambda μ y` (the index type `Nonnegative y` is a true proposition,
hence a one-point type, so the inner infimum is constant, `ciInf_const`); for non-nonnegative
`y`, the index type is empty, so `g y` is the junk value `Real.iInf_of_isEmpty _ = 0`. The
selected minimizer `y0` is itself a lower bound for `g` on *every* `y`: on nonnegative `y` this
is minimality (`hy0min`), and on non-nonnegative `y` it follows because `positiveLassoObjective
M r lambda μ y0 ≤ positiveLassoObjective M r lambda μ 0 = 0` (`0` is itself a nonnegative
competitor, so `hy0min` applies to it, and the objective vanishes there by
`positiveLassoObjective_zero`). Hence `y0` minimizes `g` over `Set.univ`, and the
`ciInf_le`/`le_ciInf` argument of `lassoMin_eq_of_isLassoMinimizer` applies to `g`.
-/
lemma posLassoMin_eq_of_isPositiveLassoMinimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y0 : EuclideanSpace ℝ ι) (hmin : IsPositiveLassoMinimizer M r lambda μ y0) :
    posLassoMin M r lambda μ = positiveLassoObjective M r lambda μ y0 := by
  obtain ⟨hy0nn, hy0min⟩ := hmin
  set g : EuclideanSpace ℝ ι → ℝ :=
    fun y => ⨅ (_h : Nonnegative y), positiveLassoObjective M r lambda μ y with hg
  have hg_eq_of_nonneg : ∀ y, Nonnegative y → g y = positiveLassoObjective M r lambda μ y := by
    intro y hy
    rw [hg]
    have : Nonempty (Nonnegative y) := ⟨hy⟩
    exact ciInf_const
  have hg_eq_of_not_nonneg : ∀ y, ¬ Nonnegative y → g y = 0 := by
    intro y hy
    rw [hg]
    have : IsEmpty (Nonnegative y) := ⟨hy⟩
    exact Real.iInf_of_isEmpty _
  have hg_y0 : g y0 = positiveLassoObjective M r lambda μ y0 := hg_eq_of_nonneg y0 hy0nn
  have hy0_le_zero : positiveLassoObjective M r lambda μ y0 ≤ 0 := by
    have h0 := isMinOn_iff.mp hy0min 0 Nonnegative_zero
    rwa [positiveLassoObjective_zero] at h0
  have hmin_g : IsMinOn g Set.univ y0 := by
    rw [isMinOn_iff]
    intro y _
    by_cases hy : Nonnegative y
    · rw [hg_y0, hg_eq_of_nonneg y hy]
      exact isMinOn_iff.mp hy0min y hy
    · rw [hg_y0, hg_eq_of_not_nonneg y hy]
      exact hy0_le_zero
  have hbdd : BddBelow (Set.range g) :=
    ⟨g y0, by rintro _ ⟨z, rfl⟩; exact isMinOn_iff.mp hmin_g z (Set.mem_univ z)⟩
  have hgmin : (⨅ y, g y) = g y0 :=
    le_antisymm (ciInf_le hbdd y0) (le_ciInf (fun y => isMinOn_iff.mp hmin_g y (Set.mem_univ y)))
  rw [show posLassoMin M r lambda μ = ⨅ y, g y from rfl, hgmin, hg_y0]

/--
The product `μ ↦ μ x(μ)` is locally absolutely continuous on positive compacts because
both `x` and `μ ↦ μ` are.

Informal Proof Outline:
For `μ > 0`, `x(μ)` is locally absolutely continuous (by hypothesis), and the identity
function `μ ↦ μ` is Lipschitz, hence locally absolutely continuous. The product of two locally
absolutely continuous functions is locally absolutely continuous.
-/
lemma scaled_path_ac_on_positive
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso) :
    LocallyAbsolutelyContinuousOnPositiveCompacts (scaledPrimalPath x_lasso) := by
  -- Goal: ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (scaledPrimalPath x_lasso) a b
  refine ⟨fun a b ha hle => ?_⟩
  -- Extract AC of x_lasso on [a,b] from the hypothesis
  have hx_ac : AbsolutelyContinuousOnInterval x_lasso a b :=
    h_regular.absolutelyContinuousOn_Icc a b ha hle
  -- The identity function μ ↦ μ is 1-Lipschitz on any compact interval, hence AC
  -- (pattern from Bounds/Delta.lean:3487; Mathlib: LipschitzOnWith.absolutelyContinuousOnInterval)
  have hid_lip : LipschitzOnWith 1 (fun μ : ℝ => μ) (Set.uIcc a b) :=
    fun x _ y _ => by simp
  have hid_ac : AbsolutelyContinuousOnInterval (fun μ : ℝ => μ) a b :=
    hid_lip.absolutelyContinuousOnInterval
  rw [show scaledPrimalPath x_lasso = (fun μ : ℝ => μ) • x_lasso by ext μ; simp [scaledPrimalPath]]
  exact AbsolutelyContinuousOnInterval.smul hid_ac hx_ac

/--
The scaled primal path is identically zero for all sufficiently small `μ ≥ 0`.

Informal Proof Outline:
By Lemma 4.10 (`parametric_lcp_unique_small_mu`), there exists a threshold
`μ_0 > 0` such that for `0 ≤ μ < μ_0`, the unique solution to the parametric
LCP is `(0, q(μ))`.
For `μ > 0`, since `x(μ)` minimizes the positive lasso, it corresponds to a
solution of the LCP (by `pos_lasso_is_lcp`). Thus `z(μ) = μ x(μ)` solves
the parametric LCP. By uniqueness, `z(μ) = 0` for `0 < μ < μ_0`.
At `μ = 0`, `z(0) = 0 * x(0) = 0`.
-/
-- For small μ > 0, any positive lasso minimizer must be zero.
-- This is a consequence of Lemma 4.10: LCP uniqueness forces the solution to (0, lcpQ)
-- when μ is below the threshold 1 / max(‖r-λ·1‖_∞, 1).
private lemma positive_lasso_minimizer_eq_zero_of_small_mu
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι)
    (hM_psd : IsPositiveSemidefinite M)
    (hμ_pos : 0 < μ)
    (hμ_small : μ < 1 / max ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ 1)
    (hx_min : IsPositiveLassoMinimizer M r lambda μ x) : x = 0 := by
  rcases (pos_lasso_is_lcp M r lambda μ x hM_psd).mp hx_min with ⟨v, hv⟩
  exact ((lcp_eq_iff_of_small_mu M r lambda μ hM_psd hμ_pos hμ_small x v).mp hv).1

lemma scaled_path_zero_near_zero
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    ∃ μ_0 > 0, ∀ μ ∈ Set.Icc 0 μ_0, scaledPrimalPath x_lasso μ = 0 := by
  -- The denominator in Lemma 4.10 threshold is positive
  set denom := max ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ 1 with hdenom
  have h_denom_pos : 0 < denom := by
    rw [hdenom]
    exact lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1)
  -- Half of the threshold: pick μ_0 = (1 / denom) / 2 so that μ < 1/max(...) for all μ ∈ [0, μ_0]
  refine ⟨(1 / denom) / 2, ?_, ?_⟩
  · -- μ_0 > 0 because denominator > 0
    refine half_pos (div_pos (by norm_num) h_denom_pos)
  · intro μ hμ
    rcases hμ with ⟨hμ_low, hμ_high⟩
    by_cases hμ_zero : μ = 0
    · subst hμ_zero; simp [scaledPrimalPath]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_low (Ne.symm hμ_zero)
      have hx_min : IsPositiveLassoMinimizer M r lambda μ (x_lasso μ) := hx_lasso μ hμ_pos
      have hpos : 0 < 1 / denom := div_pos (by norm_num) h_denom_pos
      have hμ_small : μ < 1 / denom := by linarith
      have hx_zero := positive_lasso_minimizer_eq_zero_of_small_mu
        M r lambda μ (x_lasso μ) hdata.psd hμ_pos hμ_small hx_min
      -- Therefore scaledPrimalPath x_lasso μ = μ • x_lasso(μ) = μ • 0 = 0
      dsimp [scaledPrimalPath]
      rw [hx_zero, smul_zero]

/--
If a function is identically zero near zero and locally absolutely continuous on positive compacts,
then it is locally absolutely continuous on nonnegative compacts.

Informal proof: let the function be zero on `[0, μ₀]`. It is absolutely continuous there, being
constant, and on `[μ₀, max b μ₀]`, which is a compact subset of `(0, ∞)`. Gluing at `μ₀`
(`AbsolutelyContinuousOnInterval.trans` of Tau Ceti) gives absolute continuity on
`[0, max b μ₀]`, hence on `[a, b]`.
-/
lemma locally_ac_on_nonnegative_of_zero_near_zero_and_ac_on_positive
    (f : ℝ → EuclideanSpace ℝ ι)
    (hf_pos : LocallyAbsolutelyContinuousOnPositiveCompacts f)
    (hf_zero : ∃ μ_0 > 0, ∀ μ ∈ Set.Icc 0 μ_0, f μ = 0) :
    LocallyAbsolutelyContinuousOnNonnegativeCompacts f := by
  obtain ⟨μ₀, hμ₀, hzero⟩ := hf_zero
  refine ⟨fun a b ha hab => ?_⟩
  have h0 : AbsolutelyContinuousOnInterval f 0 μ₀ := by
    refine (absolutelyContinuousOnInterval_const 0 0 μ₀).congr fun x hx => ?_
    exact (hzero x (Set.uIcc_of_le hμ₀.le ▸ hx)).symm
  refine (h0.trans (hf_pos.absolutelyContinuousOn_Icc μ₀ (max b μ₀) hμ₀ (le_max_right _ _))).mono ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hμ₀.le.trans (le_max_right _ _))]
  exact Set.Icc_subset_Icc ha (le_max_left _ _)

/-- Regularity bridge used between the public statement of Theorem 3.2 and its
scaled-path energy proof.

On `[a,b] ⊂ (0,∞)`, the product `μ ↦ μ x(μ)` is absolutely continuous because
both factors are. Lemma 4.10 says the positive-Lasso minimizer is zero for all
sufficiently small `μ`, so the scaled path is constant near zero; the two
pieces glue on every `[0,b]`. This is the endpoint argument in Sections
4.5--4.6 of <https://arxiv.org/abs/2509.18766>. Mathlib's supported operations
on absolutely continuous functions are documented at
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.html>.

Informal Proof Outline:
1. Let `z(μ) = μ x(μ)`. We must show `z` is locally absolutely continuous on `[0, ∞)`.
2. For `μ > 0`, `x(μ)` is locally absolutely continuous (by hypothesis), and `μ ↦ μ`
   is Lipschitz. Thus their product `z(μ)` is locally absolutely continuous on `(0, ∞)`.
3. By Lemma 4.10 (`parametric_lcp_unique_small_mu`), there exists a threshold
   `μ_0 > 0` such that for `0 ≤ μ < μ_0`, the unique solution to the parametric
   LCP is `(0, q(μ))`.
4. For `μ > 0`, since `x(μ)` minimizes the positive lasso, it corresponds to a
   solution of the LCP (by `pos_lasso_is_lcp`). Thus `z(μ) = μ x(μ)` solves
   the parametric LCP.
5. By uniqueness, `z(μ) = 0` for `0 < μ < μ_0`. At `μ = 0`, `z(0) = 0 * x(0) = 0`.
6. Therefore, `z` is identically zero on `[0, μ_0/2]`, making it absolutely
   continuous on that interval.
7. For any compact interval `[a, b] ⊂ [0, ∞)`, we can split it at `μ_0/2`. `z` is
   absolutely continuous on `[a, μ_0/2]` and on `[μ_0/2, b]`, so it is absolutely
   continuous on `[a, b]`.
-/
theorem scaledPrimalPath_regular_of_path_regular
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso) :
    LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso) := by
  exact locally_ac_on_nonnegative_of_zero_near_zero_and_ac_on_positive
    (scaledPrimalPath x_lasso)
    (scaled_path_ac_on_positive x_lasso h_regular)
    (scaled_path_zero_near_zero M r lambda x_lasso hdata hx_lasso)

/--
For `μ > 0`, if `x` minimizes the positive lasso, there exists a dual solution `w` such that
the scaled primal and dual vectors solve the parametric LCP.

Informal Proof Outline:
For `μ > 0`, `x(μ)` satisfies the KKT conditions for the positive lasso, meaning it solves the
standard LCP (`pos_lasso_is_lcp`). By scaling the standard LCP by `μ`, we obtain a solution
to the `parametricLcpQ` LCP. This corresponds to setting `w = μ v` where `v` is the standard dual.
(Source: docs/Lasso.md Section 4.5).
-/
lemma exists_parametric_lcp_solution_for_positive_lasso
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hM_psd : IsPositiveSemidefinite M)
    (hμ : 0 < μ)
    (hx_lasso : IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    ∃ w : EuclideanSpace ℝ ι, isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) w := by
  -- Step 1: pos_lasso_is_lcp turns the positive Lasso minimizer into a standard LCP solution
  rcases ((pos_lasso_is_lcp M r lambda μ (x_lasso μ) hM_psd).mp hx_lasso) with
    ⟨v, hv_eq, hv_nonneg, hx_nonneg, hvx_zero⟩
  -- Step 2: scale the dual variable by μ to obtain the parametric LCP witness
  use μ • v
  -- Step 3: unfold the goal and verify the four LCP conditions
  dsimp [isParametricLCP, isLCP, scaledPrimalPath]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Condition 1: stationarity (μ·v = parametricLcpQ + M(μ·x))
    rw [hv_eq, smul_add, lcpQ_smul_eq_parametricLcpQ r lambda μ hμ.ne.symm, matVec_smul_eq]
  · -- Condition 2: dual feasibility (μ·v ≥ 0)
    exact fun i => mul_nonneg hμ.le (hv_nonneg i)
  · -- Condition 3: primal feasibility (μ·x ≥ 0)
    exact fun i => mul_nonneg hμ.le (hx_nonneg i)
  · -- Condition 4: complementarity ⟨μ·v, μ·x⟩ = 0
    simp [inner_smul_right, inner_smul_left, hvx_zero]

/--
At `μ = 0`, the origin and the all-ones vector solve the parametric LCP.

Informal Proof Outline:
At `μ = 0`, `z = 0`. The parametric LCP data is `q(0) = 1 > 0`.
Setting `w = 1` satisfies the LCP since `w ≥ 0`, `z ≥ 0`, and `z^T w = 0`.
(Source: docs/Lasso.md Section 4.5).
-/
lemma exists_parametric_lcp_solution_at_zero
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι) :
    ∃ w : EuclideanSpace ℝ ι, isParametricLCP M r lambda 0 (scaledPrimalPath x_lasso 0) w := by
  use parametricLcpQ r lambda 0
  have hz0 : scaledPrimalPath x_lasso 0 = 0 := by ext i; simp [scaledPrimalPath]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hz0, matVec, euclideanOf]
  · intro i; simp [parametricLcpQ, euclideanOf]
  · rw [hz0]; exact Nonnegative_zero
  · simp [hz0]

/--
Given that `w(μ)` can be constructed piecewise to solve the parametric LCP,
and because the dual solution of an LCP with PSD matrix is unique (`psd_lcp_unique_dual`),
the dual trajectory satisfies the regularity package `ParametricLCPDualRegular`.

(We use `Classical.choose` on the existence lemmas to build `w`).
-/
lemma dual_certificate_regularity
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hinverse : IsPSDRangeInverse M Mdagger)
    (hsol : ∀ μ ≥ 0, isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ)) :
    ParametricLCPDualRegular M Mdagger r lambda w :=
  parametric_lcp_dual_regular M Mdagger r lambda _ _ hdata hsol hinverse
/-- Construct the auxiliary Moore--Penrose/LCP data from the selected positive
Lasso minimizer path.

The KKT conditions for the constrained convex quadratic give the dual slack
`w(μ)` and show that `(μx(μ),w(μ))` solves the parametric LCP. A symmetric PSD
matrix has a PSD Moore--Penrose inverse by diagonalizing it and inverting the
positive eigenvalues; Lemma 4.11 then supplies the regularity package. See
Sections 4.4--4.5 of <https://arxiv.org/abs/2509.18766>, the KKT development in
Boyd--Vandenberghe <https://web.stanford.edu/~boyd/cvxbook/>, and the spectral
construction of the pseudoinverse in <https://arxiv.org/abs/1110.6882>.

Informal Proof Outline:
1. By `exists_psd_range_inverse`, let `Mdagger` be a matrix satisfying
   `IsPSDRangeInverse M Mdagger`.
2. For each `μ > 0`, `lcp_exists_unique_dual` gives a unique dual slack `v(μ)`
   such that `isLCP M (lcpQ r lambda μ) (x(μ)) (v(μ))` holds. Let `w(μ) = μ v(μ)`.
3. For `μ = 0`, set `w(0) = parametricLcpQ r lambda 0 = 1`.
4. Then for all `μ ≥ 0`, `(z(μ), w(μ))` solves the parametric LCP.
5. Because `w(μ)` is the unique dual solution of the parametric LCP, Lemma 4.11
   (`parametric_lcp_dual_regular`) applies and provides the full regularity
   package `ParametricLCPDualRegular M Mdagger r lambda w`.
6. Thus `Mdagger` and `w` witness the existential quantifiers.
-/
theorem exists_dual_certificate_for_positive_path
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    ∃ Mdagger : Matrix ι ι ℝ, ∃ w : ℝ → EuclideanSpace ℝ ι,
      ParametricLCPDualRegular M Mdagger r lambda w ∧
        ∀ μ, 0 ≤ μ →
          isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ) := by
  rcases exists_psd_range_inverse M hdata.psd with ⟨Mdagger, hinverse⟩
  use Mdagger
  -- Construct w piecewise using Classical.choose
  have hw_pos : ∀ μ > 0, ∃ w, isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) w :=
    fun μ hμ =>
      exists_parametric_lcp_solution_for_positive_lasso
        M r lambda μ x_lasso hdata.psd hμ (hx_lasso μ hμ)
  have hw_zero : ∃ w, isParametricLCP M r lambda 0 (scaledPrimalPath x_lasso 0) w :=
    exists_parametric_lcp_solution_at_zero M r lambda x_lasso
  let w : ℝ → EuclideanSpace ℝ ι := fun μ =>
    if hμ : μ > 0 then Classical.choose (hw_pos μ hμ)
    else if μ = 0 then Classical.choose hw_zero
    else 0 -- arbitrary for negative μ
  use w
  have hsol : ∀ μ ≥ 0, isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ) := by
    intro μ hμ
    dsimp [w]
    split_ifs with h_pos h_zero
    · exact Classical.choose_spec (hw_pos μ h_pos)
    · have h_eq : μ = 0 := le_antisymm (not_lt.1 h_pos) hμ
      subst h_eq
      exact Classical.choose_spec hw_zero
    · exfalso
      exact h_zero (le_antisymm (not_lt.1 h_pos) hμ)
  constructor
  · exact dual_certificate_regularity M Mdagger r lambda x_lasso w hdata hinverse hsol
  · exact hsol

/-- The rescaled integrated trajectory `τ ↦ z^ε(τ)` is continuously differentiable.
This extracts the `C¹` argument that is reused in several absolute-continuity proofs
(`pathDelta_ac`, `inner_diff_absolutelyContinuous`, etc.).

Informal proof: `posIntegratedTrajectoryRescaled_hasDerivAt` gives a derivative at every point,
and the derivative is a composition of continuous functions (`coordinateSquare`, the flow `u`,
and the affine time change), hence continuous.

CITATION: `docs/Lasso.md`, Section 4.6. -/
private lemma posIntegratedTrajectoryRescaled_contDiff_one
    (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι)
    (h_cont_u : Continuous u) (h_log_ne : Real.log (1 / ε) ≠ 0) :
    ContDiff ℝ 1 (fun (τ : ℝ) => posIntegratedTrajectoryRescaled ε u τ) := by
  have h_zε_deriv : ∀ (τ : ℝ), HasDerivAt (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε u ρ)
      (posEffectiveParameter u (posTimeFromRescaled ε τ)) τ :=
    fun τ => posIntegratedTrajectoryRescaled_hasDerivAt ε u τ h_cont_u h_log_ne
  have h_deriv_eq : deriv (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε u ρ) =
      (fun (τ : ℝ) => posEffectiveParameter u (posTimeFromRescaled ε τ)) :=
    funext (fun τ => (h_zε_deriv τ).deriv)
  have h_cont_time : Continuous (posTimeFromRescaled ε) := by
    simp only [funext (posTimeFromRescaled_def _)]; fun_prop
  have h_cont_coordSquare :
      Continuous (coordinateSquare : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    continuous_coordinateSquare
  have h_cont_deriv :
      Continuous (fun (τ : ℝ) => posEffectiveParameter u (posTimeFromRescaled ε τ)) :=
    by
    dsimp [posEffectiveParameter]
    exact h_cont_coordSquare.comp (h_cont_u.comp h_cont_time)
  exact contDiff_one_iff_deriv.mpr ⟨fun τ => (h_zε_deriv τ).differentiableAt,
    h_deriv_eq ▸ h_cont_deriv⟩

/-- The inner product of an absolutely continuous vector path with the difference of a
`C¹` rescaled integrated trajectory and an absolutely continuous path is absolutely continuous.

This is used to show the energy term `E^ε(τ) = ⟨w(τ), z^ε(τ) - z(τ)⟩ + Δ^ε(τ)` is absolutely
continuous on `[0, s]` in `positive_energy_integrated_bound`.

Informal proof: `z^ε` is `C¹` (its derivative exists everywhere and is continuous), and `z` is
absolutely continuous by hypothesis. Hence their difference is absolutely continuous. The inner
product of two absolutely continuous paths is absolutely continuous
(`absolutelyContinuousOnInterval_inner`).

CITATION: `docs/Lasso.md`, Section 4.6 (energy differential inequality integration). -/
private lemma inner_diff_absolutelyContinuous
    (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι) (z : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 ≤ s)
    (h_cont_u : Continuous u) (h_log_ne : Real.log (1 / ε) ≠ 0)
    (hz_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts z)
    (hw_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts w) :
    AbsolutelyContinuousOnInterval
      (fun (τ : ℝ) => inner ℝ (w τ) (posIntegratedTrajectoryRescaled ε u τ - z τ)) 0 s := by
  exact absolutelyContinuousOnInterval_inner (hw_ac.absolutelyContinuousOn_Icc 0 s le_rfl hs)
    (((posIntegratedTrajectoryRescaled_contDiff_one ε u h_cont_u
      h_log_ne).contDiffOn.absolutelyContinuousOnInterval).sub
      (hz_ac.absolutelyContinuousOn_Icc 0 s le_rfl hs))

/-- **Comparison with a combination of `z↑` and `z↓`.** If `F` is absolutely continuous on `[0, s]`
with `F 0 = 0` and `F' ≤ a + b z↑' + c z↓'` almost everywhere, where `a, b, c ≥ 0`, then
`F ≤ a s + b z↑(s) + c z↓(s)` on `[0, s]`: integrate the inequality from `0` to `τ` and use that
`z↑` and `z↓` are nondecreasing. -/
private lemma le_add_positiveZ_of_ae_deriv_le {x_lasso : ℝ → EuclideanSpace ℝ ι} {F : ℝ → ℝ}
    {s a b c : ℝ}
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_diff : ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ)
    (hF : AbsolutelyContinuousOnInterval F 0 s) (hF0 : F 0 = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h_deriv : ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s → deriv F τ ≤
      a + b * deriv (positiveZUpward x_lasso) τ + c * deriv (positiveZDownward x_lasso) τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) s,
      F τ ≤ a * s + b * positiveZUpward x_lasso s + c * positiveZDownward x_lasso s := by
  intro τ hτ
  have hs : 0 ≤ s := hτ.1.trans hτ.2
  have hsub : Set.uIcc 0 τ ⊆ Set.uIcc 0 s := by
    rw [Set.uIcc_of_le hτ.1, Set.uIcc_of_le hs]
    exact Set.Icc_subset_Icc_right hτ.2
  set G : ℝ → ℝ := fun σ => a * σ + b * positiveZUpward x_lasso σ + c * positiveZDownward x_lasso σ
  have hid : AbsolutelyContinuousOnInterval (fun σ : ℝ => σ) 0 s :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval G 0 s :=
    ((hid.const_mul a).add ((positiveZUpward_ac x_lasso s hs h_regular).const_mul b)).add
      ((positiveZDownward_ac x_lasso s hs h_regular).const_mul c)
  have hG0 : G 0 = 0 := by
    simp [G, (z_upward_downward_zero x_lasso).1, (z_upward_downward_zero x_lasso).2]
  refine (bound_of_deriv_bound hτ.1 ?_ hF0 hG0 (hF.mono hsub) (hG.mono hsub)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hτ.2 ha) (mul_le_mul_of_nonneg_left
      (positiveZUpward_monotoneOn x_lasso h_regular hτ.1 hs hτ.2) hb))
      (mul_le_mul_of_nonneg_left (positiveZDownward_monotoneOn x_lasso h_regular hτ.1 hs hτ.2) hc))
  filter_upwards [h_deriv, h_diff] with σ h1 h2 hσ
  have hσs : σ ∈ Set.Icc 0 s := ⟨hσ.1, hσ.2.trans hτ.2⟩
  have h : HasDerivAt G (a * 1 + b * deriv (positiveZUpward x_lasso) σ +
      c * deriv (positiveZDownward x_lasso) σ) σ :=
    (((hasDerivAt_id' σ).const_mul a).add ((h2 hσs).1.hasDerivAt.const_mul b)).add
      ((h2 hσs).2.hasDerivAt.const_mul c)
  rw [h.deriv, mul_one]
  exact h1 hσs

/--
**Uniform bound on `Δᵋ` from an a.e. derivative bound.** The uniform bound on `Δᵋ(τ)` over
`[0,s]` behind `pathDelta_uniform_bound` and `pathDelta_uniform_bound_of_monotone`, with the a.e.
derivative bound `h_delta` (the conclusion of `positive_delta_complementarity_bound` or its
monotone version) and the a.e. differentiability `h_pos_z` of `positiveZUpward`/`positiveZDownward`
(`positiveZ_ae_differentiable` or its monotone version) taken as hypotheses.
-/
private lemma pathDelta_uniform_bound_of_deriv_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
        (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_delta : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ)
    (h_pos_z : ∀ s : ℝ, 0 < s → ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  obtain ⟨C, hC, h_deriv⟩ := h_delta
  refine ⟨C, hC, fun s hs δ hδ => ?_⟩
  filter_upwards [h_deriv s hs (C * δ / s) (by positivity), Ioo_mem_nhdsGT one_pos]
    with ε hε hε1 τ hτ
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε1.1 hε1.2)
  refine (le_add_positiveZ_of_ae_deriv_le (a := C / Real.log (1 / ε) + C * δ / s)
    (b := C / Real.log (1 / ε)) (c := C) h_regular (h_pos_z s hs)
    (pathDelta_ac M ε (u ε) x_lasso s hs.le (hu ε hε1.1).cont_diff.continuous hlog.ne' h_regular)
    (pathDelta_zero M ε (u ε) x_lasso) (by positivity) (by positivity) hC.le ?_ τ hτ).trans_eq ?_
  · filter_upwards [hε] with σ hσ hmem
    exact (hσ hmem).trans_eq (by ring)
  · rw [add_mul, div_mul_cancel₀ _ hs.ne']
    ring

/--
Section 4.6, Eq. (4.15) restated as a bound holding **uniformly over `[0, s]`**, not just at the
endpoint `τ = s`. This is the key extra ingredient needed for `positive_energy_integrated_bound`:
integrating the energy differential inequality requires controlling `Δᵋ(τ)` at *every* `τ ≤ s`
(it appears under a square root inside the integrand), not merely its value at `s`.

Informal proof: Apply `positive_delta_complementarity_bound`'s a.e. derivative bound for `Δᵋ` on
`[0, s]`, together with the absolute continuity of `Δᵋ` (`pathDelta_ac`) and of the majorant
`G(τ) = C(1/L·(τ + z↑(τ)) + z↓(τ)) + Cδ/s·τ` (`G_ac`), to conclude via `bound_of_deriv_bound`
that `Δᵋ(τ') ≤ G(τ')` for *every* `τ' ∈ [0, s]` (not just `τ' = s`), by applying that FTC-comparison
lemma with upper endpoint `τ'` instead of `s` (restricting the `[0,s]`-facts to `[0,τ']` via
`AbsolutelyContinuousOnInterval.mono` and the trivial set inclusion `Icc 0 τ' ⊆ Icc 0 s`). Since
`G` is monotone nondecreasing on `[0, s]` (a sum of the identity, `positiveZUpward_monotoneOn`,
and `positiveZDownward_monotoneOn`, each with a nonnegative coefficient), `G(τ') ≤ G(s)` for
`τ' ≤ s`, giving the uniform bound `Δᵋ(τ') ≤ G(s)` for all `τ' ∈ [0, s]`.
-/
private lemma pathDelta_uniform_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  exact pathDelta_uniform_bound_of_deriv_bound M r lambda β u hu x_lasso
    (positive_delta_complementarity_bound M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_local_affine h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable x_lasso s hs h_local_affine h_regular)
    h_regular

/--
Monotone-case analogue of `pathDelta_uniform_bound`: the same uniform bound on `Δᵋ(τ)` over
`[0,s]`, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: identical to `pathDelta_uniform_bound`'s proof, with the single change that
`positive_delta_complementarity_bound` is replaced by
`positive_delta_complementarity_bound_of_monotone` (`Bounds/Delta.lean`) to obtain the a.e.
derivative bound for `Δᵋ`; the FTC-comparison argument via `bound_of_deriv_bound` and the
monotonicity of `G` (`positiveZUpward_monotoneOn`/`positiveZDownward_monotoneOn`, which hold
unconditionally, not just under `h_mono`) are unchanged. Citation: `docs/Lasso.md`, Sec. 4.6,
Eq. (4.15), and Sec. 3.1/4.7 for the monotone specialization.
-/
private lemma pathDelta_uniform_bound_of_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  exact pathDelta_uniform_bound_of_deriv_bound M r lambda β u hu x_lasso
    (positive_delta_complementarity_bound_of_monotone M r lambda β u hdata hβ hu x_lasso
      hx_lasso h_mono h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable_of_monotone x_lasso s hs h_mono h_regular)
    h_regular

-- The function τ ↦ 1/(1+τ*λ) is absolutely continuous on [0,s] when λ ≥ 0, s ≥ 0.
-- This uses Lipschitz continuity: denominator ≥ 1 implies the function is λ-Lipschitz.
private lemma one_div_one_plus_tau_mul_lambda_ac (lambda s : ℝ)
    (hlambda_nonneg : 0 ≤ lambda) (hs_nonneg : 0 ≤ s) :
    AbsolutelyContinuousOnInterval (fun (τ : ℝ) => 1 / (1 + τ * lambda)) 0 s := by
  set lam_nn : NNReal := ⟨lambda, hlambda_nonneg⟩ with h_lam_nn_def
  have h_lip :
      LipschitzOnWith lam_nn (fun (τ : ℝ) => 1 / (1 + τ * lambda)) (Set.uIcc (0 : ℝ) s) := by
    refine LipschitzOnWith.of_dist_le_mul (fun τ₁ hτ₁ τ₂ hτ₂ => ?_)
    have hτ₁_nonneg : 0 ≤ τ₁ := by
      rcases Set.mem_uIcc.1 hτ₁ with (⟨h, _⟩ | ⟨h₁, h₂⟩)
      · exact h
      · nlinarith
    have hτ₂_nonneg : 0 ≤ τ₂ := by
      rcases Set.mem_uIcc.1 hτ₂ with (⟨h, _⟩ | ⟨h₁, h₂⟩)
      · exact h
      · nlinarith
    have h_denom1_ne : 1 + τ₁ * lambda ≠ 0 := by nlinarith
    have h_denom2_ne : 1 + τ₂ * lambda ≠ 0 := by nlinarith
    have h_denom_nonneg : 0 ≤ (1 + τ₁ * lambda) * (1 + τ₂ * lambda) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    have h_denom_ge_one : 1 ≤ (1 + τ₁ * lambda) * (1 + τ₂ * lambda) := by
      have h1 : 1 ≤ 1 + τ₁ * lambda := by nlinarith
      have h2 : 1 ≤ 1 + τ₂ * lambda := by nlinarith
      nlinarith
    have h_num_nonneg : 0 ≤ lambda * |τ₁ - τ₂| :=
      mul_nonneg hlambda_nonneg (abs_nonneg _)
    -- Rewrite the LHS difference as a single fraction
    have h_left : 1 / (1 + τ₁ * lambda) - 1 / (1 + τ₂ * lambda) =
        (lambda * (τ₂ - τ₁)) / ((1 + τ₁ * lambda) * (1 + τ₂ * lambda)) := by
      field_simp [h_denom1_ne, h_denom2_ne]
      ring
    -- Using |a·b| = |a|·|b|, |λ|=λ, |τ₂-τ₁|=|τ₁-τ₂|, and |D| = D ≥ 0.
    -- Then a/D ≤ a when D ≥ 1 (div_le_self).
    rw [Real.dist_eq, Real.dist_eq, h_left]
    have h_goal : |lambda * (τ₂ - τ₁) / ((1 + τ₁ * lambda) * (1 + τ₂ * lambda))| ≤
        lambda * |τ₁ - τ₂| := by
      rw [abs_div, abs_of_nonneg h_denom_nonneg, abs_mul,
        abs_of_nonneg hlambda_nonneg, ← abs_neg, neg_sub]
      exact div_le_self h_num_nonneg h_denom_ge_one
    have h_lam_eq : (lam_nn : ℝ) = lambda := rfl
    simpa [h_lam_eq] using h_goal
  exact h_lip.absolutelyContinuousOnInterval

/--
Helper lemma: proves that the scaled energy function F(τ) is absolutely continuous.
Informal proof: Derived from the inner product differential continuity and path delta continuity.
(Source: docs/Lasso.md, Section 4.6)
-/
private lemma positive_energy_F_ac
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {r : EuclideanSpace ℝ ι} {lambda : ℝ}
    {s ε : ℝ} (u_eps : ℝ → EuclideanSpace ℝ ι) (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι) (hdata : ProblemData M r lambda) (hs : 0 < s)
    (hlog_ne : Real.log (1 / ε) ≠ 0)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (hdual_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts w)
    (hu_cont_diff : ContDiff ℝ 1 u_eps) :
    AbsolutelyContinuousOnInterval
      (fun (τ : ℝ) => (1 / (1 + τ * lambda)) *
        (inner ℝ (w τ) (posIntegratedTrajectoryRescaled ε u_eps τ - scaledPrimalPath x_lasso τ) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε u_eps ρ)
          (scaledPrimalPath x_lasso) τ))
      0 s := by
  have hs_nonneg : 0 ≤ s := hs.le
  -- The inner product term ⟨w(τ), zε(τ) - z(τ)⟩ is absolutely continuous on [0,s]
  have h_inner_ac :=
    inner_diff_absolutelyContinuous ε u_eps (scaledPrimalPath x_lasso) w s hs_nonneg
      hu_cont_diff.continuous hlog_ne h_regular hdual_ac
  -- The path-delta term Δε(τ) = ½‖zε(τ) - z(τ)‖_M² is absolutely continuous on [0,s]
  have h_delta_ac :=
    pathDelta_ac M ε u_eps x_lasso s hs_nonneg hu_cont_diff.continuous hlog_ne h_regular
  -- Sum of the two AC functions is AC
  have h_sum_ac := h_inner_ac.add h_delta_ac
  -- Product of two ℝ→ℝ AC functions is AC; the factor 1/(1+τλ) is AC (λ≥0 ensures denominator ≥1>0)
  exact (one_div_one_plus_tau_mul_lambda_ac lambda s hdata.lambda_nonneg hs_nonneg).mul h_sum_ac

/--
Helper lemma: algebraic bound on the integrated energy function G(s).
Informal proof: Expands (1+sλ)G(s) and uses asymptotic bounds.
(Source: docs/Lasso.md, Section 4.6)
-/
-- Core inequality for the leading term in positive_energy_G_bound.
-- For z ≥ 0, C_E > 0, C_D > 0, λ ≥ 0, s > 0:
-- (1+sλ)·C_E·(s·√(2C_D)·√z + z) ≤ s²·C·suboptimalityGap(λ,s,z)
-- where C = max(C_E·√(2C_D), C_E).
private lemma leading_term_bound
    (s lambda C_E C_D z : ℝ)
    (hs : 0 < s) (h_lambda_nonneg : 0 ≤ lambda)
    (hz_nonneg : 0 ≤ z) :
    (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt z +
    (1 + s * lambda) * C_E * z ≤
    s^2 * (max (C_E * Real.sqrt (2 * C_D)) C_E * suboptimalityGap lambda s z) := by
  set C := max (C_E * Real.sqrt (2 * C_D)) C_E
  have hC1 : C_E * Real.sqrt (2 * C_D) ≤ C := le_max_left _ _
  have hC2 : C_E ≤ C := le_max_right _ _
  -- core inequality without the (1+sλ) factor:
  -- C_E·(s·√(2C_D)·√z + z) ≤ C·(s·√z + z)
  -- which follows from C_E·√(2C_D) ≤ C (hC1) and C_E ≤ C (hC2)
  have h_core : C_E * (s * Real.sqrt (2 * C_D) * Real.sqrt z + z) ≤
      C * (s * Real.sqrt z + z) := by
    have h_termA : C_E * s * Real.sqrt (2 * C_D) * Real.sqrt z ≤ C * s * Real.sqrt z := by
      calc
        C_E * s * Real.sqrt (2 * C_D) * Real.sqrt z
        = (C_E * Real.sqrt (2 * C_D)) * (s * Real.sqrt z) := by ring
        _ ≤ C * (s * Real.sqrt z) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = C * s * Real.sqrt z := by ring
    nlinarith [h_termA, hC2, hz_nonneg]
  -- rewrite both sides to factor (1+sλ), apply h_core, then rewrite RHS
  have h_lhs_eq : (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt z +
      (1 + s * lambda) * C_E * z =
      (1 + s * lambda) * (C_E * (s * Real.sqrt (2 * C_D) * Real.sqrt z + z)) := by ring
  have h_rhs_eq : s^2 * (C * suboptimalityGap lambda s z) =
      (1 + s * lambda) * (C * (s * Real.sqrt z + z)) := by
    dsimp [suboptimalityGap]
    calc
      s^2 * (C * ((1 + lambda * s) * (Real.sqrt z / s + z / s ^ 2)))
          = C * (1 + lambda * s) * (s^2 * (Real.sqrt z / s + z / s ^ 2)) := by ring
      _ = C * (1 + lambda * s) * (s * Real.sqrt z + z) := by
        field_simp [hs.ne.symm]
      _ = (1 + s * lambda) * (C * (s * Real.sqrt z + z)) := by ring
  rw [h_lhs_eq, h_rhs_eq]
  exact mul_le_mul_of_nonneg_left h_core (by nlinarith)

-- Bounds the δ_D term using the formula for δ_D.
-- The key is that 2*C_D*δ_D is a perfect square, so √(2*C_D*δ_D) simplifies
-- and the remaining expression is an exact equality with s^2*δ/4.
private lemma delta_D_bound
    (s lambda C_E C_D δ δ_D : ℝ)
    (hs : 0 < s) (h_lambda_nonneg : 0 ≤ lambda)
    (hC_E_pos : 0 < C_E) (hC_D_pos : 0 < C_D)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_D : δ_D = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D)) :
    (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D * δ_D) ≤ s^2 * δ / 4 := by
  -- From hδ_D, compute 2*C_D*δ_D as a perfect square
  have h_radicand_sq : 2 * C_D * δ_D = ((s * δ) / (4 * (1 + s * lambda) * C_E)) ^ 2 := by
    rw [hδ_D]; field_simp [hC_D_pos.ne.symm]
  rw [h_radicand_sq]
  -- Now we have Real.sqrt (A^2) where A = (s*δ)/(4*(1+s*λ)*C_E) ≥ 0
  rw [Real.sqrt_sq (by positivity : 0 ≤ (s * δ) / (4 * (1 + s * lambda) * C_E))]
  -- Goal: (1+s*λ)*s*C_E * (s*δ/(4*(1+s*λ)*C_E)) ≤ s^2*δ/4
  -- This is an equality, so we prove equality and note it implies ≤
  have h_eq : (1 + s * lambda) * s * C_E * ((s * δ) / (4 * (1 + s * lambda) * C_E)) =
      s^2 * δ / 4 := by
    field_simp [show 1 + s * lambda ≠ 0 by nlinarith, hC_E_pos.ne.symm]
  rw [h_eq]

private lemma positive_energy_G_bound
    {ι : Type*} [Fintype ι] (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (s lambda C_E C_D L K δ δ_E δ_D : ℝ) (h_lambda_nonneg : 0 ≤ lambda)
    (hs : 0 < s) (hC_E_pos : 0 < C_E) (hC_D_pos : 0 < C_D) (hδ_nonneg : 0 ≤ δ)
    (hK : K = C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      C_E * Real.sqrt (2 * C_D * δ_D) + C_E / L + δ_E)
    (hR : (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      (1 + s * lambda) * s * C_E / L +
      (1 + s * lambda) * C_E / L * positiveZUpward x_lasso s ≤ s ^ 2 * δ / 2)
    (hδ_E : δ_E = s * δ / (4 * (1 + s * lambda)))
    (hδ_D : δ_D = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D)) :
    (1 + s * lambda) *
        (K * s + C_E / L * positiveZUpward x_lasso s + C_E * positiveZDownward x_lasso s) ≤
      s ^ 2 * (max (C_E * Real.sqrt (2 * C_D)) C_E *
        suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  have h_expand : (1 + s * lambda) *
      (K * s + C_E / L * positiveZUpward x_lasso s + C_E * positiveZDownward x_lasso s) =
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D * δ_D) +
      (1 + s * lambda) * s * C_E / L +
      (1 + s * lambda) * s * δ_E +
      (1 + s * lambda) * C_E / L * positiveZUpward x_lasso s +
      (1 + s * lambda) * C_E * positiveZDownward x_lasso s := by
    rw [hK]
    ring
  rw [h_expand]
  -- z ≥ 0 because the integrand (1+u)·max(0,…) is nonnegative on [0,s]
  have hz_nonneg : 0 ≤ positiveZDownward x_lasso s := by
    simp only [positiveZDownward_def]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg hs.le fun u hu =>
        mul_nonneg (by linarith [hu.1]) (le_max_left 0 _)
  have h_leading := leading_term_bound s lambda C_E C_D (positiveZDownward x_lasso s)
    hs h_lambda_nonneg hz_nonneg
  have h_delta_D := delta_D_bound s lambda C_E C_D δ δ_D
    hs h_lambda_nonneg hC_E_pos hC_D_pos hδ_nonneg hδ_D
  have h_delta_E : (1 + s * lambda) * s * δ_E ≤ s^2 * δ / 4 := by
    rw [hδ_E]
    have h_eq : (1 + s * lambda) * s * (s * δ / (4 * (1 + s * lambda))) = s^2 * δ / 4 := by
      field_simp [show 1 + s * lambda ≠ 0 by nlinarith]
    rw [h_eq]
  linarith [h_leading, h_delta_D, h_delta_E, hR]

/-- Terms that are multiples of `1 / log (1 / ε)` or of its square root are eventually below any
positive bound as `ε → 0⁺`. -/
private lemma eventually_log_remainder_le (a b c x y z : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * Real.sqrt (x / Real.log (1 / ε) * y) + b / Real.log (1 / ε) +
      c / Real.log (1 / ε) * z ≤ η := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h := ((((hlog.const_div_atTop x).mul_const y).sqrt.const_mul a).add
    (hlog.const_div_atTop b)).add ((hlog.const_div_atTop c).mul_const z)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h.eventually_le_const hη

/-- The square root of the uniform bound on `Δᵋ`, split into its three terms. -/
private lemma sqrt_two_mul_delta_bound_le {C : ℝ} (hC : 0 ≤ C) (L X Z δ : ℝ) :
    Real.sqrt (2 * (C * (1 / L * X + Z) + C * δ)) ≤
      Real.sqrt (2 * C / L * X) + Real.sqrt (2 * C) * Real.sqrt Z + Real.sqrt (2 * C * δ) := by
  rw [show 2 * (C * (1 / L * X + Z) + C * δ) = 2 * C / L * X + 2 * C * Z + 2 * C * δ by ring,
    ← Real.sqrt_mul (by positivity) Z]
  exact (Real.sqrt_add_le_add_sqrt _ _).trans
    (add_le_add (Real.sqrt_add_le_add_sqrt _ _) le_rfl)

/--
**Integrated energy bound from the energy differential inequality.** The bound behind
`positive_energy_integrated_bound` and `positive_energy_integrated_bound_of_monotone`, with the
three analytic inputs taken as hypotheses: the a.e. energy differential inequality `h_energy` (the
conclusion of `positive_energy_differential_inequality` or its monotone version), the uniform
bound `h_delta` on `Δᵋ` (`pathDelta_uniform_bound` or its monotone version), and the a.e.
differentiability `h_pos_z` of `positiveZUpward`/`positiveZDownward`
(`positiveZ_ae_differentiable` or its monotone version).
-/
private lemma positive_energy_integrated_bound_of_differential_inequality
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_energy : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ
        ≤ C *
          (Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) τ) +
            1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ)
    (h_delta : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ)
    (h_pos_z : ∀ s : ℝ, 0 < s → ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  obtain ⟨C_E, hC_E, hE⟩ := h_energy
  obtain ⟨C_D, hC_D, hD⟩ := h_delta
  have hlambda : 0 ≤ lambda := hdata.lambda_nonneg
  refine ⟨max (C_E * Real.sqrt (2 * C_D)) C_E, lt_max_of_lt_right hC_E, fun s hs δ hδ => ?_⟩
  -- The two slack parameters are proportional to the target `δ`.
  obtain ⟨δ_E, hδ_E⟩ : ∃ x, x = s * δ / (4 * (1 + s * lambda)) := ⟨_, rfl⟩
  obtain ⟨δ_D, hδ_D⟩ : ∃ x, x = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D) := ⟨_, rfl⟩
  have hδ_E0 : 0 < δ_E := by rw [hδ_E]; positivity
  have hδ_D0 : 0 < δ_D := by rw [hδ_D]; positivity
  filter_upwards [hE s hs δ_E hδ_E0, hD s hs δ_D hδ_D0, Ioo_mem_nhdsGT one_pos,
    eventually_log_remainder_le ((1 + s * lambda) * s * C_E) ((1 + s * lambda) * s * C_E)
      ((1 + s * lambda) * C_E) (2 * C_D) (s + positiveZUpward x_lasso s)
      (positiveZUpward x_lasso s) (show 0 < s ^ 2 * δ / 2 by positivity)] with ε hEε hDε hε hR
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε.1 hε.2)
  have hden : 0 < 1 + s * lambda := by positivity
  obtain ⟨K, hK⟩ : ∃ x, x = C_E * Real.sqrt (2 * C_D / Real.log (1 / ε) *
      (s + positiveZUpward x_lasso s)) +
      C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      C_E * Real.sqrt (2 * C_D * δ_D) + C_E / Real.log (1 / ε) + δ_E := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine le_trans ?_ (positive_energy_G_bound x_lasso s lambda C_E C_D _ K δ δ_E δ_D hlambda hs
    hC_E hC_D hδ.le hK hR hδ_E hδ_D)
  rw [← div_le_iff₀' hden, ← one_div_mul_eq_div]
  -- Integrate `F' ≤ K + (C_E / L) z↑' + C_E z↓'` for `F(τ) = Eᵋ(τ) / (1 + τ λ)`.
  refine le_add_positiveZ_of_ae_deriv_le h_regular (h_pos_z s hs)
    (positive_energy_F_ac (u ε) x_lasso w hdata hs hL.ne' h_regular hdual.absolutely_continuous
      (hu ε hε.1).cont_diff) (by simp only [initial_positive_energy_zero, mul_zero]) hK0
    (by positivity) hC_E.le ?_ s ⟨hs.le, le_rfl⟩
  filter_upwards [hEε] with τ hτ hmem
  have h := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (hDε τ hmem) zero_le_two)).trans (sqrt_two_mul_delta_bound_le hC_D.le _ _ _ _)) hC_E.le
  refine (hτ hmem).trans ?_
  calc
    _ = C_E * Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) τ) + C_E / Real.log (1 / ε) + δ_E +
        C_E / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
        C_E * deriv (positiveZDownward x_lasso) τ := by ring
    _ ≤ _ := by
      rw [hK]
      linarith only [h]

/--
Helper lemma: integration of `positive_energy_differential_inequality`.
This uses the FTC and the boundary condition `initial_positive_energy_zero` to conclude
an upper bound on the energy $E^\varepsilon(s)$.

Informal proof reference: `docs/Lasso.md`, Section 4.6.

Strategy (Eq. (806)–(816) of `docs/Lasso.md`, formalized without assuming a specific relation
between `C_E` and `C_D`): write `F(τ) = (1/(1+τλ))·Eᵋ(τ)`. `positive_energy_differential_inequality`
gives `deriv F τ ≤ C_E·(√(2Δᵋ(τ)) + 1/L·(1 + z↑'(τ)) + z↓'(τ)) + δ_E` a.e. on `[0,s]`, with a
constant `C_E` uniform in `s` (`Bounds/Energy.lean`'s `energy_complementarity_bound`, redesigned
to hold a.e. rather than pointwise-everywhere — see that file's docstring for why the "kink"
case is discarded for free). `pathDelta_uniform_bound` gives `Δᵋ(τ) ≤ D` uniformly on `[0,s]`,
where `D = C_D·(1/L·(s+z↑(s)) + z↓(s)) + C_D·δ_D`. Bounding `√(2Δᵋ(τ)) ≤ √(2D)` and splitting
`√(2D)` via `Real.sqrt_add_le_add_sqrt` isolates a term `C_E·√(2C_D)·√(z↓(s))` (matching
`suboptimalityGap`'s leading term) from an `ε`-vanishing remainder (→ 0 as `ε → 0` since
`1/log(1/ε) → 0`) and a `δ_E, δ_D`-controllable remainder. Choosing `C := max(C_E·√(2C_D), C_E)`
and `δ_E, δ_D` proportional to the target `δ`/4 absorbs the controllable remainder into `δ`;
the `ε`-vanishing remainder is handled by the `∀ᶠ ε in 𝓝[>] 0` filter.
-/
lemma positive_energy_integrated_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  exact positive_energy_integrated_bound_of_differential_inequality M Mdagger r lambda β u hdata hu
    x_lasso w hdual h_regular
    (positive_energy_differential_inequality M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w
      hdual hdual_selected h_regular h_lipschitz h_local_affine)
    (pathDelta_uniform_bound M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_local_affine h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable x_lasso s hs h_local_affine h_regular)

/--
Monotone-case analogue of `positive_energy_integrated_bound`: the same integrated energy
bound, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: identical to `positive_energy_integrated_bound`'s proof (write `F(τ) =
(1/(1+τλ))·Eᵋ(τ)`, integrate the a.e. derivative bound via FTC, bound `Δᵋ` uniformly, split the
square root, and absorb the controllable remainder), with every ingredient sourced from the
monotone-case chain: `energy_complementarity_bound_of_monotone` (`Bounds/Energy.lean`) for the
derivative bound and `pathDelta_uniform_bound_of_monotone` for the uniform `Δᵋ` bound; the
algebraic assembly (`positive_energy_G_bound`) is the same.
Citation: `docs/Lasso.md`, Section 4.6, Eq. (806)–(816), and Sec. 3.1/4.7 for the
monotone specialization.
-/
lemma positive_energy_integrated_bound_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  exact positive_energy_integrated_bound_of_differential_inequality M Mdagger r lambda β u hdata hu
    x_lasso w hdual h_regular
    (positive_energy_differential_inequality_of_monotone M Mdagger r lambda β u hdata hβ hu
      x_lasso hx_lasso w hdual hdual_selected h_regular h_lipschitz h_mono)
    (pathDelta_uniform_bound_of_monotone M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_mono h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable_of_monotone x_lasso s hs h_mono h_regular)

omit [Fintype ι] in
/-- The time average of the positive flow is coordinatewise nonnegative, for every real `t`: for
`t < 0` both `1 / t` and `∫₀ᵗ` are nonpositive. -/
private lemma posAverageTrajectory_nonneg (u : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    Nonnegative (posAverageTrajectory u t) := by
  intro i
  simp only [posAverageTrajectory, euclideanOf, WithLp.equiv_symm_apply]
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg (one_div_nonneg.2 ht) (intervalIntegral.integral_nonneg ht
      fun v _ => posEffectiveParameter_nonnegative u v i)
  · rw [intervalIntegral.integral_symm]
    exact mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.2 ht)
      (neg_nonpos.2 (intervalIntegral.integral_nonneg ht
        fun v _ => posEffectiveParameter_nonnegative u v i))

omit [Fintype ι] in
/-- The averaged positive trajectory is the rescaled integrated trajectory divided by `s`. -/
private lemma inv_smul_posIntegratedTrajectoryRescaled (ε s : ℝ) (u : ℝ → EuclideanSpace ℝ ι) :
    s⁻¹ • posIntegratedTrajectoryRescaled ε u s =
      posAverageTrajectory u (posTimeFromRescaled ε s) := by
  ext i
  simp only [posIntegratedTrajectoryRescaled, posAverageTrajectory, posIntegratedTrajectory,
    euclideanOf, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [posTimeFromRescaled_def, one_div (s / 4 * _), mul_inv, inv_div]
  ring

/--
**Positive-lasso suboptimality from the integrated energy bound.** The bound on the positive-lasso
objective behind `positive_path_energy_bound` and `positive_path_energy_bound_of_monotone`, with
the integrated energy bound `h_int` (the conclusion of `positive_energy_integrated_bound` or its
monotone version) taken as a hypothesis.
-/
private theorem positive_path_energy_bound_of_integrated_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_int : ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s ^ 2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ)) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  obtain ⟨C, hC, h_energy⟩ := h_int
  refine ⟨C, hC, fun s hs δ hδ => ?_⟩
  filter_upwards [h_energy s hs δ hδ] with ε hε
  have hx : s⁻¹ • scaledPrimalPath x_lasso s = x_lasso s := inv_smul_smul₀ hs.ne' _
  have hw : matVec M (s⁻¹ • scaledPrimalPath x_lasso s) + lcpQ r lambda s = s⁻¹ • w s := by
    rw [(hdual_selected s hs.le).1, ← lcpQ_smul_eq_parametricLcpQ r lambda s hs.ne', smul_add,
      inv_smul_smul₀ hs.ne']
    exact (add_comm _ _).trans (congrArg _ (matVec_smul_eq M _ _))
  have hgap := positiveLassoObjective_eq_energy M r lambda s (scaledPrimalPath x_lasso s)
    (posIntegratedTrajectoryRescaled ε (u ε) s) (w s) (hx.symm ▸ (hx_lasso s hs).1)
    (inv_smul_posIntegratedTrajectoryRescaled ε s (u ε) ▸ posAverageTrajectory_nonneg _ _) hw
    hdata.psd.symm
  rw [hx, inv_smul_posIntegratedTrajectoryRescaled, inv_pow] at hgap
  rw [posLassoMin_eq_of_isPositiveLassoMinimizer M r lambda s (x_lasso s) (hx_lasso s hs)]
  linarith only [hgap.trans_le ((inv_mul_le_iff₀ (pow_pos hs 2)).2 hε)]

/--
Section 4.6 final estimate: the `Δε` control implies the positive-lasso
objective suboptimality bound of Theorem 3.2.

Informal proof reference: `docs/Lasso.md`, Section 4.6.

Informal Proof Outline:
1. Use `positiveLassoObjective_eq_energy` to rewrite the objective gap
   `Lasso(xε) - Lasso(x)` as `1/s^2 * E^\varepsilon(s)`.
2. Apply `positive_energy_differential_inequality` to bound the derivative of `E^\varepsilon(\tau)`.
3. Integrate this bound from `τ = 0` to `τ = s`.
4. Use `initial_positive_energy_zero` to show that the integral evaluates
   exactly to `E^\varepsilon(s)`.
5. Substitute the integrated `Δ^\varepsilon(τ)` bound from `positive_path_delta_bound`.
6. Conclude the limit bound for `E^\varepsilon(s) / s^2`, which matches
   `suboptimalityGap` as `ε → 0`.
-/
theorem positive_path_energy_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  exact positive_path_energy_bound_of_integrated_bound M r lambda u hdata x_lasso hx_lasso w
    hdual_selected
    (positive_energy_integrated_bound M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w
      hdual hdual_selected h_regular h_lipschitz h_local_affine)

/--
Monotone-case analogue of `positive_path_energy_bound`: the same positive-lasso suboptimality
bound, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: purely mechanical — identical to `positive_path_energy_bound`'s proof
verbatim (the algebraic identification of the objective gap with `s⁻² · Eᵋ(s)` via
`positiveLassoObjective_eq_energy`, `posLassoMin_eq_of_isPositiveLassoMinimizer`, etc. does not
touch `h_local_affine`/`h_mono` at all), with the single substitution of
`positive_energy_integrated_bound_of_monotone` for `positive_energy_integrated_bound` to obtain
`⟨C, hC_pos, h_energy_bound⟩`. Citation: `docs/Lasso.md`, Section 4.6 (concluding calculation
of Theorem 3.2), and Sec. 3.1/4.7 for the monotone specialization.
-/
theorem positive_path_energy_bound_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  exact positive_path_energy_bound_of_integrated_bound M r lambda u hdata x_lasso hx_lasso w
    hdual_selected
    (positive_energy_integrated_bound_of_monotone M Mdagger r lambda β u hdata hβ hu x_lasso
      hx_lasso w hdual hdual_selected h_regular h_lipschitz h_mono)

/-! ## Positive-lasso main theorems -/

/--
Theorem 3.2: an approximate connection to the positive lasso minimum in the
general case.

Informal proof reference: `docs/Lasso.md`, Section 4.6.  This theorem is now
placed after the delta and energy estimates that prove it.

**Hypotheses beyond `docs/Lasso.md`:** the paper's Theorem 3.2 states only that
`μ ↦ x(μ)` is absolutely continuous on compact subsets of `(0, ∞)` (`h_regular` here). The two
additional hypotheses `h_lipschitz`/`h_local_affine` on the *selected* scaled path are a
deliberate, documented departure needed to make the differentiate-then-integrate argument of
Section 4.6 rigorous (the paper's own proof writes `d z_i(s)/ds` freely without addressing
differentiability); they match what this codebase's Delta-bound half
(`Bounds/Delta.lean`'s `positive_path_delta_bound`) already independently required. See
`docs/Lasso_formalization_report.md` for the full discussion.
-/
theorem pos_lasso_connection_approx
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso)
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  obtain ⟨Mdagger, w, hdual, hdual_selected⟩ :=
    exists_dual_certificate_for_positive_path M r lambda x_lasso hdata hx_lasso
  have h_reg_nonneg :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso) :=
    scaledPrimalPath_regular_of_path_regular
      M r lambda x_lasso hdata hx_lasso h_regular
  exact positive_path_energy_bound
    M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w hdual hdual_selected h_reg_nonneg
    h_lipschitz h_local_affine

/-- Extends coordinatewise monotonicity of `μ ↦ μ x(μ)` from `(0,∞)` (as given by the
Theorem 3.1/3.2 hypothesis) to all of `[0,∞)`, using that the scaled path vanishes and is
coordinatewise nonnegative at `μ = 0`. Reused by both `monotone_positive_path_lipschitz` and
`pos_lasso_connection_monotone`. -/
private lemma scaledPrimalPath_mono_of_monotoneOn
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i, MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    ∀ μ ν, 0 ≤ μ → μ ≤ ν → ∀ i,
      (scaledPrimalPath x_lasso μ) i ≤ (scaledPrimalPath x_lasso ν) i := by
  have hx_nonneg : ∀ μ > 0, ∀ i, 0 ≤ x_lasso μ i := fun μ hμ i => (hx_lasso μ hμ).1 i
  have hz_coord : ∀ μ i, (scaledPrimalPath x_lasso μ) i = μ * x_lasso μ i := by
    intro μ i; simp [scaledPrimalPath, smul_eq_mul]
  have hz_nonneg : ∀ ν, 0 ≤ ν → ∀ i, 0 ≤ (scaledPrimalPath x_lasso ν) i := by
    intro ν hν i
    rcases eq_or_lt_of_le hν with rfl | hν_pos
    · simp [hz_coord]
    · rw [hz_coord]; exact mul_nonneg hν_pos.le (hx_nonneg ν hν_pos i)
  intro μ ν hμ hμν i
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [hz_coord]; simpa using hz_nonneg ν hμν i
  · rw [hz_coord, hz_coord]
    exact h_monotone i (Set.mem_Ioi.mpr hμ_pos)
      (Set.mem_Ioi.mpr (lt_of_lt_of_le hμ_pos hμν)) hμν

/-- Lemma 4.12, strong form: under the monotonicity hypothesis of Theorem 3.1, the scaled
positive-Lasso path `z(μ) = μ x(μ)` is locally *Lipschitz* on `[0,∞)` — not merely absolutely
continuous. `monotone_positive_path_regular` below is the AC corollary; the stronger Lipschitz
fact is exposed separately because `pos_lasso_connection_monotone` needs it directly to invoke
`positive_path_energy_bound_of_monotone`. -/
theorem monotone_positive_path_lipschitz
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i, MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso) := by
  set z := scaledPrimalPath x_lasso with hz_def
  -- Lemma 4.11's dual certificate for the scaled path (already proved, this file).
  obtain ⟨Mdagger, w, hdual, hdual_selected⟩ :=
    exists_dual_certificate_for_positive_path M r lambda x_lasso hdata hx_lasso
  -- Reorder `hdual_selected`'s stationarity equation into the `isLCP`-with-swapped-sum shape
  -- required by `locallyLipschitzOnCompacts_of_matVec_lipschitz`.
  have h_lcp : ∀ μ, 0 ≤ μ → isLCP M (parametricLcpQ r lambda μ) (z μ)
      (matVec M (z μ) + parametricLcpQ r lambda μ) := by
    intro μ hμ
    obtain ⟨hweq, hwnn, hznn, hcomp⟩ := hdual_selected μ hμ
    have hv_eq : matVec M (z μ) + parametricLcpQ r lambda μ = w μ := by rw [hweq]; abel
    exact ⟨by abel, hv_eq ▸ hwnn, hznn, hv_eq ▸ hcomp⟩
  -- Monotonicity of `z`, extended from `(0,∞)` to `[0,∞)` via `z 0 = 0 ≤ z ν`.
  have h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν → ∀ i, z μ i ≤ z ν i :=
    scaledPrimalPath_mono_of_monotoneOn M r lambda x_lasso hx_lasso h_monotone
  -- `matVec M z` and `matVec M z + q` are both locally Lipschitz on `[0, ∞)`, since they agree
  -- there with the (Lipschitz, by Lemma 4.11) dual path `w` up to the (affine, hence Lipschitz)
  -- term `parametricLcpQ r lambda`.
  have hMz_lip : LocallyLipschitzOnCompacts (fun μ => matVec M (z μ)) := by
    refine ⟨fun a b ha hab => ?_⟩
    obtain ⟨Kw, hKw, hw⟩ := hdual.locally_lipschitz.lipschitz_on_Icc a b ha hab
    obtain ⟨Kq, hKq, hq⟩ :=
      (parametricLcpQ_locallyLipschitzOnCompacts r lambda).lipschitz_on_Icc a b ha hab
    refine ⟨Kw + Kq, add_nonneg hKw hKq, fun μ hμ ν hν => ?_⟩
    have heqμ : matVec M (z μ) = w μ - parametricLcpQ r lambda μ := by
      rw [(hdual_selected μ (le_trans ha hμ.1)).1]; abel
    have heqν : matVec M (z ν) = w ν - parametricLcpQ r lambda ν := by
      rw [(hdual_selected ν (le_trans ha hν.1)).1]; abel
    rw [heqμ, heqν]
    calc ‖(w μ - parametricLcpQ r lambda μ) - (w ν - parametricLcpQ r lambda ν)‖
        = ‖(w μ - w ν) - (parametricLcpQ r lambda μ - parametricLcpQ r lambda ν)‖ := by abel_nf
      _ ≤ ‖w μ - w ν‖ + ‖parametricLcpQ r lambda μ - parametricLcpQ r lambda ν‖ := norm_sub_le _ _
      _ ≤ Kw * |μ - ν| + Kq * |μ - ν| := add_le_add (hw μ hμ ν hν) (hq μ hμ ν hν)
      _ = (Kw + Kq) * |μ - ν| := by ring
  have hw_lip : LocallyLipschitzOnCompacts
      (fun μ => matVec M (z μ) + parametricLcpQ r lambda μ) := by
    refine ⟨fun a b ha hab => ?_⟩
    obtain ⟨K, hK, hKbound⟩ := hdual.locally_lipschitz.lipschitz_on_Icc a b ha hab
    refine ⟨K, hK, fun μ hμ ν hν => ?_⟩
    have heqμ : matVec M (z μ) + parametricLcpQ r lambda μ = w μ := by
      rw [(hdual_selected μ (le_trans ha hμ.1)).1]; abel
    have heqν : matVec M (z ν) + parametricLcpQ r lambda ν = w ν := by
      rw [(hdual_selected ν (le_trans ha hν.1)).1]; abel
    rw [heqμ, heqν]
    exact hKbound μ hμ ν hν
  -- Lemma 4.12: complementarity + monotonicity pin down `z` as locally Lipschitz, no LCP
  -- solution-uniqueness needed (see `locallyLipschitzOnCompacts_of_matVec_lipschitz`).
  exact locallyLipschitzOnCompacts_of_matVec_lipschitz M r lambda z
    hdata.psd hdata.r_mem_span hdata.lambda_nonneg h_lcp hMz_lip hw_lip h_mono

theorem monotone_positive_path_regular
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i, MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso) := by
  have h_lip := monotone_positive_path_lipschitz M r lambda x_lasso hdata hx_lasso h_monotone
  exact h_lip.absolutelyContinuous

/--
Theorem 3.1: under monotonicity, the positive average trajectory exactly
connects to the positive lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 4.7.  Unlike the earlier
skeleton, this statement no longer assumes compact-interval regularity as an
extra hypothesis; that regularity is supplied by `monotone_positive_path_regular`.
-/
theorem pos_lasso_connection_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i, MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    Tendsto
      (fun ε =>
        positiveLassoObjective M r lambda s
          (posAverageTrajectory (u ε) (posTimeFromRescaled ε s)))
      (𝓝[>] 0) (𝓝 (posLassoMin M r lambda s)) := by
  /-
  Informal proof. Lemma 4.12 supplies the regularity needed by Theorem 3.2. A coordinatewise
  nondecreasing Lipschitz path `z` has nonnegative derivative wherever it is differentiable, so
  `positiveZDownward x_lasso s = 0` and the upper bound of
  `positive_path_energy_bound_of_monotone` has no error term. The averaged positive trajectory is
  feasible, which gives the matching lower bound. See Sections 4.6--4.7 of
  <https://arxiv.org/abs/2509.18766>.
  -/
  have h_mono := scaledPrimalPath_mono_of_monotoneOn M r lambda x_lasso hx_lasso h_monotone
  have h_lipschitz := monotone_positive_path_lipschitz M r lambda x_lasso hdata hx_lasso h_monotone
  have h_regular := h_lipschitz.absolutelyContinuous
  obtain ⟨Mdagger, w, hdual, hdual_selected⟩ :=
    exists_dual_certificate_for_positive_path M r lambda x_lasso hdata hx_lasso
  obtain ⟨C, -, h_bound⟩ :=
    positive_path_energy_bound_of_monotone M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso
      w hdual hdual_selected h_regular h_lipschitz h_mono
  have hgap : suboptimalityGap lambda s (positiveZDownward x_lasso s) = 0 := by
    rw [positiveZDownward_eq_zero_of_monotone x_lasso s hs.le h_regular h_mono]
    simp [suboptimalityGap]
  have hlb : ∀ ε, posLassoMin M r lambda s ≤ positiveLassoObjective M r lambda s
      (posAverageTrajectory (u ε) (posTimeFromRescaled ε s)) := fun ε => by
    rw [posLassoMin_eq_of_isPositiveLassoMinimizer M r lambda s (x_lasso s) (hx_lasso s hs)]
    exact isMinOn_iff.mp (hx_lasso s hs).2 _ (posAverageTrajectory_nonneg _ _)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun ε => ha.trans_le (hlb ε), fun a ha => ?_⟩
  filter_upwards [h_bound s hs ((a - posLassoMin M r lambda s) / 2) (by linarith only [ha])]
    with ε hε
  rw [hgap, mul_zero, add_zero] at hε
  linarith only [ha, hε]

/-! ## Section 5: signed-to-positive reductions -/

/-- Positive part of a coordinate vector. -/
noncomputable def coordinatePositivePart (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => max (x i) 0)

/-- Negative part of a coordinate vector, as a nonnegative vector. -/
noncomputable def coordinateNegativePart (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => max (-(x i)) 0)

/-- Canonical signed-to-positive split `x ↦ (x_+, x_-)`. -/
noncomputable def signedCanonicalSplit (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (WithLp.equiv 2 _).symm
    (Sum.elim (coordinatePositivePart x) (coordinateNegativePart x))

/-- `signedCanonicalSplit` is `2`-Lipschitz (a coarse constant; `√2` is tight): each of the
two block coordinates is `1`-Lipschitz in the ambient coordinate (`abs_max_sub_max_le_abs`), so
`dist (signedCanonicalSplit x) (signedCanonicalSplit y) ^ 2 ≤ 2 * dist x y ^ 2 ≤ (2 * dist x y)^2`
by `EuclideanSpace.dist_sq_eq` on both sides. -/
lemma lipschitzWith_signedCanonicalSplit :
    LipschitzWith 2 (signedCanonicalSplit : EuclideanSpace ℝ ι → EuclideanSpace ℝ (ι ⊕ ι)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hsq : dist (signedCanonicalSplit x) (signedCanonicalSplit y) ^ 2 ≤
      ((2 : NNReal) * dist x y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hsplit : (∑ j : ι ⊕ ι, dist (signedCanonicalSplit x j) (signedCanonicalSplit y j) ^ 2) =
        (∑ i : ι, dist (signedCanonicalSplit x (Sum.inl i))
          (signedCanonicalSplit y (Sum.inl i)) ^ 2) +
          ∑ i : ι, dist (signedCanonicalSplit x (Sum.inr i))
            (signedCanonicalSplit y (Sum.inr i)) ^ 2 :=
      Fintype.sum_sum_type _
    rw [hsplit]
    have hterm_inl : ∀ i : ι,
        dist (signedCanonicalSplit x (Sum.inl i)) (signedCanonicalSplit y (Sum.inl i)) ^ 2 ≤
          dist (x i) (y i) ^ 2 := by
      intro i
      change dist (max (x i) 0) (max (y i) 0) ^ 2 ≤ dist (x i) (y i) ^ 2
      simp only [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs (x i) (y i) 0) 2
    have hterm_inr : ∀ i : ι,
        dist (signedCanonicalSplit x (Sum.inr i)) (signedCanonicalSplit y (Sum.inr i)) ^ 2 ≤
          dist (x i) (y i) ^ 2 := by
      intro i
      change dist (max (-(x i)) 0) (max (-(y i)) 0) ^ 2 ≤ dist (x i) (y i) ^ 2
      simp only [Real.dist_eq]
      have h := abs_max_sub_max_le_abs (-(x i)) (-(y i)) 0
      rw [neg_sub_neg, abs_sub_comm (y i) (x i)] at h
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hdxy : (∑ i : ι, dist (x i) (y i) ^ 2) = dist x y ^ 2 :=
      (EuclideanSpace.dist_sq_eq x y).symm
    have hstep :
        (∑ i : ι, dist (signedCanonicalSplit x (Sum.inl i))
            (signedCanonicalSplit y (Sum.inl i)) ^ 2) +
          ∑ i : ι, dist (signedCanonicalSplit x (Sum.inr i))
            (signedCanonicalSplit y (Sum.inr i)) ^ 2
        ≤ (∑ i : ι, dist (x i) (y i) ^ 2) + ∑ i : ι, dist (x i) (y i) ^ 2 :=
      add_le_add (Finset.sum_le_sum fun i _ => hterm_inl i)
        (Finset.sum_le_sum fun i _ => hterm_inr i)
    rw [hdxy] at hstep
    have hK : ((2 : NNReal) * dist x y : ℝ) ^ 2 = 4 * dist x y ^ 2 := by push_cast; ring
    rw [hK]
    nlinarith [sq_nonneg (dist x y)]
  have h2 : (0 : ℝ) ≤ (2 : NNReal) * dist x y := by positivity
  nlinarith [dist_nonneg (x := signedCanonicalSplit x) (y := signedCanonicalSplit y), hsq, h2]

/-- Local absolute continuity is preserved by the canonical positive/negative
split used in Section 5.

Coordinatewise `max` is Lipschitz, hence composition with an absolutely
continuous scalar path is absolutely continuous; finite products preserve the
property. This is the regularity step in Section 5.2.2 of
<https://arxiv.org/abs/2509.18766>, cross-checked with Mathlib's absolute
continuity API
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.html>.
-/
theorem signedCanonicalSplit_path_regular
    (x : ℝ → EuclideanSpace ℝ ι)
    (hx : LocallyAbsolutelyContinuousOnPositiveCompacts x) :
    LocallyAbsolutelyContinuousOnPositiveCompacts
      (fun μ => signedCanonicalSplit (x μ)) := by
  refine ⟨fun a b ha hab => ?_⟩
  -- Note: applying this via dot notation (`lipschitzWith_signedCanonicalSplit.comp_...`)
  -- causes a `whnf` timeout during unification; explicit named arguments avoid it.
  exact LipschitzWith.comp_absolutelyContinuousOnInterval
    (f := signedCanonicalSplit) (g := x) lipschitzWith_signedCanonicalSplit
    (hx.absolutelyContinuousOn_Icc a b ha hab)

/-- Difference map `(y_pos, y_neg) ↦ y_pos - y_neg`. -/
noncomputable def splitDifference (y : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => y (Sum.inl i) - y (Sum.inr i))

/-- Coordinatewise complementarity of an arbitrary signed split. -/
def SplitComplementary (y : EuclideanSpace ℝ (ι ⊕ ι)) : Prop :=
  ∀ i : ι, y (Sum.inl i) * y (Sum.inr i) = 0

/--
The quadratic part of the objective is invariant under the signed/augmented-positive
reduction, for *any* split `y = (y_pos, y_neg)` (not just a complementary one): expanding the
block matrix `[M,-M;-M,M]` and vector `[r;-r]` against `y = (a,b)` and `splitDifference y = a-b`
reduces both sides to the same bilinear expression by `augmentedMatrix_matVec`,
`inner_sumElim`, `inner_augmentedVector_sumElim`. This is the general form of the computation
in Lemma 5.1 of <https://arxiv.org/abs/2509.18766>; `lasso_objective_reduction`'s `h_quad` is
the special case `y = signedCanonicalSplit x`.
-/
lemma quadraticLoss_splitDifference_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ (ι ⊕ ι)) :
    quadraticLoss M r (splitDifference y) =
      quadraticLoss (augmentedMatrix M) (augmentedVector r) y := by
  set a : EuclideanSpace ℝ ι := euclideanOf (fun i => y (Sum.inl i)) with ha
  set b : EuclideanSpace ℝ ι := euclideanOf (fun i => y (Sum.inr i)) with hb
  have hy_eq : y = euclideanOf (Sum.elim a b) := by
    ext j
    cases j with
    | inl i => simp [euclideanOf, ha]
    | inr i => simp [euclideanOf, hb]
  have hsplit_eq : splitDifference y = a - b := by
    ext i
    change y (Sum.inl i) - y (Sum.inr i) = _
    simp [euclideanOf, ha, hb]
  rw [hsplit_eq, hy_eq, quadraticLoss, quadraticLoss, augmentedMatrix_matVec, inner_sumElim,
    inner_augmentedVector_sumElim, matVec_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_right, inner_add_right, inner_neg_right]
  ring

/-- The signed-to-positive augmentation preserves the standing problem-data
assumptions.

For `y=(y⁺,y⁻)`, the augmented quadratic form is
`⟨y, M̃y⟩ = ⟨y⁺-y⁻, M(y⁺-y⁻)⟩`, hence is nonnegative. If `r=Mq`, then
`(r,-r)=M̃(q,0)`, and the penalty parameter is unchanged. This is the block
calculation in Section 5.1.1 of <https://arxiv.org/abs/2509.18766>, consistent
with the standard PSD characterization by quadratic forms in
Boyd--Vandenberghe <https://web.stanford.edu/~boyd/cvxbook/>.
-/
theorem augmented_problem_data
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hdata : ProblemData M r lambda) :
    ProblemData (augmentedMatrix M) (augmentedVector r) lambda := by
  have hM_symm : M.IsSymm := hdata.psd.symm
  refine ⟨⟨augmentedMatrix_isSymm M hM_symm, fun y => ?_⟩, ?_, hdata.lambda_nonneg⟩
  · -- PSD: specializing `quadraticLoss_splitDifference_eq` at `r = 0` isolates the
    -- quadratic-form identity `⟨y, M̃y⟩ = ⟨splitDifference y, M (splitDifference y)⟩`.
    have hquad : inner ℝ y (matVec (augmentedMatrix M) y) =
        inner ℝ (splitDifference y) (matVec M (splitDifference y)) := by
      have h := quadraticLoss_splitDifference_eq M (0 : EuclideanSpace ℝ ι) y
      have haug0 : augmentedVector (0 : EuclideanSpace ℝ ι) = 0 := by
        ext j
        cases j with
        | inl i => simp [augmentedVector]
        | inr i => simp [augmentedVector]
      rw [quadraticLoss, quadraticLoss, haug0, inner_zero_left, inner_zero_left, sub_zero,
        sub_zero] at h
      linarith [h]
    rw [hquad]
    exact hdata.psd.nonneg (splitDifference y)
  · -- `r = Mq` lifts to `augmentedVector r = augmentedMatrix M · (q, 0)`.
    obtain ⟨q, hq⟩ := hdata.r_mem_span
    refine ⟨euclideanOf (Sum.elim q 0), ?_⟩
    rw [augmentedMatrix_matVec]
    have h0 : matVec M (0 : EuclideanSpace ℝ ι) = 0 := by ext i; simp [matVec, euclideanOf]
    simp only [show (WithLp.toLp 2 (0 : ι → ℝ) : EuclideanSpace ℝ ι) = 0 from rfl, h0, sub_zero,
      add_zero, hq]
    rfl

/-- Coordinatewise bound behind Lemma 5.1(1): for a nonnegative pair `(y_pos, y_neg)`,
`|y_pos - y_neg| ≤ y_pos + y_neg`, with equality iff one of the two vanishes. Extracted since
both `lasso_split_objective_le` and `lasso_split_objective_eq_iff_complementary` need it. -/
lemma abs_sub_le_add_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| ≤ p + q :=
  calc |p - q| ≤ |p| + |q| := abs_sub _ _
    _ = p + q := by rw [abs_of_nonneg hp, abs_of_nonneg hq]

/--
Lemma 5.1(1), inequality part: any nonnegative split gives an augmented positive
objective no smaller than the signed lasso objective of its difference.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(1).
-/
lemma lasso_split_objective_le
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι)) (hy : Nonnegative y)
    (hpenalty : 0 ≤ lambda + 1 / μ) :
    lassoObjective M r lambda μ (splitDifference y) ≤
      positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(1)):
  -- The signed lasso objective evaluates the L1 norm |x|. The augmented positive objective
  -- evaluates the sum of the positive and negative components (y_pos + y_neg).
  -- By the triangle inequality, |y_pos - y_neg| <= y_pos + y_neg for any nonnegative components.
  -- This makes the signed objective always less than or equal to the augmented positive objective.
  dsimp only [positiveLassoObjective]
  rw [lassoObjective, lassoObjective, quadraticLoss_splitDifference_eq]
  gcongr
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  change (∑ i, ‖(splitDifference y) i‖) ≤ ∑ j, ‖y j‖
  have h_sum_rhs :
      (∑ j : ι ⊕ ι, ‖y j‖) = (∑ i : ι, ‖y (Sum.inl i)‖) + ∑ i : ι, ‖y (Sum.inr i)‖ :=
    Fintype.sum_sum_type _
  rw [h_sum_rhs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change |y (Sum.inl i) - y (Sum.inr i)| ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hy (Sum.inl i)), abs_of_nonneg (hy (Sum.inr i))]
  exact abs_sub_le_add_of_nonneg (hy (Sum.inl i)) (hy (Sum.inr i))

/--
Lemma 5.1(1), equality criterion: equality holds exactly for complementary
positive and negative parts.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(1).
-/
lemma lasso_split_objective_eq_iff_complementary
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι)) (hy : Nonnegative y)
    (hpenalty : 0 < lambda + 1 / μ) :
    lassoObjective M r lambda μ (splitDifference y) =
        positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y ↔
      SplitComplementary y := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(1)):
  -- Equality in the triangle inequality |y_pos - y_neg| <= y_pos + y_neg holds if and only if
  -- y_pos and y_neg have disjoint support. Since they are nonnegative, this is equivalent
  -- to the complementarity condition y_pos * y_neg = 0 for all coordinates.
  dsimp only [positiveLassoObjective]
  rw [lassoObjective, lassoObjective, quadraticLoss_splitDifference_eq,
    add_right_inj, mul_right_inj' (ne_of_gt hpenalty)]
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  change (∑ i, ‖(splitDifference y) i‖) = (∑ j, ‖y j‖) ↔ _
  have h_sum_rhs :
      (∑ j : ι ⊕ ι, ‖y j‖) = (∑ i : ι, ‖y (Sum.inl i)‖) + ∑ i : ι, ‖y (Sum.inr i)‖ :=
    Fintype.sum_sum_type _
  rw [h_sum_rhs, ← Finset.sum_add_distrib]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset ι),
      ‖(splitDifference y) i‖ ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖ := by
    intro i _
    change |y (Sum.inl i) - y (Sum.inr i)| ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (hy (Sum.inl i)), abs_of_nonneg (hy (Sum.inr i))]
    exact abs_sub_le_add_of_nonneg (hy (Sum.inl i)) (hy (Sum.inr i))
  rw [Finset.sum_eq_sum_iff_of_le hterm_le]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    change |y (Sum.inl i) - y (Sum.inr i)| = ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖ at hi
    have hai : 0 ≤ y (Sum.inl i) := hy (Sum.inl i)
    have hbi : 0 ≤ y (Sum.inr i) := hy (Sum.inr i)
    simp only [Real.norm_eq_abs, abs_of_nonneg hai, abs_of_nonneg hbi] at hi
    rcases abs_cases (y (Sum.inl i) - y (Sum.inr i)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq] at hi; nlinarith
    · rw [heq] at hi; nlinarith
  · intro hcomp i _
    have hcompi := hcomp i
    change |y (Sum.inl i) - y (Sum.inr i)| = ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
    have hai : 0 ≤ y (Sum.inl i) := hy (Sum.inl i)
    have hbi : 0 ≤ y (Sum.inr i) := hy (Sum.inr i)
    simp only [Real.norm_eq_abs, abs_of_nonneg hai, abs_of_nonneg hbi]
    rcases mul_eq_zero.mp hcompi with h0 | h0
    · rw [h0, abs_of_nonpos (by linarith)]; ring
    · rw [h0, abs_of_nonneg (by linarith)]; ring

/--
Canonical objective equality for the split `x = x_+ - x_-`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1.
-/
lemma lasso_objective_reduction
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Nonnegative (signedCanonicalSplit x) ∧
      lassoObjective M r lambda μ x =
        positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ
          (signedCanonicalSplit x) := by
  constructor
  · -- Nonnegative (signedCanonicalSplit x)
    intro j
    cases j <;>
      simp [signedCanonicalSplit, coordinatePositivePart, coordinateNegativePart, euclideanOf]
  · -- lassoObjective equality
    have h_split : splitDifference (signedCanonicalSplit x) = x := by
      ext i
      change max (x i) 0 - max (-x i) 0 = x i
      rcases le_total 0 (x i) with hpos | hneg
      · rw [max_eq_left hpos, max_eq_right (by linarith)]
        linarith
      · rw [max_eq_right hneg, max_eq_left (by linarith)]
        linarith
    have h_norm :
        ‖(WithLp.equiv 1 (ι → ℝ)).symm x‖ =
          ‖(WithLp.equiv 1 (ι ⊕ ι → ℝ)).symm (signedCanonicalSplit x)‖ := by
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
      change (∑ i, ‖x i‖) = ∑ j, ‖signedCanonicalSplit x j‖
      have h_sum_rhs :
          (∑ j : ι ⊕ ι, ‖signedCanonicalSplit x j‖) =
            (∑ i : ι, ‖signedCanonicalSplit x (Sum.inl i)‖) +
              ∑ i : ι, ‖signedCanonicalSplit x (Sum.inr i)‖ := by
        exact Fintype.sum_sum_type _
      rw [h_sum_rhs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change ‖x i‖ = ‖max (x i) 0‖ + ‖max (-x i) 0‖
      simp only [Real.norm_eq_abs]
      rcases le_total 0 (x i) with hpos | hneg
      · have hm1 : max (x i) 0 = x i := max_eq_left hpos
        have hm2 : max (-x i) 0 = 0 := max_eq_right (by linarith)
        rw [hm1, hm2, abs_zero, add_zero]
      · have hm1 : max (x i) 0 = 0 := max_eq_right hneg
        have hm2 : max (-x i) 0 = -x i := max_eq_left (by linarith)
        rw [hm1, hm2, abs_zero, zero_add, abs_neg]
    have h_quad : quadraticLoss M r x =
        quadraticLoss (augmentedMatrix M) (augmentedVector r) (signedCanonicalSplit x) := by
      /-
      Expand the block matrix `[M,-M;-M,M]` and vector `[r;-r]`.
      Both expressions reduce to the quadratic loss at `x₊-x₋=x`.
      This is Lemma 5.1 of <https://arxiv.org/abs/2509.18766>.
      -/
      have h := quadraticLoss_splitDifference_eq M r (signedCanonicalSplit x)
      rwa [h_split] at h
    rw [positiveLassoObjective, lassoObjective, lassoObjective, h_norm, h_quad]

/--
Lemma 5.1(2): a signed lasso minimizer gives an augmented positive-lasso
minimizer via the canonical split.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(2).
-/
lemma lasso_minimizer_to_augmented_positive_minimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι)
    (hpenalty : 0 ≤ lambda + 1 / μ)
    (hx : IsLassoMinimizer M r lambda μ x) :
    IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ
      (signedCanonicalSplit x) := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(2)):
  -- If x minimizes the signed lasso objective, its canonical split minimizes the augmented
  -- positive objective. Any other positive split y can be mapped to a signed vector y_pos - y_neg,
  -- whose signed objective is ≤ the positive objective of y. Since x is the global minimum,
  -- the canonical split of x must achieve the absolute minimum of the augmented problem.
  obtain ⟨hnonneg, hobj_eq⟩ := lasso_objective_reduction M r lambda μ x
  refine ⟨hnonneg, isMinOn_iff.mpr (fun y hy => ?_)⟩
  rw [← hobj_eq]
  calc lassoObjective M r lambda μ x
      ≤ lassoObjective M r lambda μ (splitDifference y) :=
        isMinOn_iff.mp hx (splitDifference y) (Set.mem_univ _)
    _ ≤ positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y :=
        lasso_split_objective_le M r lambda μ y hy hpenalty

omit [Fintype ι] in
/-- `μ x₊ = max (μ x) 0` for `μ ≥ 0`, coordinatewise. -/
private lemma mul_signedCanonicalSplit_inl {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ ι) (i : ι) :
    μ * signedCanonicalSplit x (Sum.inl i) = max (μ * x i) 0 := by
  simp [signedCanonicalSplit, coordinatePositivePart, euclideanOf, mul_max_of_nonneg _ _ hμ]

omit [Fintype ι] in
/-- `μ x₋ = max (-(μ x)) 0` for `μ ≥ 0`, coordinatewise. -/
private lemma mul_signedCanonicalSplit_inr {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ ι) (i : ι) :
    μ * signedCanonicalSplit x (Sum.inr i) = max (-(μ * x i)) 0 := by
  simp [signedCanonicalSplit, coordinateNegativePart, euclideanOf, mul_max_of_nonneg _ _ hμ]

/-- The positive part of a function on `(0, ∞)` that vanishes on `(0, c]` and is monotone in
either direction is nondecreasing: an antitone such function is nonpositive. -/
private lemma monotoneOn_max_zero_of_eq_zero {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ μ, 0 < μ → μ ≤ c → f μ = 0)
    (hf : MonotoneOn f (Set.Ioi 0) ∨ AntitoneOn f (Set.Ioi 0)) :
    MonotoneOn (fun μ => max (f μ) 0) (Set.Ioi 0) := by
  rcases hf with hf | hf
  · exact hf.max monotoneOn_const
  · have hle : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ 0 := fun μ hμ =>
      (le_total μ c).elim (fun h => (h0 μ hμ h).le) fun h =>
        (hf hc hμ h).trans_eq (h0 c hc le_rfl)
    intro a ha b hb _
    simp only [max_eq_right (hle a ha), max_eq_right (hle b hb), le_refl]

/-- A signed coordinate that is monotone in either direction becomes two
nondecreasing coordinates after the positive/negative split.

Lemma 4.10 makes `z(μ)=μx(μ)` zero near the origin. Thus a nondecreasing
coordinate stays nonnegative, so `zᵢ⁺=zᵢ` and `zᵢ⁻=0`; a nonincreasing
coordinate stays nonpositive, so `zᵢ⁺=0` and `zᵢ⁻=-zᵢ`. In either case both
coordinates of the canonical nonnegative representation are nondecreasing.
This is exactly the reduction in Section 5.2.1 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem signedCanonicalSplit_scaled_monotonicity
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hmin : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x μ))
    (hx : ∀ i,
      MonotoneOn (fun μ => μ * x μ i) (Set.Ioi 0) ∨
        AntitoneOn (fun μ => μ * x μ i) (Set.Ioi 0)) :
    ∀ j : ι ⊕ ι,
      MonotoneOn (fun μ => μ * signedCanonicalSplit (x μ) j) (Set.Ioi 0) := by
  -- Lemma 4.10 for the augmented positive system: `μ • signedCanonicalSplit (x μ)` vanishes for
  -- small `μ`, hence so does `μ * x μ i`.
  obtain ⟨c, hc, hzero⟩ :=
    scaled_path_zero_near_zero (augmentedMatrix M) (augmentedVector r) lambda
      (fun μ => signedCanonicalSplit (x μ)) (augmented_problem_data M r lambda hdata)
      fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x μ)
        (add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le) (hmin μ hμ)
  have h0 : ∀ i μ, 0 < μ → μ ≤ c → μ * x μ i = 0 := by
    intro i μ hμ hμc
    have hz : ∀ j, μ * signedCanonicalSplit (x μ) j = 0 := fun j => by
      simpa [scaledPrimalPath] using congrArg (fun y => y.ofLp j) (hzero μ ⟨hμ.le, hμc⟩)
    have h1 := (mul_signedCanonicalSplit_inl hμ.le (x μ) i).symm.trans (hz _)
    have h2 := (mul_signedCanonicalSplit_inr hμ.le (x μ) i).symm.trans (hz _)
    exact le_antisymm (max_eq_right_iff.1 h1) (neg_nonpos.1 (max_eq_right_iff.1 h2))
  rintro (i | i)
  · exact (monotoneOn_max_zero_of_eq_zero hc (h0 i) (hx i)).congr fun μ hμ =>
      (mul_signedCanonicalSplit_inl (Set.mem_Ioi.1 hμ).le (x μ) i).symm
  · exact (monotoneOn_max_zero_of_eq_zero hc (fun μ hμ hμc => neg_eq_zero.2 (h0 i μ hμ hμc))
      ((hx i).symm.imp AntitoneOn.neg MonotoneOn.neg)).congr fun μ hμ =>
        (mul_signedCanonicalSplit_inr (Set.mem_Ioi.1 hμ).le (x μ) i).symm

/--
Lemma 5.1(3): equality of the signed lasso minimum and the augmented positive
lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(3).

Informal proof: given a selected minimizer `x` of the signed lasso at `μ`,
`lassoMin = lassoObjective x` (`lassoMin_eq_of_isLassoMinimizer`). By Lemma 5.1(2)
(`lasso_minimizer_to_augmented_positive_minimizer`), `signedCanonicalSplit x` minimizes the
augmented positive lasso, so `posLassoMin_aug = positiveLassoObjective_aug (signedCanonicalSplit
x)` (`posLassoMin_eq_of_isPositiveLassoMinimizer`), which equals `lassoObjective x` by Lemma
5.1's objective identity (`lasso_objective_reduction`).
-/
lemma lasso_min_eq_augmented_pos_lasso_min
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hpenalty : 0 ≤ lambda + 1 / μ)
    (x : EuclideanSpace ℝ ι) (hx : IsLassoMinimizer M r lambda μ x) :
    lassoMin M r lambda μ =
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda μ := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(3)):
  -- Follows directly from `lasso_minimizer_to_augmented_positive_minimizer` and
  -- `lasso_objective_reduction`. The minimum values of both problems coincide.
  rw [lassoMin_eq_of_isLassoMinimizer M r lambda μ x hx]
  have hy := lasso_minimizer_to_augmented_positive_minimizer M r lambda μ x hpenalty hx
  rw [posLassoMin_eq_of_isPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ
      (signedCanonicalSplit x) hy]
  exact (lasso_objective_reduction M r lambda μ x).2

/-- Initial positive weights associated to signed initialization vectors. -/
noncomputable def signedToPositiveInitialization
    (β γ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (WithLp.equiv 2 _).symm
    (Sum.elim ((1 / 2 : ℝ) • (β + γ)) ((1 / 2 : ℝ) • (β - γ)))

/--
The pointwise change of variables
`p_pos=(u+v)/2`, `p_neg=(u-v)/2`.
-/
noncomputable def signedToPositiveWeights
    (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  let uv := WithLp.equiv 2 _ state
  (WithLp.equiv 2 _).symm
    (Sum.elim ((1 / 2 : ℝ) • (uv.1 + uv.2)) ((1 / 2 : ℝ) • (uv.1 - uv.2)))

/-- `signedToPositiveWeights` bundled as a linear map, so that its derivative along a curve
follows from the chain rule for continuous linear maps
(`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`), reused in `dln_dynamics_reduction`. -/
noncomputable def signedToPositiveWeightsLM :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun := signedToPositiveWeights
  map_add' := by
    intro s1 s2
    dsimp [signedToPositiveWeights]
    ext j
    cases j with
    | inl i => simp; ring
    | inr i => simp; ring
  map_smul' := by
    intro c s
    dsimp [signedToPositiveWeights]
    ext j
    cases j with
    | inl i => simp [smul_eq_mul]; ring
    | inr i => simp [smul_eq_mul]; ring

/--
Section 5.1.2 of `docs/Lasso.md`: the `u ∘ v` DLN vector field maps, under
`signedToPositiveWeights` and the time-doubling `t ↦ 2t` from the chain rule, to the positive
`u ∘ u` DLN vector field for the augmented system `(augmentedMatrix M, augmentedVector r)`.

Informal proof: write `p_pos = (u+v)/2`, `p_neg = (u-v)/2` for the two `signedToPositiveWeights`
components. By `gradient_posDlnObjective`, `augmentedMatrix_matVec`,
`coordinateSquare_half_add_sub_eq_hadamard`, and the block-vector components
`augmentedVector_apply_inl/inr`, the positive vector field at `signedToPositiveWeights state`
evaluates, coordinatewise in `j = inl i` and `j = inr i`, to
`-(u_i+v_i)(D_i+lambda)` and `(u_i-v_i)(D_i-lambda)` respectively, where
`D = matVec M (hadamard u v) - r`. Comparing with `dlnVectorField_eq`'s explicit formula for
`-(∇_u, ∇_v) dlnObjective` shows these are exactly `2 p_pos`/`2 p_neg` applied to that same pair,
i.e. the two sides agree after scaling by 2 (the chain-rule factor from `t ↦ 2t`).
-/
lemma posDlnVectorField_signedToPositiveWeights_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (t t' : ℝ) (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (2 : ℝ) • signedToPositiveWeights (dlnVectorField M r lambda t state) =
      posDlnVectorField (augmentedMatrix M) (augmentedVector r) lambda t'
        (signedToPositiveWeights state) := by
  set u := (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state).1
  set v := (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state).2
  set ppos := (1 / 2 : ℝ) • (u + v) with hppos
  set pneg := (1 / 2 : ℝ) • (u - v) with hpneg
  have hstw : signedToPositiveWeights state = euclideanOf (Sum.elim ppos pneg) := rfl
  rw [hstw]
  dsimp only [posDlnVectorField]
  rw [(hasGradientAt_posDlnObjective (augmentedMatrix M) (augmentedVector r) lambda
    (augmentedMatrix_isSymm M hM) (euclideanOf (Sum.elim ppos pneg))).gradient]
  rw [coordinateSquare_sumElim, augmentedMatrix_matVec]
  have hd : ∀ i, (matVec M (coordinateSquare ppos)).ofLp i -
      (matVec M (coordinateSquare pneg)).ofLp i = (matVec M (hadamard u v)).ofLp i := fun i => by
    rw [← PiLp.sub_apply, ← matVec_sub, coordinateSquare_half_add_sub_eq_hadamard]
  have hbridge : (WithLp.toLp 2 fun i : ι => u.ofLp i * v.ofLp i) = hadamard u v := rfl
  dsimp only [dlnVectorField]
  rw [(hasGradientAt_dlnObjective_left M r lambda hM u v).gradient,
      (hasGradientAt_dlnObjective_right M r lambda hM u v).gradient]
  ext j
  cases j with
  | inl i =>
    simp only [signedToPositiveWeights, one_div, hadamard, euclideanOf, WithLp.equiv_symm_apply,
      PiLp.sub_apply, neg_add_rev, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
      WithLp.ofLp_smul, smul_add, smul_neg, PiLp.smul_apply, Sum.elim_inl, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, PiLp.neg_apply, Pi.sub_apply,
      augmentedVector_apply_inl]
    rw [hbridge]
    have hppos_val : ppos.ofLp i = 2⁻¹ * u.ofLp i + 2⁻¹ * v.ofLp i := by
      simp [hppos, smul_eq_mul]
    rw [hppos_val]
    linear_combination (u.ofLp i + v.ofLp i) * hd i
  | inr i =>
    simp only [signedToPositiveWeights, one_div, hadamard, euclideanOf, WithLp.equiv_symm_apply,
      PiLp.sub_apply, neg_add_rev, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
      WithLp.ofLp_smul, smul_add, smul_neg, PiLp.smul_apply, Sum.elim_inr, Pi.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel_left₀, WithLp.ofLp_sub, PiLp.neg_apply,
      augmentedVector_apply_inr, sub_neg_eq_add]
    rw [hbridge]
    have hpneg_val : pneg.ofLp i = 2⁻¹ * u.ofLp i - 2⁻¹ * v.ofLp i := by
      simp [hpneg, smul_eq_mul]; ring
    rw [hpneg_val]
    linear_combination (v.ofLp i - u.ofLp i) * hd i

omit [Fintype ι] in
/-- Coordinatewise components of the signed-to-positive initialization. -/
lemma signedToPositiveInitialization_apply_inl (β γ : EuclideanSpace ℝ ι) (i : ι) :
    signedToPositiveInitialization β γ (Sum.inl i) = (1 / 2 : ℝ) * (β i + γ i) := by
  simp [signedToPositiveInitialization]; ring

omit [Fintype ι] in
lemma signedToPositiveInitialization_apply_inr (β γ : EuclideanSpace ℝ ι) (i : ι) :
    signedToPositiveInitialization β γ (Sum.inr i) = (1 / 2 : ℝ) * (β i - γ i) := by
  simp [signedToPositiveInitialization]

omit [Fintype ι] in
/--
Algebraic identity behind Section 5.1.2:
`u ∘ v = p_pos^2 - p_neg^2`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.2.
-/
lemma signed_effective_eq_split_positive_effective
    (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    effectiveParameter (fun _ => state) 0 =
      splitDifference (coordinateSquare (signedToPositiveWeights state)) := by
  -- Proof sketch (Section 5.1.2):
  -- Algebraic identity: p_pos = (u+v)/2 and p_neg = (u-v)/2.
  -- Therefore, p_pos^2 - p_neg^2 = ((u+v)^2 - (u-v)^2) / 4 = 4uv / 4 = uv.
  -- This exactly matches the effective parameter `u ∘ v`.
  set uv := WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state with huv
  have hstw : signedToPositiveWeights state =
      euclideanOf (Sum.elim ((1 / 2 : ℝ) • (uv.1 + uv.2)) ((1 / 2 : ℝ) • (uv.1 - uv.2))) := rfl
  rw [hstw, coordinateSquare_sumElim]
  have heff : effectiveParameter (fun _ => state) 0 = hadamard uv.1 uv.2 := rfl
  rw [heff]
  dsimp [hadamard, splitDifference, euclideanOf]
  ext i
  simp [coordinateSquare, euclideanOf, smul_eq_mul]
  ring

/-- `signedToPositiveWeights` is continuous, being (the coercion of) the bundled linear map
`signedToPositiveWeightsLM`. -/
lemma continuous_signedToPositiveWeights :
    Continuous (signedToPositiveWeights :
      WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → EuclideanSpace ℝ (ι ⊕ ι)) :=
  signedToPositiveWeightsLM.toContinuousLinearMap.continuous

/--
Time-averaged version of the signed-to-positive effective-parameter identity.

Informal proof reference: `docs/Lasso.md`, Section 5.2.

Informal proof: pointwise (Section 5.1.2's identity, `signed_effective_eq_split_positive_effective`,
applied at each time `u`) `effectiveParameter w u = A(u) - B(u)` where `A(u) = coordinateSquare
(signedToPositiveWeights (w u)) (inl i)` and `B(u)` is its `inr` counterpart. Since `w` is
continuous (`hw_cont`), so are `A` and `B`, hence both are interval integrable on `[0,t]` and
`∫₀ᵗ (A - B) = ∫₀ᵗ A - ∫₀ᵗ B` (`intervalIntegral.integral_sub`). The substitution `u = 2v`
(`intervalIntegral.smul_integral_comp_mul_left`) turns `∫₀ᵗ A` into `2 * ∫₀^{t/2} A(2·)`, and
likewise for `B`; matching this against the definition of `posAverageTrajectory` at `t/2` (whose
two `inl`/`inr` coordinates are literally `(1/(t/2)) * ∫₀^{t/2} A(2·)` and the `B` analogue)
gives the claimed identity after the algebraic simplification `1/(t/2) = 2/t`.
-/
lemma signed_average_eq_split_positive_average
    (w : ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (t : ℝ)
    (hw_cont : Continuous w) :
    averageTrajectory w t =
      splitDifference
        (posAverageTrajectory
          (fun τ => signedToPositiveWeights (w (2 * τ))) ((1 / 2 : ℝ) * t)) := by
  ext i
  set A' : ℝ → ℝ := fun u => coordinateSquare (signedToPositiveWeights (w u)) (Sum.inl i)
    with hA'
  set B' : ℝ → ℝ := fun u => coordinateSquare (signedToPositiveWeights (w u)) (Sum.inr i)
    with hB'
  have hA'_cont : Continuous A' :=
    (continuous_euclidean_apply (Sum.inl i)).comp
      (continuous_coordinateSquare.comp (continuous_signedToPositiveWeights.comp hw_cont))
  have hB'_cont : Continuous B' :=
    (continuous_euclidean_apply (Sum.inr i)).comp
      (continuous_coordinateSquare.comp (continuous_signedToPositiveWeights.comp hw_cont))
  have hpt : ∀ u, effectiveParameter w u i = A' u - B' u := by
    intro u
    have h := signed_effective_eq_split_positive_effective (w u)
    have heff : effectiveParameter (fun _ => w u) 0 = effectiveParameter w u := rfl
    rw [heff] at h
    rw [h]; rfl
  have hLHS : averageTrajectory w t i = (1 / t) * ∫ u in (0 : ℝ)..t, (A' u - B' u) := by
    dsimp [averageTrajectory, euclideanOf]
    congr 1
    exact intervalIntegral.integral_congr (fun u _ => hpt u)
  have hint : (∫ u in (0 : ℝ)..t, (A' u - B' u)) =
      (∫ u in (0 : ℝ)..t, A' u) - ∫ u in (0 : ℝ)..t, B' u :=
    intervalIntegral.integral_sub (hA'_cont.intervalIntegrable 0 t)
      (hB'_cont.intervalIntegrable 0 t)
  have hchgA : (∫ u in (0 : ℝ)..t, A' u) = 2 * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), A' (2 * v) := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ) * t)
      A' 2
    simp only [smul_eq_mul, mul_zero] at h2
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * t) = t by ring] at h2
    linarith [h2]
  have hchgB : (∫ u in (0 : ℝ)..t, B' u) = 2 * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), B' (2 * v) := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ) * t)
      B' 2
    simp only [smul_eq_mul, mul_zero] at h2
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * t) = t by ring] at h2
    linarith [h2]
  have hRHS : splitDifference
      (posAverageTrajectory (fun τ => signedToPositiveWeights (w (2 * τ))) ((1 / 2 : ℝ) * t)) i =
      (1 / ((1 / 2 : ℝ) * t)) * (∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), A' (2 * v)) -
        (1 / ((1 / 2 : ℝ) * t)) * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), B' (2 * v) := by
    dsimp [splitDifference, euclideanOf, posAverageTrajectory, posEffectiveParameter]
  rw [hLHS, hint, hchgA, hchgB, hRHS]
  have ht2 : (1 : ℝ) / ((1 / 2 : ℝ) * t) = 2 / t := by
    rcases eq_or_ne t 0 with ht0 | ht0
    · simp [ht0]
    · field_simp
  rw [ht2]
  ring

/--
Section 5.1.2: reduction of dynamics in the `u ∘ v` case to the `u ∘ u` case. Only the symmetry of
`M` is used (no positive semidefiniteness, span condition or sign of `λ`), and the reduction holds
for every `ε`, not only `ε > 0`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.2.  The positive
trajectory is explicitly `τ ↦ signedToPositiveWeights (wᵋ(2τ))`.

Informal proof: `dlnGradientFlow` gives `HasDerivAt (w ε) (dlnVectorField M r lambda t ((w ε) t)) t`
for every `t`. Composing `t ↦ 2τ` (chain rule, `HasDerivAt.scomp`) with the linear map
`signedToPositiveWeightsLM` (`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`) shows
`τ ↦ signedToPositiveWeights ((w ε)(2τ))` has derivative
`signedToPositiveWeights (2 • dlnVectorField M r lambda (2τ) ((w ε)(2τ)))` at `τ`, and this
equals `posDlnVectorField (augmentedMatrix M) (augmentedVector r) lambda τ
(signedToPositiveWeights ((w ε)(2τ)))` by `posDlnVectorField_signedToPositiveWeights_eq`. The
initial condition and `C¹` regularity transfer along the same chain-rule composition; the
initialization identity is the pointwise algebraic computation `signedToPositiveWeights
((WithLp.equiv 2 _).symm (√ε•β, √ε•γ)) = √ε • signedToPositiveInitialization β γ`.
-/
lemma dln_dynamics_reduction
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hM : M.IsSymm)
    (β γ : EuclideanSpace ℝ ι)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    ∀ ε, dlnGradientFlow M r lambda ε β γ (w ε) →
      posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
        (signedToPositiveInitialization β γ)
        (fun τ => signedToPositiveWeights ((w ε) (2 * τ))) := by
  intro ε hw
  refine ⟨?_, ?_, ?_⟩
  · -- init
    have h0 := hw.init
    simp only [mul_zero]
    rw [h0]
    dsimp [signedToPositiveWeights, signedToPositiveInitialization]
    ext j
    cases j with
    | inl i => simp [smul_eq_mul]; ring
    | inr i => simp [smul_eq_mul]; ring
  · -- cont_diff
    have h1 : ContDiff ℝ 1 (fun τ : ℝ => (w ε) (2 * τ)) :=
      hw.cont_diff.comp (contDiff_const.mul contDiff_id)
    exact signedToPositiveWeightsLM.toContinuousLinearMap.contDiff.comp h1
  · -- ode
    intro τ
    have hg : HasDerivAt (fun τ' : ℝ => 2 * τ') 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hscaled := (hw.ode (2 * τ)).scomp τ hg
    have hderiv :=
      signedToPositiveWeightsLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hscaled
    have hderiv' : HasDerivAt (fun τ' => signedToPositiveWeights ((w ε) (2 * τ')))
        (signedToPositiveWeights ((2 : ℝ) • dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))))
        τ :=
      hderiv
    have heq := posDlnVectorField_signedToPositiveWeights_eq M r lambda hM (2 * τ) τ ((w ε) (2 * τ))
    have hsmul : signedToPositiveWeights
        ((2 : ℝ) • dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))) =
        (2 : ℝ) • signedToPositiveWeights (dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))) :=
      signedToPositiveWeightsLM.map_smul (2 : ℝ) _
    rw [hsmul, heq] at hderiv'
    exact hderiv'

omit [Fintype ι] in
/--
The nondegeneracy condition on signed initialization is exactly nonzero
coordinates for the augmented positive initialization.

Informal proof reference: `docs/Lasso.md`, Section 5.2.
-/
lemma signed_initialization_nondegenerate_iff
    (β γ : EuclideanSpace ℝ ι) :
    NonzeroCoordinates (signedToPositiveInitialization β γ) ↔
      ∀ i, β i ≠ γ i ∧ β i ≠ -γ i := by
  -- Proof sketch (Section 5.2):
  -- The augmented initialization is (u+v)/2 and (u-v)/2.
  -- These components are non-zero if and only if (u+v) ≠ 0 and (u-v) ≠ 0.
  -- This is equivalent to u ≠ -v and u ≠ v.
  constructor
  · intro h i
    have h1 := h (Sum.inl i)
    have h2 := h (Sum.inr i)
    rw [signedToPositiveInitialization_apply_inl] at h1
    rw [signedToPositiveInitialization_apply_inr] at h2
    constructor
    · intro heq; exact h2 (by rw [heq]; ring)
    · intro heq; exact h1 (by rw [heq]; ring)
  · intro h j
    cases j with
    | inl i =>
      rw [signedToPositiveInitialization_apply_inl]
      intro heq
      exact (h i).2 (by linarith)
    | inr i =>
      rw [signedToPositiveInitialization_apply_inr]
      intro heq
      exact (h i).1 (by linarith)

/--
The signed-lasso deviation from monotonicity used in Theorem 2.2.
This matches Eq. (2.3): it applies the negative-variation penalty separately to
the positive and negative parts of `z_i(μ) = μ x_i(μ)`.
-/
noncomputable def signedZDownward (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) :
    ℝ :=
  ∑ i,
    ∫ u in (0 : ℝ)..μ,
      (1 + u) *
        (max 0 (-deriv (fun u' => max (u' * x_lasso u' i) 0) u) +
          max 0 (-deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u))

/-- The defining formula of `signedZDownward`, for rewriting. -/
theorem signedZDownward_def (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) :
    signedZDownward x_lasso μ =
      ∑ i,
      ∫ u in (0 : ℝ)..μ,
        (1 + u) *
          (max 0 (-deriv (fun u' => max (u' * x_lasso u' i) 0) u) +
            max 0 (-deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u)) := rfl

/--
The Eq. (2.3) deviation from monotonicity of the signed path equals the Eq. (3.6)
deviation from monotonicity of its canonical positive/negative split, matching the
identification of `z↓(μ)` used in Section 5.2.2's proof of Theorem 2.2.

Informal proof: write `f(u') = u' x_lasso(u')ᵢ`. For `j = inl i`,
`signedCanonicalSplit (x_lasso u') (inl i) = max(x_lasso(u')ᵢ, 0)`, so
`u' ↦ u' * (signedCanonicalSplit (x_lasso u')) (inl i) = u' ↦ u' * max(x_lasso(u')ᵢ, 0)`.
For `u' ≥ 0`, scalar multiplication by `u'` distributes over `max(·,0)` (`mul_max_of_nonneg`),
so this function equals `u' ↦ max(u' x_lasso(u')ᵢ, 0) = u' ↦ max(f(u'), 0)` on all of
`[0,∞)`; in particular the two functions agree on the open neighbourhood `(0,∞)` of every
`u ∈ (0,μ)`, so they have the same derivative there (`Filter.EventuallyEq.deriv_eq`). The
symmetric computation for `j = inr i` matches `u' ↦ u' * max(-x_lasso(u')ᵢ,0)` with
`u' ↦ max(-f(u'),0)` on `(0,μ)`. Since the two integrands agree pointwise on the open interval
`(0,μ)`, `intervalIntegral.integral_congr_Ioo_of_le` identifies the two `inl`/`inr` integrals
appearing in `positiveZDownward` (after splitting the `ι ⊕ ι` sum via `Fintype.sum_sum_type`)
with the matching `u' ↦ u' * max(±f(u'),0)`-integrals; combining those two integrals for fixed
`i` into the single integral of their sum (matching `signedZDownward`'s shape) uses
`intervalIntegral.integral_add`, which needs interval-integrability of each summand. That
integrability is obtained exactly as in the "positive-path regularity" argument used for
`positiveZDownward_summand_hasDerivAt` in `Bounds/Delta.lean` (Lemma 4.9): `h_regular`
gives absolute continuity of the *scaled* split path `scaledPrimalPath (signedCanonicalSplit ∘
x_lasso)` on `[0,μ]` (not just of `x_lasso` on positive compacts — the scaling by `u'` is what
controls behaviour down to `u'=0`, matching how the un-split `positiveZDownward` bounds are
proved from `LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)`
rather than from regularity of `x_lasso` itself); projecting onto coordinates `inl i`/`inr i`
(`absolutelyContinuousOnInterval_apply`) and applying
`intervalIntegrable_max_zero_neg_deriv_of_ac` gives the needed
integrability of `u ↦ max 0 (-deriv (fun u' => u' * max(±x_lasso u' i, 0)) u)`.
See Sec. 5.2.2 ("Note that the quantity `z↓(μ)` ... corresponds to ...") of
<https://arxiv.org/abs/2509.18766>.
-/
lemma positiveZDownward_signedCanonicalSplit_eq
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts
      (scaledPrimalPath (fun ν => signedCanonicalSplit (x_lasso ν))))
    (μ : ℝ) (hμ : 0 ≤ μ) :
    positiveZDownward (fun ν => signedCanonicalSplit (x_lasso ν)) μ =
      signedZDownward x_lasso μ := by
  have hint : ∀ j, IntervalIntegrable (fun u => (1 + u) *
      max 0 (-deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') j) u)) volume 0 μ := fun j =>
    (intervalIntegrable_max_zero_neg_deriv_of_ac (absolutelyContinuousOnInterval_apply
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ) j)).continuousOn_mul (by fun_prop)
  rw [positiveZDownward_def, signedZDownward_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_add (hint _) (hint _)]
  refine intervalIntegral.integral_congr_Ioo_of_le hμ fun u hu => ?_
  have hinl : deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') (Sum.inl i)) u =
      deriv (fun u' => max (u' * x_lasso u' i) 0) u := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    exact mul_signedCanonicalSplit_inl (Set.mem_Ioi.1 ht).le _ i
  have hinr : deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') (Sum.inr i)) u =
      deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    exact mul_signedCanonicalSplit_inr (Set.mem_Ioi.1 ht).le _ i
  simp only [hinl, hinr]
  ring

/-! ## Signed-lasso main theorems -/

/-- Sections 5.1--5.2 of `docs/Lasso.md`: the averaged signed trajectory is the difference of the
two halves of the averaged augmented positive trajectory, so its lasso objective is at most the
augmented positive objective (Lemma 5.1(1)). -/
private lemma lassoObjective_averageTrajectory_le
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) {lambda s : ℝ} (hpenalty : 0 ≤ lambda + 1 / s)
    {w : ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hw : Continuous w) (ε : ℝ) :
    lassoObjective M r lambda s (averageTrajectory w (timeFromRescaled ε s)) ≤
      positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda s
        (posAverageTrajectory (fun τ => signedToPositiveWeights (w (2 * τ)))
          (posTimeFromRescaled ε s)) := by
  rw [signed_average_eq_split_positive_average w (timeFromRescaled ε s) hw,
    ← posTimeFromRescaled_eq_half_timeFromRescaled]
  exact lasso_split_objective_le M r lambda s _ (posAverageTrajectory_nonneg _ _) hpenalty

/--
Theorem 2.2: an approximate connection to the lasso minimum in the general case.

Informal proof reference: `docs/Lasso.md`, Section 5.2.2.  This declaration now
appears after both `dln_dynamics_reduction` and `lasso_objective_reduction`,
matching the proof sketch.

Informal proof (Section 5.2.2): let `y(μ) = signedCanonicalSplit (x_lasso μ)`. By Lemma
5.1(2) (`lasso_minimizer_to_augmented_positive_minimizer`), `y` minimizes the augmented
positive lasso; by `signedCanonicalSplit_path_regular`, `y` inherits local absolute
continuity from `x_lasso`. The signed-to-positive dynamics reduction
(`dln_dynamics_reduction`) exhibits `u_pos ε τ = signedToPositiveWeights (w ε (2τ))` as a
positive DLN flow for the augmented data from `signedToPositiveInitialization β γ`
(nondegenerate via `signed_initialization_nondegenerate_iff` since `hβγ` holds). Applying
Theorem 3.2 (`pos_lasso_connection_approx`) to this augmented system bounds
`positiveLassoObjective_aug(posAverageTrajectory u_pos ...)` above by
`posLassoMin_aug + C·suboptimalityGap(positiveZDownward y s) + δ`, eventually as `ε → 0`.
`posLassoMin_aug = lassoMin` (Lemma 5.1(3), `lasso_min_eq_augmented_pos_lasso_min`) and
`positiveZDownward y s = signedZDownward x_lasso s`
(`positiveZDownward_signedCanonicalSplit_eq`). Finally,
`averageTrajectory (w ε) = splitDifference (posAverageTrajectory u_pos ...)`
(`signed_average_eq_split_positive_average`, with time scalings matched via
`posTimeFromRescaled_eq_half_timeFromRescaled`), and Lemma 5.1(1)
(`lasso_split_objective_le`) bounds the signed objective above by the augmented positive
objective, giving the chain of inequalities in Sec. 5.2.2 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem lasso_connection_approx
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β γ : EuclideanSpace ℝ ι)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (hdata : ProblemData M r lambda)
    (hβγ : ∀ i, β i ≠ γ i ∧ β i ≠ -γ i)
    (hw : ∀ ε > 0, dlnGradientFlow M r lambda ε β γ (w ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso)
    (h_lipschitz : LocallyLipschitzOnCompacts
      (scaledPrimalPath (fun μ => signedCanonicalSplit (x_lasso μ))))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable
      (fun μ => signedCanonicalSplit (x_lasso μ))) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      lassoObjective M r lambda s (averageTrajectory (w ε) (timeFromRescaled ε s))
      ≤ lassoMin M r lambda s +
        C * suboptimalityGap lambda s (signedZDownward x_lasso s) + δ := by
  set y : ℝ → EuclideanSpace ℝ (ι ⊕ ι) := fun μ => signedCanonicalSplit (x_lasso μ) with hy_def
  set u_pos : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ ι) :=
    fun ε τ => signedToPositiveWeights ((w ε) (2 * τ)) with hu_pos_def
  have hpenalty : ∀ μ : ℝ, 0 < μ → 0 ≤ lambda + 1 / μ := fun μ hμ =>
    add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le
  have hdata_aug : ProblemData (augmentedMatrix M) (augmentedVector r) lambda :=
    augmented_problem_data M r lambda hdata
  have hβ_aug : NonzeroCoordinates (signedToPositiveInitialization β γ) :=
    (signed_initialization_nondegenerate_iff β γ).mpr hβγ
  have hu_aug : ∀ ε > 0, posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
      (signedToPositiveInitialization β γ) (u_pos ε) :=
    fun ε hε => dln_dynamics_reduction M r lambda hdata.psd.symm β γ w ε (hw ε hε)
  have hy_pos : ∀ μ > 0,
      IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ (y μ) :=
    fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x_lasso μ)
      (hpenalty μ hμ) (hx_lasso μ hμ)
  have h_regular_aug : LocallyAbsolutelyContinuousOnPositiveCompacts y :=
    signedCanonicalSplit_path_regular x_lasso h_regular
  obtain ⟨C, hC_pos, h_pos_bound⟩ :=
    pos_lasso_connection_approx (augmentedMatrix M) (augmentedVector r) lambda
      (signedToPositiveInitialization β γ) u_pos hdata_aug hβ_aug hu_aug y hy_pos h_regular_aug
      h_lipschitz h_local_affine
  refine ⟨C, hC_pos, fun s hs δ hδ => ?_⟩
  have h_reg_scaled_y : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath y) :=
    scaledPrimalPath_regular_of_path_regular (augmentedMatrix M) (augmentedVector r) lambda y
      hdata_aug hy_pos h_regular_aug
  have hZeq : positiveZDownward y s = signedZDownward x_lasso s :=
    positiveZDownward_signedCanonicalSplit_eq x_lasso h_reg_scaled_y s hs.le
  have h_min_eq :
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda s = lassoMin M r lambda s :=
    (lasso_min_eq_augmented_pos_lasso_min M r lambda s (hpenalty s hs) (x_lasso s)
      (hx_lasso s hs)).symm
  have h_bound := h_pos_bound s hs δ hδ
  rw [hZeq, h_min_eq] at h_bound
  filter_upwards [h_bound, self_mem_nhdsWithin] with ε hεb hε
  exact (lassoObjective_averageTrajectory_le M r (hpenalty s hs)
    (hw ε hε).cont_diff.continuous ε).trans hεb

/--
Theorem 2.1: under monotonicity, the signed average trajectory exactly connects
to the lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 5.2.1.  The earlier skeleton
required an extra `h_regular`; this version follows the paper-level theorem
statement and leaves regularity to the positive monotone theorem plus reductions.

Informal proof (Section 5.2.1): write `x = x_lasso`, `y(μ) = signedCanonicalSplit (x μ)
= (x(μ)₊, x(μ)₋)`.  By Lemma 5.1(2) (`lasso_minimizer_to_augmented_positive_minimizer`),
`y(μ)` minimizes the augmented positive lasso; by the vanishing-near-zero argument for
`z(μ) = μ x(μ)` (`signedCanonicalSplit_scaled_monotonicity`), `μ ↦ μ y(μ)` is
coordinatewise nondecreasing on `(0,∞)`.  The signed-to-positive dynamics reduction
(`dln_dynamics_reduction`) shows `u_pos ε τ = signedToPositiveWeights (w ε (2τ))` is a
positive DLN flow for the augmented data from the augmented initialization
(`signedToPositiveInitialization β γ`, nondegenerate by
`signed_initialization_nondegenerate_iff` since `hβγ` holds).  Applying
`pos_lasso_connection_monotone` to this augmented system gives
`positiveLassoObjective_aug(posAverageTrajectory u_pos ...) → posLassoMin_aug`, and
`posLassoMin_aug = lassoMin` by Lemma 5.1(3) (`lasso_min_eq_augmented_pos_lasso_min`).
Since `averageTrajectory (w ε) = splitDifference (posAverageTrajectory u_pos ...)`
(`signed_average_eq_split_positive_average`, matching the time scalings via
`posTimeFromRescaled_eq_half_timeFromRescaled`), Lemma 5.1(1)
(`lasso_split_objective_le`) bounds the signed objective above by the augmented
positive objective, while `lassoMin ≤` any signed objective value trivially (it is an
infimum).  The signed objective is thus squeezed between the constant `lassoMin` and a
sequence converging to `lassoMin`, giving the result. See Sec. 5.2.1 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem lasso_connection_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β γ : EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 < s)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (hdata : ProblemData M r lambda)
    (hβγ : ∀ i, β i ≠ γ i ∧ β i ≠ -γ i)
    (hw : ∀ ε > 0, dlnGradientFlow M r lambda ε β γ (w ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i,
      MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0) ∨
        AntitoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    Tendsto
      (fun ε =>
        lassoObjective M r lambda s (averageTrajectory (w ε) (timeFromRescaled ε s)))
      (𝓝[>] 0) (𝓝 (lassoMin M r lambda s)) := by
  set y : ℝ → EuclideanSpace ℝ (ι ⊕ ι) := fun μ => signedCanonicalSplit (x_lasso μ) with hy_def
  set u_pos : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ ι) :=
    fun ε τ => signedToPositiveWeights ((w ε) (2 * τ)) with hu_pos_def
  have hpenalty : ∀ μ : ℝ, 0 < μ → 0 ≤ lambda + 1 / μ := fun μ hμ =>
    add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le
  have hdata_aug : ProblemData (augmentedMatrix M) (augmentedVector r) lambda :=
    augmented_problem_data M r lambda hdata
  have hβ_aug : NonzeroCoordinates (signedToPositiveInitialization β γ) :=
    (signed_initialization_nondegenerate_iff β γ).mpr hβγ
  have hu_aug : ∀ ε > 0, posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
      (signedToPositiveInitialization β γ) (u_pos ε) :=
    fun ε hε => dln_dynamics_reduction M r lambda hdata.psd.symm β γ w ε (hw ε hε)
  have hy_pos : ∀ μ > 0,
      IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ (y μ) :=
    fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x_lasso μ)
      (hpenalty μ hμ) (hx_lasso μ hμ)
  have h_monotone_aug : ∀ j : ι ⊕ ι, MonotoneOn (fun μ => μ * y μ j) (Set.Ioi 0) :=
    signedCanonicalSplit_scaled_monotonicity M r lambda x_lasso hdata hx_lasso h_monotone
  have h_pos_tendsto :=
    pos_lasso_connection_monotone (augmentedMatrix M) (augmentedVector r) lambda
      (signedToPositiveInitialization β γ) s hs u_pos hdata_aug hβ_aug hu_aug y hy_pos
      h_monotone_aug
  have h_min_eq :
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda s = lassoMin M r lambda s :=
    (lasso_min_eq_augmented_pos_lasso_min M r lambda s (hpenalty s hs) (x_lasso s)
      (hx_lasso s hs)).symm
  rw [h_min_eq] at h_pos_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_pos_tendsto ?_ ?_
  · -- `lassoMin M r lambda s` lower-bounds every value of the signed objective, since
    -- `lassoMin` is the infimum of `lassoObjective` and `x_lasso s` witnesses the
    -- boundedness needed to apply `ciInf_le`.
    refine .of_forall fun ε => ciInf_le ⟨lassoObjective M r lambda s (x_lasso s), ?_⟩ _
    rintro _ ⟨z, rfl⟩
    exact isMinOn_iff.mp (hx_lasso s hs) z (Set.mem_univ z)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lassoObjective_averageTrajectory_le M r (hpenalty s hs)
      (hw ε hε).cont_diff.continuous ε

end Lasso

end

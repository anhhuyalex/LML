/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Lasso.Bounds.Delta
import LeanMachineLearning.Optimization.Lasso.Bounds.ParametricPathLipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefInnerInverse
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.Optimization.Lasso.LCP
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval

/-!
# Regularity of the positive lasso path and its dual certificate

Let `x(μ)` be minimizers of the positive lasso and `z(μ) = μ x(μ)` the scaled path. This file
provides the regularity of `z` that the energy estimates of Section 4.6 of `docs/Lasso.md` need.

## Main results

* `scaled_path_zero_near_zero`: `z` vanishes near `μ = 0` (Lemma 4.10).
* `scaledPrimalPath_regular_of_path_regular`: if `x` is absolutely continuous on compact subsets of
  `(0, ∞)`, then `z` is absolutely continuous on compact subsets of `[0, ∞)`.
* `monotone_positive_path_lipschitz`: if the coordinates of `z` are nondecreasing, then `z` is
  locally Lipschitz (Lemma 4.12).
* `exists_dual_certificate_for_positive_path`: the dual path of `z` and its regularity (Lemma 4.11).
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-- The value of `lassoObjective` at the origin is `0`: the quadratic loss vanishes
(since both `⟨0, M0⟩` and `⟨r,0⟩` are `0`) and so does the `L¹` penalty. Used to bound the
"junk" branch of `posLassoMin`'s nested infimum by a genuine feasible point. -/
lemma lassoObjective_zero (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) :
    lassoObjective M r lambda μ 0 = 0 := by
  dsimp [lassoObjective, quadraticLoss]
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
Nonnegative y), lassoObjective M r lambda μ y`. For nonnegative `y`, `g y` collapses to
`lassoObjective M r lambda μ y` (the index type `Nonnegative y` is a true proposition,
hence a one-point type, so the inner infimum is constant, `ciInf_const`); for non-nonnegative
`y`, the index type is empty, so `g y` is the junk value `Real.iInf_of_isEmpty _ = 0`. The
selected minimizer `y0` is itself a lower bound for `g` on *every* `y`: on nonnegative `y` this
is minimality (`hy0min`), and on non-nonnegative `y` it follows because `lassoObjective
M r lambda μ y0 ≤ lassoObjective M r lambda μ 0 = 0` (`0` is itself a nonnegative
competitor, so `hy0min` applies to it, and the objective vanishes there by
`lassoObjective_zero`). Hence `y0` minimizes `g` over `Set.univ`, and the
`ciInf_le`/`le_ciInf` argument of `lassoMin_eq_of_isLassoMinimizer` applies to `g`.
-/
lemma posLassoMin_eq_of_isPositiveLassoMinimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y0 : EuclideanSpace ℝ ι) (hmin : IsPositiveLassoMinimizer M r lambda μ y0) :
    posLassoMin M r lambda μ = lassoObjective M r lambda μ y0 := by
  obtain ⟨hy0nn, hy0min⟩ := hmin
  set g : EuclideanSpace ℝ ι → ℝ :=
    fun y => ⨅ (_h : Nonnegative y), lassoObjective M r lambda μ y with hg
  have hg_eq_of_nonneg : ∀ y, Nonnegative y → g y = lassoObjective M r lambda μ y := by
    intro y hy
    rw [hg]
    have : Nonempty (Nonnegative y) := ⟨hy⟩
    exact ciInf_const
  have hg_eq_of_not_nonneg : ∀ y, ¬ Nonnegative y → g y = 0 := by
    intro y hy
    rw [hg]
    have : IsEmpty (Nonnegative y) := ⟨hy⟩
    exact Real.iInf_of_isEmpty _
  have hg_y0 : g y0 = lassoObjective M r lambda μ y0 := hg_eq_of_nonneg y0 hy0nn
  have hy0_le_zero : lassoObjective M r lambda μ y0 ≤ 0 := by
    have h0 := isMinOn_iff.mp hy0min 0 Nonnegative_zero
    rwa [lassoObjective_zero] at h0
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
  -- (Mathlib: LipschitzOnWith.absolutelyContinuousOnInterval)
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
    (hM_psd : M.PosSemidef)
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
`Mathlib.MeasureTheory.Function.AbsolutelyContinuous`.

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
    (hM_psd : M.PosSemidef)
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
    (hMdagger : Mdagger.PosSemidef) (hinverse : M * Mdagger * M = M)
    (hsol : ∀ μ ≥ 0, isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ)) :
    ParametricLCPDualRegular M Mdagger r lambda w :=
  parametric_lcp_dual_regular M Mdagger r lambda _ _ hdata hsol hMdagger hinverse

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
1. By `Matrix.PosSemidef.exists_posSemidef_mul_mul_eq_self`, let `Mdagger` be a positive
   semidefinite matrix with `M * Mdagger * M = M`.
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
  obtain ⟨Mdagger, hMdagger, hinverse⟩ := hdata.psd.exists_posSemidef_mul_mul_eq_self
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
  · exact dual_certificate_regularity M Mdagger r lambda x_lasso w hdata hMdagger hinverse hsol
  · exact hsol

/-- Extends coordinatewise monotonicity of `μ ↦ μ x(μ)` from `(0,∞)` (as given by the
Theorem 3.1/3.2 hypothesis) to all of `[0,∞)`, using that the scaled path vanishes and is
coordinatewise nonnegative at `μ = 0`. Reused by both `monotone_positive_path_lipschitz` and
`pos_lasso_connection_monotone`. -/
lemma scaledPrimalPath_mono_of_monotoneOn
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

end Lasso

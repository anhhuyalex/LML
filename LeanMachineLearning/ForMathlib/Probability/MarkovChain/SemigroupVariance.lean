/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Semigroups.FixedSubspace
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.Semigroups.SymmetricSmoothing
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import TauCeti.Probability.Moments.Variance
public import TauCeti.Analysis.Semigroups.Generator.Basic
import LeanMachineLearning.ForMathlib.Analysis.Semigroups.DissipativeDecay

/-!
# Variance along a Markov semigroup

Let `μ` be a probability measure and `S` a strongly continuous contraction semigroup on `L²(μ)` that
fixes the constant function `1`. The semigroup `S t f (x) = E[f (X t) | X 0 = x]` of a Markov
process with stationary measure `μ` is of this form. Then `S` preserves the mean. With the Dirichlet
form `-⟪A f, f⟫`, where `A` is the generator, the Poincaré inequality is equivalent to exponential
decay of the variance. If `S` is also symmetric and `S t f` tends to the mean of `f`, then the
variance of `f` is the integral of the Dirichlet form along the semigroup.

Positivity of the operators is not used.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_apply_eq_integral`: the mean is
  preserved.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.variance_apply_le_exp_iff`: the Poincaré
  inequality is equivalent to exponential decay of the variance.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_integral_neg_two_mul_inner_eq_variance`:
  the integral representation of the variance.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 2.18,
  `1 ⇔ 2`, and Corollary 2.30.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : StronglyContinuousSemigroup (Lp ℝ 2 μ)}

private lemma apply_eq_self_of_mem_range (h1 : ∀ t : ℝ≥0, S t (Lp.const 2 μ 1) = Lp.const 2 μ 1)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) (hf : f ∈ LinearMap.range (Lp.constₗ 2 μ ℝ : ℝ →ₗ[ℝ] Lp ℝ 2 μ)) :
    S t f = f := by
  obtain ⟨c, rfl⟩ := hf
  have hc : (Lp.constₗ 2 μ ℝ : ℝ →ₗ[ℝ] Lp ℝ 2 μ) c = c • Lp.const 2 μ (1 : ℝ) := by
    rw [← mul_one c, ← smul_eq_mul, LinearMap.map_smul]
    rw [smul_eq_mul, mul_one]
    rfl
  rw [hc, (S t).map_smul, h1]

/-- A contraction semigroup on `L²(μ)` that fixes the constants preserves the mean: `μ` is
stationary. -/
theorem integral_apply_eq_integral (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    (h1 : ∀ t : ℝ≥0, S t (Lp.const 2 μ 1) = Lp.const 2 μ 1) (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    ∫ x, S t f x ∂μ = ∫ x, f x ∂μ := by
  rw [← L2.inner_const_one (𝕜 := ℝ), ← L2.inner_const_one (𝕜 := ℝ)]
  exact ContinuousLinearMap.inner_apply_eq_inner_of_apply_eq_self (h t) (h1 t) f

/-- **Poincaré inequality for a Markov semigroup.** Let `S` be a contraction semigroup on `L²(μ)`
with generator `A` that fixes the constants. Then `Var (S t f) ≤ e^{-2 α t} Var f` for all `t` and
`f` if and only if `α Var f ≤ -⟪A f, f⟫` for all `f` in the domain of `A`. -/
theorem variance_apply_le_exp_iff (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    (h1 : ∀ t : ℝ≥0, S t (Lp.const 2 μ 1) = Lp.const 2 μ 1) (α : ℝ) :
    (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), Var[S t f; μ] ≤ exp (-(2 * α) * t) * Var[f; μ]) ↔
      ∀ f : S.generator.domain, α * Var[(f : Lp ℝ 2 μ); μ] ≤ -⟪S.generator f, (f : Lp ℝ 2 μ)⟫ := by
  have key := norm_starProjection_orthogonal_le_exp_iff h (apply_eq_self_of_mem_range h1) α
  simp only [← Measure.norm_starProjection_meanZeroL2_sq_eq_variance, Measure.meanZeroL2_def]
  rw [← key]
  refine forall₂_congr fun t f => ?_
  have he : exp (-(2 * α) * t) = exp (-α * t) ^ 2 := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [he, ← mul_pow]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

/-- **Integral representation of the variance** for a symmetric Markov semigroup: if `S t f` tends
to the mean of `f` in `L²(μ)`, then `Var f = 2 ∫₀^∞ -⟪A S t f, S t f⟫ dt` for every `f` in
`L²(μ)`. -/
theorem exists_integral_neg_two_mul_inner_eq_variance (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    (hS : S.generator.IsFormalAdjoint S.generator) {f : Lp ℝ 2 μ}
    (hf : Tendsto (fun t => S.realOperator t f) atTop (𝓝 (Lp.const 2 μ (∫ x, f x ∂μ)))) :
    ∃ u : ℝ → Lp ℝ 2 μ, (∀ t, 0 < t → (S.realOperator t f, u t) ∈ S.generator.graph) ∧
      IntegrableOn (fun t => -2 * ⟪u t, S.realOperator t f⟫) (Ioi 0) ∧
      ∫ t in Ioi 0, -2 * ⟪u t, S.realOperator t f⟫ = Var[f; μ] := by
  have hvar : ‖f‖ ^ 2 - ‖Lp.const 2 μ (∫ x, f x ∂μ)‖ ^ 2 = Var[f; μ] := by
    rw [← Measure.norm_starProjection_meanZeroL2_sq_eq_variance, ← average_eq_integral,
      ← Measure.starProjection_range_constₗ (𝕜 := ℝ), sub_eq_iff_eq_add']
    simp only [Measure.meanZeroL2_def]
    exact Submodule.norm_sq_eq_add_norm_sq_starProjection f _
  rw [← hvar]
  exact exists_integral_neg_two_mul_inner_eq ((norm_apply_le_one_iff_isDissipative S).1 h) hS
    (hf.norm.pow 2)

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# The strong law for `log (2 cosh)`, uniformly in the shift

For pairwise independent, identically distributed, integrable `G 0, G 1, …`, almost surely
`N⁻¹ ∑ᵢ log (2 cosh (G i + y)) → 𝔼 log (2 cosh (G 0 + y))` for every real `y` at once.

## Main results

* `Real.lipschitzWith_inv_mul_sum_log_two_mul_cosh_add`
* `ProbabilityTheory.ae_forall_tendsto_inv_mul_sum_log_two_mul_cosh_add`

## References

* N. Etemadi, *An elementary proof of the strong law of large numbers*, 1981.
-/

@[expose] public section

open MeasureTheory Filter Topology

/-- The average `y ↦ N⁻¹ ∑ᵢ log (2 cosh (g i + y))` is `1`-Lipschitz. -/
theorem Real.lipschitzWith_inv_mul_sum_log_two_mul_cosh_add {N : ℕ} (g : Fin N → ℝ) :
    LipschitzWith 1 fun y : ℝ => (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (g i + y)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd (i : Fin N) : |Real.log (2 * Real.cosh (g i + x)) -
      Real.log (2 * Real.cosh (g i + y))| ≤ |x - y| := by
    refine (Real.abs_log_two_mul_cosh_sub_le _ _).trans_eq ?_
    rw [add_sub_add_left_eq_sub]
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 N.cast_nonneg)]
  calc (N : ℝ)⁻¹ * |∑ i, (Real.log (2 * Real.cosh (g i + x)) -
        Real.log (2 * Real.cosh (g i + y)))|
      ≤ (N : ℝ)⁻¹ * (N * |x - y|) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hd i).trans_eq (by simp))
    _ ≤ |x - y| := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (abs_nonneg _) inv_mul_le_one

namespace ProbabilityTheory

/-- **Strong law for `log (2 cosh)`, simultaneously for all shifts.** -/
theorem ae_forall_tendsto_inv_mul_sum_log_two_mul_cosh_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ} (hint : Integrable (G 0) P)
    (hindep : Pairwise (Function.onFun (fun X Y => X ⟂ᵢ[P] Y) G))
    (hident : ∀ i, IdentDistrib (G i) (G 0) P P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i : Fin N,
      Real.log (2 * Real.cosh (G i ω + y))) atTop
        (𝓝 (∫ ω, Real.log (2 * Real.cosh (G 0 ω + y)) ∂P)) := by
  have hφ (y : ℝ) : Measurable fun x : ℝ => Real.log (2 * Real.cosh (x + y)) :=
    (Real.continuous_log_two_mul_cosh.comp (by fun_prop)).measurable
  have hae : ∀ᵐ ω ∂P, ∀ q : ℚ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i : Fin N,
      Real.log (2 * Real.cosh (G i ω + q))) atTop
        (𝓝 (∫ ω, Real.log (2 * Real.cosh (G 0 ω + q)) ∂P)) := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [strong_law_ae (fun i ω => Real.log (2 * Real.cosh (G i ω + q)))
      (integrable_log_two_mul_cosh_add hint q)
      (fun i j hij => (hindep hij).comp (hφ q) (hφ q)) fun i => (hident i).comp (hφ q)] with ω hω
    simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range
      (fun i => Real.log (2 * Real.cosh (G i ω + q)))] using hω
  have hcont : Continuous fun y : ℝ => ∫ ω, Real.log (2 * Real.cosh (G 0 ω + y)) ∂P :=
    continuous_iff_continuousAt.2 fun y =>
      (hasDerivAt_integral_log_two_mul_cosh_add hint y).continuousAt
  filter_upwards [hae] with ω hω y
  have hclosed := (LipschitzWith.uniformEquicontinuous _ 1 fun N : ℕ =>
    Real.lipschitzWith_inv_mul_sum_log_two_mul_cosh_add fun i : Fin N =>
      G i ω).equicontinuous.isClosed_setOfPred_tendsto (l := atTop) hcont
  exact hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 hω)
    (Rat.denseRange_cast (𝕜 := ℝ) y)

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshShift
import LeanMachineLearning.ForMathlib.Probability.UniformStrongLaw
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Probability.IdentDistrib

/-!
# The strong law for `log (2 cosh)`, uniformly in the shift

For pairwise independent, identically distributed, integrable `G 0, G 1, …`, almost surely
`N⁻¹ ∑ᵢ log (2 cosh (G i + y)) → 𝔼 log (2 cosh (G 0 + y))` for every real `y` at once.

## Main results

* `ProbabilityTheory.ae_forall_tendsto_inv_mul_sum_log_two_mul_cosh_add`

## References

* N. Etemadi, *An elementary proof of the strong law of large numbers*, 1981.
-/

@[expose] public section

open MeasureTheory Filter Topology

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
  have hL (x y y' : ℝ) : ‖Real.log (2 * Real.cosh (x + y)) - Real.log (2 * Real.cosh (x + y'))‖ ≤
      1 * dist y y' := by
    rw [one_mul, Real.norm_eq_abs, Real.dist_eq]
    exact (Real.abs_log_two_mul_cosh_sub_le _ _).trans_eq (by rw [add_sub_add_left_eq_sub])
  filter_upwards [ae_forall_tendsto_inv_smul_sum_of_dist_le hindep hident hφ
    (e := fun _ => (1 : ℝ)) (fun x y y' => hL x y y') measurable_const (integrable_const _)
    fun y => integrable_log_two_mul_cosh_add hint y] with ω hω y
  simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range
    (fun i => Real.log (2 * Real.cosh (G i ω + y)))] using hω y

end ProbabilityTheory

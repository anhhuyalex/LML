/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lyapunov monotonicity of a finite weighted log-partition function

For nonnegative weights `w a` on a finite type and a function `f`, the function
`β ↦ β⁻¹ (log ∑ₐ w a exp (β f a) - log ∑ₐ w a)` is nondecreasing on `{β | β ≠ 0}`
(`monotoneOn_inv_mul_log_sum_mul_exp_sub_log_sum`). This is
`ProbabilityTheory.monotoneOn_inv_mul_cgf_sub_log_real` for the measure `∑ₐ w a δ_a`. With the
probability weights `p = w / ∑ w` the function is `log ‖exp f‖_{L^β(p)}`. The case `w ≡ 1` is the
Gibbs monotonicity used for the SK model
(`SpinGlasses/Panchenko/Foundations/ThermodynamicLimit.lean`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

/-- **Lyapunov monotonicity for nonnegative weights:** for `w ≥ 0`,
`β ↦ β⁻¹ (log ∑ₐ w a exp (β f a) - log ∑ₐ w a)` is nondecreasing on `{β | β ≠ 0}`. (If all weights
vanish the function is identically `0`.) -/
theorem monotoneOn_inv_mul_log_sum_mul_exp_sub_log_sum {α : Type*} [Fintype α] (f w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) :
    MonotoneOn (fun β => β⁻¹ * (Real.log (∑ a, w a * Real.exp (β * f a)) -
      Real.log (∑ a, w a))) {0}ᶜ := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  set μ : Measure α := Measure.sum fun a => ENNReal.ofReal (w a) • Measure.dirac a with hμ
  have hfa : ∀ a, IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac a) := fun a =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.sum_fintype]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun a _ => measure_lt_top _ _
  have hint : ∀ g : α → ℝ, ∫ a, g a ∂μ = ∑ a, w a * g a := fun g => by
    rw [hμ, Measure.sum_fintype, integral_finsetSum_measure fun a _ => Integrable.of_finite]
    exact Finset.sum_congr rfl fun a _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 a), smul_eq_mul]
  have h1 : μ.real Set.univ = ∑ a, w a := by
    simpa using hint fun _ => 1
  have := monotoneOn_inv_mul_cgf_sub_log_real (μ := μ) f
  simp only [cgf, mgf, hint, h1] at this
  exact this.mono fun t ht => ⟨Integrable.of_finite, ht⟩

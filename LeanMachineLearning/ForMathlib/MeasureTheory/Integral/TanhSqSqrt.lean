/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The map `r ↦ E tanh²(z √r)` for an arbitrary probability law of `z`

The replica-symmetric equation `q = E tanh²(z √r)` (Talagrand, *Spin Glasses* Vol. I, (1.74),
(5.82)) uses the standard Gaussian for `z`, but the following facts hold for every probability
law `P` of `z` on `ℝ`. The square root is Mathlib's, so no sign condition on `r` is needed.

* `MeasureTheory.continuous_integral_tanh_sq_sqrt`: `r ↦ ∫ tanh²(z √r) dP(z)` is continuous
  (dominated convergence with `tanh² ≤ 1`);
* `MeasureTheory.integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure`: its values lie in
  `[0, 1]`;
* `MeasureTheory.exists_q_eq_integral_tanh_sq_sqrt_of_continuousOn`: for `r` continuous on `[0, 1]`
  the equation `q = E tanh²(z √(r q))` has a solution `q ∈ [0, 1]` (Brouwer in dimension one);
* `MeasureTheory.integral_integral_tanh_sq_sub_eq_zero`: for independent laws `μ`, `ν` of `b` and
  `y` with `E tanh²(y + b) = q` the iterated integral of `tanh²(y + b) - q` vanishes.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **The map `r ↦ E tanh²(z √r)` is continuous**, for every probability law of `z` on `ℝ`
(the book takes a standard Gaussian).  Dominated convergence with the bound `tanh² ≤ 1`; the
square root is Mathlib's, so no sign condition on `r` is needed. -/
theorem continuous_integral_tanh_sq_sqrt (P : Measure ℝ) [IsProbabilityMeasure P] :
    Continuous fun r : ℝ => ∫ z, Real.tanh (z * √r) ^ 2 ∂P := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun r => ?_) (fun r => ?_)
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · exact ((Real.continuous_tanh.comp (by fun_prop : Continuous fun z : ℝ => z * √r)).pow
      2).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Real.tanh_sq_lt_one _).le
  · exact (Real.continuous_tanh.comp (by fun_prop : Continuous fun r : ℝ => z * √r)).pow 2

/-- `0 ≤ E tanh²(z √r) ≤ 1` for every probability law of `z`. -/
theorem integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure (P : Measure ℝ)
    [IsProbabilityMeasure P] (r : ℝ) : ∫ z, Real.tanh (z * √r) ^ 2 ∂P ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun z => sq_nonneg _, ?_⟩
  have hint : Integrable (fun z => Real.tanh (z * √r) ^ 2) P :=
    integrable_tanh_sq (fun z : ℝ => z * √r) (by fun_prop)
  calc ∫ z, Real.tanh (z * √r) ^ 2 ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
        integral_mono hint (integrable_const _) fun z => (Real.tanh_sq_lt_one _).le
    _ = 1 := by simp

/-- **Existence in Theorem 5.5.4 (5.82).**  For any `r` continuous on `[0, 1]`, the equation
`q = E tanh²(z √(r q))` has a solution `q ∈ [0, 1]`: the map `q ↦ E tanh²(z √(r q))` is a
continuous self-map of `[0, 1]`.  Neither `r ≥ 0` nor the Gaussian law of `z` is used. -/
theorem exists_q_eq_integral_tanh_sq_sqrt_of_continuousOn (P : Measure ℝ)
    [IsProbabilityMeasure P] {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1)) :
    ∃ q ∈ Icc (0 : ℝ) 1, q = ∫ z, Real.tanh (z * √(r q)) ^ 2 ∂P := by
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (f := fun q => ∫ z, Real.tanh (z * √(r q)) ^ 2 ∂P)
    ((continuous_integral_tanh_sq_sqrt P).comp_continuousOn hr) zero_le_one
    (fun q _ => integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure P (r q))
  exact ⟨q, hq, hfix.symm⟩

/-- **The average of `tanh²(y + b) - q` vanishes.** For independent probability laws `μ` of `b` and
`ν` of `y` such that `E tanh²(y + b) = q`, i.e. `∫ tanh² d(μ ∗ ν) = q`, the iterated integral of
`tanh²(y + b) - q` is zero. -/
theorem integral_integral_tanh_sq_sub_eq_zero (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (q : ℝ) (hq : ∫ u, Real.tanh u ^ 2 ∂(μ ∗ ν) = q) :
    ∫ β, ∫ y, (Real.tanh (y + β) ^ 2 - q) ∂ν ∂μ = 0 := by
  have hint₂ : Integrable (fun u : ℝ => Real.tanh u ^ 2) (μ ∗ ν) :=
    integrable_tanh_sq id (by fun_prop)
  have hint : Integrable (fun u : ℝ => Real.tanh u ^ 2 - q) (μ ∗ ν) :=
    hint₂.sub (integrable_const q)
  simp_rw [add_comm _ (_ : ℝ)]
  rw [← integral_conv hint, integral_sub hint₂ (integrable_const q), hq]
  simp

end MeasureTheory

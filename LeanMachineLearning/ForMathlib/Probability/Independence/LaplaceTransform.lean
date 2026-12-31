/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LaplaceTransformENNReal
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# The Laplace transform of a countable sum of independent variables

For independent random variables `Xᵢ` with values in `[0, ∞]`, the Laplace transform of the sum is
the product of the transforms. With the transforms written as `exp(-cᵢ)`, `cᵢ ∈ [0, ∞]`, the product
is `exp(-∑ cᵢ)`, also when the sums are infinite.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The Laplace transform of a sum of independent variables** with values in `[0, ∞]`. The
transforms are written as `exp(-cᵢ)` with `cᵢ ∈ [0, ∞]`, and the family is countable. -/
theorem iIndepFun.lintegral_exp_neg_tsum {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞}
    (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P) {c : ι → ℝ≥0∞}
    (hc : ∀ i, ∫⁻ ω, EReal.exp (-(X i ω : EReal)) ∂P = EReal.exp (-(c i : EReal))) :
    ∫⁻ ω, EReal.exp (-((∑' i, X i ω : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∑' i, c i : ℝ≥0∞) : EReal)) := by
  have := hX.isProbabilityMeasure
  have he := EReal.continuous_exp_neg_coe.measurable
  wlog hX' : ∀ i, Measurable (X i) generalizing X
  · have h := ae_all_iff.2 fun i => (hXm i).ae_eq_mk
    have h' := this (hX.congr fun i => (hXm i).ae_eq_mk)
      (fun i => (hXm i).measurable_mk.aemeasurable) (fun i => ?_) fun i => (hXm i).measurable_mk
    · rw [← h']
      exact lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
    · rw [← hc i]
      exact lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  refine tendsto_nhds_unique (tendsto_lintegral_exp_neg_sum hXm) ?_
  have hpart : ∀ K : Finset ι, ∫⁻ ω, EReal.exp (-((∑ i ∈ K, X i ω : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∑ i ∈ K, c i : ℝ≥0∞) : EReal)) := fun K => by
    simp_rw [EReal.exp_neg_coe_sum, ← hc]
    exact lintegral_prod_eq_prod_lintegral_of_indepFun K _ (hX.comp _ fun _ => he)
      fun i => he.comp (hX' i)
  simp only [hpart]
  exact (EReal.continuous_exp_neg_coe.tendsto _).comp CompleteLattice.summable.hasSum

end ProbabilityTheory

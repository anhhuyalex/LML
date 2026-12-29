/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Initialization.DeepNNGPTheorems
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.Optimization.NTK.Initialization.ConditionalConcentration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration of Gaussian-Weighted Averages (Readout Layer)

The backward sensitivity at the top hidden layer is `g_{d-1} = W_d ⊙ φ'(h_{d-1})` with an
independent
standard Gaussian readout `W_d`, so its Gram entry is `n⁻¹ ∑ⱼ aⱼ² yⱼ` with
`yⱼ = φ'(h^α_j) φ'(h^β_j)`.
`NTK.tendstoInMeasure_gaussianSq_weighted_average` shows this has the same limit as the unweighted
average, abstractly in the weights `y`.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NTK

/-- **Events in the past and an independent Gaussian readout.** Let `S n` be measurable sets of
pairs `(w, a)` with `a ∈ ℝⁿ`. If for all large `n` and every fixed past `w` the section of `S n` has
probability at most `b n w` under `a ~ 𝒩(0, Iₙ)`, and `b n → 0` in measure, then the probability of
`(w, a) ∈ S n` tends to `0`, where `a` consists of the first `n` coordinates of an independent
standard Gaussian sequence. -/
theorem tendsto_measure_gaussianReadout_of_section_le
    {Ω : Type*} [MeasurableSpace Ω] (νH : Measure Ω) [IsFiniteMeasure νH]
    {S : ∀ n : ℕ, Set (Ω × (Fin n → ℝ))} (hS : ∀ n, MeasurableSet (S n)) {b : ℕ → Ω → ℝ}
    (hb : TendstoInMeasure νH b atTop (fun _ => 0))
    (hsec : ∀ᶠ n in atTop, ∀ w, (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {a | (w, a) ∈ S n} ≤ ENNReal.ofReal (b n w)) :
    Tendsto (fun n : ℕ => (νH.prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      {q | (q.1, fun j : Fin n => q.2 j.val) ∈ S n}) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_lintegral_min_one_ofReal hb) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsec] with n hn
  calc _ = (νH.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) (S n) :=
        ((MeasurePreserving.id νH).prod (Measure.measurePreserving_prefixMap (gaussianReal 0 1) n)
          ).measure_preimage (hS n).nullMeasurableSet
    _ = ∫⁻ w, (Measure.pi fun _ : Fin n => gaussianReal 0 1) {a | (w, a) ∈ S n} ∂νH :=
        Measure.prod_apply (hS n)
    _ ≤ _ := lintegral_mono fun w => le_min prob_le_one (hn w)

/-- **Gaussian-weighted averages.** Let `a ~ 𝒩(0, I)` be independent of the weights `y n w`. If the
plain average `n⁻¹ ∑ⱼ yⱼ → c₁` and the average of squares `n⁻¹ ∑ⱼ yⱼ² → c₂` converge in measure
(the latter is only used to make the fluctuation tight), then the Gaussian-weighted average
`n⁻¹ ∑ⱼ aⱼ² yⱼ → c₁` in measure.

Proof: `n⁻¹ ∑ⱼ aⱼ² yⱼ - n⁻¹ ∑ⱼ yⱼ = n⁻¹ ∑ⱼ (aⱼ² - 1) yⱼ` has conditional Chebyshev bound
`Var(a₁² - 1) · (n⁻¹ ∑ⱼ yⱼ²) / (n ε²)` (`chebyshev_centeredSquare_weighted`), which tends to `0` in
measure; `tendsto_measure_gaussianReadout_of_section_le` integrates over the past. -/
theorem tendstoInMeasure_gaussianSq_weighted_average
    {Ω : Type*} [MeasurableSpace Ω] (νH : Measure Ω) [IsProbabilityMeasure νH]
    (y : ∀ n : ℕ, Ω → Fin n → ℝ) (hy : ∀ n j, Measurable fun w => y n w j) (c₁ c₂ : ℝ)
    (hD : TendstoInMeasure νH (fun (n : ℕ) (w : Ω) => (n : ℝ)⁻¹ * ∑ j : Fin n, y n w j) atTop
      (fun _ => c₁))
    (hM : TendstoInMeasure νH (fun (n : ℕ) (w : Ω) => (n : ℝ)⁻¹ * ∑ j : Fin n, y n w j ^ 2) atTop
      (fun _ => c₂)) :
    TendstoInMeasure (νH.prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      (fun (n : ℕ) (q : Ω × (ℕ → ℝ)) => (n : ℝ)⁻¹ * ∑ j : Fin n, q.2 j.val ^ 2 * y n q.1 j)
      atTop (fun _ => c₁) := by
  have hD0 := tendstoInMeasure_comp_measurePreserving hD
    (measurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (fun n => by fun_prop) measurable_const
  -- the fluctuation `n⁻¹ ∑ (aⱼ² - 1) yⱼ` tends to `0` in measure
  refine tendstoInMeasure_trans (fun ε hε => ?_) hD0
  refine (tendsto_measure_gaussianReadout_of_section_le νH
    (S := fun n => {q | ε ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, (q.2 j ^ 2 - 1) * y n q.1 j|})
    (fun n => measurableSet_le measurable_const (by fun_prop))
    (tendstoInMeasure_const_mul_inv_nat_mul
      (Var[fun x : ℝ => x ^ 2 - 1; gaussianReal 0 1] * (ε ^ 2)⁻¹) hM) ?_).congr fun n => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn w
    refine (chebyshev_centeredSquare_weighted n (y n w) hε).trans_eq (congrArg ENNReal.ofReal ?_)
    field_simp
  · simp only [Set.mem_ofPred_eq, Real.dist_eq, ← mul_sub, ← Finset.sum_sub_distrib, sub_one_mul]

end NTK

end

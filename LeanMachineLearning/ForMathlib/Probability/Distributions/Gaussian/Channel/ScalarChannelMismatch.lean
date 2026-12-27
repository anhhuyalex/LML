/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Mismatched priors and reflection for the scalar Gaussian channel

For the scalar channel `Y = √s x + z`, the expected log-partition function with a mismatched prior
is at most the one with the true prior (Gibbs inequality, by Jensen's inequality for the
logarithm and the identity `∫ Z dN(0, 1) = 1`). Combined with the reflection symmetry
`Φ_den(μ⁻, s) = Φ_den(μ, s)`, this bounds the free entropy seen with a reflected hidden value.

## Main results

* `ProbabilityTheory.integral_scalarChannelZ_gaussian`: the Gaussian average of the likelihood
  ratio is one.
* `ProbabilityTheory.integral_log_scalarChannelZ_le_of_prior`: Gibbs inequality for priors.
* `ProbabilityTheory.scalarChannelFreeEntropy_map_neg`: reflection invariance of `Φ_den`.
* `ProbabilityTheory.integral_log_scalarChannelZ_neg_le`: reflected hidden value gives at most
  `Φ_den`.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace ProbabilityTheory


/-- The Gaussian average of the likelihood ratio of the scalar channel is one. -/
theorem integral_scalarChannelZ_gaussian (p : Measure ℝ) [IsProbabilityMeasure p] {s : ℝ}
    (hs : 0 ≤ s) : ∫ y, Z[p, s, y] ∂gaussianReal 0 1 = 1 := by
  have h1 (x : ℝ) : ∫ y, exp (√s * x * y - s * x ^ 2 / 2) ∂gaussianReal 0 1 = 1 := by
    simp_rw [sub_eq_add_neg, exp_add]
    rw [integral_mul_const, integral_exp_mul_gaussianReal_zero_one, mul_pow, sq_sqrt hs, ← exp_add]
    simp
  have hint : Integrable (fun z : ℝ × ℝ => exp (√s * z.1 * z.2 - s * z.1 ^ 2 / 2))
      (p.prod (gaussianReal 0 1)) := by
    refine (integrable_prod_iff (by fun_prop)).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
    · exact Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    · simp_rw [norm_of_nonneg (exp_pos _).le, h1]
      exact integrable_const _
  rw [← integral_integral_swap (f := fun x y => exp (√s * x * y - s * x ^ 2 / 2)) hint]
  simp [h1]

/-- **Gibbs inequality for the scalar channel (mismatched prior):** the expected log-partition
function of the scalar Gaussian channel with the prior `p` is at most the one with the true prior
`q`, when the hidden value is drawn from `q`. -/
theorem integral_log_scalarChannelZ_le_of_prior (p q : Measure ℝ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {R R' s : ℝ} (hp : ∀ᵐ x ∂p, |x| ≤ R) (hq : ∀ᵐ x ∂q, |x| ≤ R')
    (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, log (Z[p, s, (√s * z.1 + z.2)]) ∂q.prod (gaussianReal 0 1) ≤
      ∫ z : ℝ × ℝ, log (Z[q, s, (√s * z.1 + z.2)]) ∂q.prod (gaussianReal 0 1) := by
  have hm : Measurable fun z : ℝ × ℝ => √s * z.1 + z.2 := by fun_prop
  have hlaw := map_prod_gaussianReal_eq_withDensity q hs
  have hcp := (continuous_log_scalarChannelZ hp hs).aestronglyMeasurable (μ :=
    (q.prod (gaussianReal 0 1)).map fun z => √s * z.1 + z.2)
  have hcq := (continuous_log_scalarChannelZ hq hs).aestronglyMeasurable (μ :=
    (q.prod (gaussianReal 0 1)).map fun z => √s * z.1 + z.2)
  have hip := (integrable_map_measure hcp hm.aemeasurable).2
    (integrable_log_scalarChannelZ hp hq hs)
  have hiq := (integrable_map_measure hcq hm.aemeasurable).2
    (integrable_log_scalarChannelZ hq hq hs)
  have hP : IsProbabilityMeasure ((q.prod (gaussianReal 0 1)).map fun z => √s * z.1 + z.2) :=
    inferInstance
  rw [← integral_map hm.aemeasurable hcp, ← integral_map hm.aemeasurable hcq]
  rw [hlaw] at hip hiq hP ⊢
  have h1 := integral_scalarChannelZ_gaussian p hs
  exact integral_log_le_integral_log_withDensity (continuous_scalarChannelZ hq s).aemeasurable
    (ae_of_all _ (scalarChannelZ_pos hp hs)) (ae_of_all _ (scalarChannelZ_pos hq hs))
    (.of_integral_ne_zero (h1 ▸ one_ne_zero)) h1.le hip hiq

/-- The likelihood ratio of the reflected prior is the reflected likelihood ratio. -/
theorem scalarChannelZ_map_neg (μ : Measure ℝ) (s y : ℝ) :
    Z[(μ.map fun x => -x), s, y] = Z[μ, s, (-y)] := by
  rw [integral_map measurable_neg.aemeasurable (by
    fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only []
  congr 1
  ring

/-- The reflected prior is supported in the same interval. -/
theorem ae_abs_le_map_neg {μ : Measure ℝ} {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∀ᵐ x ∂μ.map (fun x : ℝ => -x), |x| ≤ R := by
  rw [ae_map_iff measurable_neg.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [hμ] with x hx
  simpa using hx

/-- **Reflection symmetry of the scalar free entropy:** `Φ_den(μ⁻, s) = Φ_den(μ, s)`. -/
theorem scalarChannelFreeEntropy_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) :
    scalarChannelFreeEntropy (μ.map fun x => -x) s = scalarChannelFreeEntropy μ s := by
  have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
    ⟨measurable_neg, rfl⟩
  have hγ : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simp⟩
  have : IsProbabilityMeasure (μ.map fun x : ℝ => -x) :=
    inferInstance
  have hcont := continuous_log_scalarChannelZ (ae_abs_le_map_neg hμ) hs
  have hg : Measurable fun z : ℝ × ℝ =>
      log (Z[(μ.map fun x : ℝ => -x), s, (√s * z.1 + z.2)]) :=
    hcont.measurable.comp (by fun_prop)
  rw [scalarChannelFreeEntropy_def, scalarChannelFreeEntropy_def,
    ← (hmn.prod hγ).integral_comp_of_aestronglyMeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, scalarChannelZ_map_neg]
  congr 3
  funext x
  congr 1
  ring

/-- **Negative overlap.** Taking the hidden value reflected, the expected log-partition function
with the prior `μ` is at most the free entropy `Φ_den(μ, s)`. -/
theorem integral_log_scalarChannelZ_neg_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, log (Z[μ, s, (√s * -z.1 + z.2)]) ∂μ.prod (gaussianReal 0 1) ≤
      scalarChannelFreeEntropy μ s := by
  have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
    ⟨measurable_neg, rfl⟩
  have : IsProbabilityMeasure (μ.map fun x : ℝ => -x) :=
    inferInstance
  have hcont := continuous_log_scalarChannelZ hμ hs
  have hg : Measurable fun z : ℝ × ℝ => log (Z[μ, s, (√s * z.1 + z.2)]) :=
    hcont.measurable.comp (by fun_prop)
  have h := integral_log_scalarChannelZ_le_of_prior μ (μ.map fun x : ℝ => -x) hμ
    (ae_abs_le_map_neg hμ) hs
  have hL : ∫ z : ℝ × ℝ, log (Z[μ, s, (√s * -z.1 + z.2)]) ∂μ.prod (gaussianReal 0 1) =
      ∫ z : ℝ × ℝ, log (Z[μ, s, (√s * z.1 + z.2)])
        ∂(μ.map fun x : ℝ => -x).prod (gaussianReal 0 1) :=
    (hmn.prod (MeasurePreserving.id (gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
      hg.aestronglyMeasurable
  calc ∫ z : ℝ × ℝ, log (Z[μ, s, (√s * -z.1 + z.2)]) ∂μ.prod (gaussianReal 0 1)
      = ∫ z : ℝ × ℝ, log (Z[μ, s, (√s * z.1 + z.2)])
        ∂(μ.map fun x : ℝ => -x).prod (gaussianReal 0 1) := hL
    _ ≤ scalarChannelFreeEntropy (μ.map fun x : ℝ => -x) s := h
    _ = scalarChannelFreeEntropy μ s := scalarChannelFreeEntropy_map_neg μ hμ hs

end ProbabilityTheory

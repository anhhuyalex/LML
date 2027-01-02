/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUpperBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RademacherScalarChannel
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The replica-symmetric formula for a perceptron with a teacher and labels without noise

The labels are the signs of Gaussian fields. This file computes the free entropy of this output
channel, and it reduces the statement that the teacher is found exactly to an inequality for
functions of one variable: the replica-symmetric free entropy is at most `-log 2` if the potential
at every overlap `q < 1` is at most `-log 2`.

## Main results

* `ProbabilityTheory.outputFreeEntropy_sign_label`: the free entropy of the sign of a Gaussian
  field.
* `ProbabilityTheory.scalarChannelOverlap_rademacher_lt_one`: the overlap of the scalar channel.
* `ProbabilityTheory.glmRSFreeEntropy_sign_label_le`: the reduction.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set
open TauCeti.Probability (rademacherMeasure)

namespace ProbabilityTheory

/-- The probability that `c + σ W` is not negative, for a standard Gaussian variable `W`. -/
theorem measureReal_le_add_mul_gaussianReal {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (gaussianReal 0 1).real {w | 0 ≤ c + σ * w} = cdf (gaussianReal 0 1) (c / σ) := by
  rw [cdf_eq_real, ← (Measure.measurePreserving_neg (gaussianReal 0 1)).measureReal_preimage
    measurableSet_Iic.nullMeasurableSet]
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, mem_Iic, le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- **The free entropy of the sign of a Gaussian field.** If the part of the field with the variance
`q` is known, the probability of the label `1` is `Φ (√q / √(1 - q) * v)`. The free entropy is minus
the mean entropy of the label. -/
theorem outputFreeEntropy_sign_label {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    outputFreeEntropy .count
        (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) 1 q =
      2 * ∫ v, cdf (gaussianReal 0 1) (√q / √(1 - q) * v) *
        log (cdf (gaussianReal 0 1) (√q / √(1 - q) * v)) ∂gaussianReal 0 1 := by
  have hσ : 0 < √(1 - q) := sqrt_pos.2 (by linarith [hq.2])
  have h := outputFreeEntropy_add_sq (ν := .count)
    (f := fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then (1 : ℝ) else 0)
    (fun y => .ite ((Measurable.ite measurableSet_Ici measurable_const measurable_const)
      (measurableSet_singleton y)) measurable_const measurable_const) √q √(1 - q)
  rw [sq_sqrt hq.1, sq_sqrt (by linarith [hq.2]), add_sub_cancel] at h
  have h1 (c : ℝ) : ∫ w, (if (if 0 ≤ c + √(1 - q) * w then (1 : ℤˣ) else -1) = 1 then (1 : ℝ)
      else 0) ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) (c / √(1 - q)) := by
    rw [← measureReal_le_add_mul_gaussianReal hσ, ← integral_indicator_one
      (measurableSet_le measurable_const (by fun_prop))]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases h0 : 0 ≤ c + √(1 - q) * w <;> simp [h0]
  have h2 (c : ℝ) : ∫ w, (if (if 0 ≤ c + √(1 - q) * w then (1 : ℤˣ) else -1) = -1 then (1 : ℝ)
      else 0) ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) (-(c / √(1 - q))) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← h1 c]
    have hi : Integrable (fun w => if (if 0 ≤ c + √(1 - q) * w then (1 : ℤˣ) else -1) = 1 then
        (1 : ℝ) else 0) (gaussianReal 0 1) :=
      .of_bound (Measurable.ite ((Measurable.ite (measurableSet_le measurable_const (by fun_prop))
        measurable_const measurable_const) (measurableSet_singleton 1)) measurable_const
          measurable_const).aestronglyMeasurable 1 (.of_forall fun w => by split_ifs <;> simp)
    have h3 := integral_sub (integrable_const (1 : ℝ)) hi
    rw [integral_const, probReal_univ, one_smul] at h3
    rw [← h3]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases h0 : 0 ≤ c + √(1 - q) * w <;> simp [h0]
  rw [h, integral_count, Fintype.sum_eq_add (1 : ℤˣ) (-1) (by decide)
    (fun x hx => (Int.units_eq_one_or x).elim (absurd · hx.1) (absurd · hx.2))]
  simp only [h1, h2, mul_div_right_comm]
  have h3 := integral_neg_eq_self (μ := gaussianReal 0 1) fun v : ℝ =>
    cdf (gaussianReal 0 1) (√q / √(1 - q) * v) * log (cdf (gaussianReal 0 1) (√q / √(1 - q) * v))
  simp only [mul_neg] at h3
  rw [h3, two_mul]

/-- The overlap of the scalar channel with random signs is smaller than one. -/
theorem scalarChannelOverlap_rademacher_lt_one {r : ℝ} (hr : 0 ≤ r) :
    scalarChannelOverlap rademacherMeasure r < 1 := by
  rw [← (scalarChannelOverlap_rademacher_eq_integral_tanh hr).1, ← sub_pos]
  have hi : Integrable (fun z => tanh (r + √r * z)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => (abs_tanh_lt_one _).le)
  have h := integral_sub (integrable_const (1 : ℝ)) hi
  rw [integral_const, probReal_univ, one_smul] at h
  rw [← h]
  exact integral_pos_of_ae_pos (.of_forall fun z => sub_pos.2 (lt_of_abs_lt (abs_tanh_lt_one _)))
    ((integrable_const _).sub hi)

/-- **Exact recovery in the formula, from a one-dimensional inequality.** The signal has random
signs as coordinates, and the labels are signs without noise. Suppose that for every overlap
`q ∈ [0, 1)` there is an `r ≥ 0` such that the entropy of a random sign observed through the scalar
channel with the signal-to-noise ratio `r`, plus `r (1 - q) / 2`, is at most `α` times the entropy
of a label at the overlap `q`. Then the replica-symmetric free entropy is at most `-log 2`. This
is the value for a signal that is known exactly. -/
theorem glmRSFreeEntropy_sign_label_le {α : ℝ} (hα : 0 ≤ α) (h : ∀ q ∈ Ico (0 : ℝ) 1, ∃ r, 0 ≤ r ∧
    log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r + r * (1 - q) / 2 ≤
      -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (√q / √(1 - q) * v) *
        log (cdf (gaussianReal 0 1) (√q / √(1 - q) * v)) ∂gaussianReal 0 1))) :
    glmRSFreeEntropy rademacherMeasure .count
      (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) α ≤ -log 2 := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2
  have hm : ∫ x, x ^ 2 ∂rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  refine glmRSFreeEntropy_le_of_forall h2 hα (fun y s => by split_ifs <;> norm_num) fun r hr => ?_
  have hq : scalarChannelOverlap rademacherMeasure r ∈ Ico (0 : ℝ) 1 :=
    ⟨scalarChannelOverlap_nonneg _ r, scalarChannelOverlap_rademacher_lt_one hr⟩
  obtain ⟨r', hr', h1⟩ := h _ hq
  refine ⟨r', hr', ?_⟩
  rw [hm, outputFreeEntropy_sign_label hq, scalarChannelFreeEntropy_rademacher_eq hr']
  linarith

end ProbabilityTheory

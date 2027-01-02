/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The scalar Gaussian channel with a random sign as input

For the prior `½ δ₁ + ½ δ₋₁` the free entropy and the overlap of the scalar Gaussian channel with
the signal-to-noise ratio `r` are Gaussian integrals of `log cosh (r + √r z)` and `tanh (r + √r z)`.
The observation of the sign `x` is `√r x + z`, and multiplication by `x` turns it into `√r + x z`,
where `x z` has the law of `z`.

## Main results

* `MeasureTheory.measurePreserving_smul_of_ae_eq_one_or_eq_neg_one`: multiplication by an
  independent sign preserves a symmetric law.
* `ProbabilityTheory.scalarChannelOverlap_rademacher_eq_integral_tanh`: the overlap is the mean of
  `tanh` and also the mean of `tanh²`.
* `ProbabilityTheory.scalarChannelFreeEntropy_rademacher_eq`: the free entropy.
* `ProbabilityTheory.exists_scalarChannelOverlap_rademacher_eq`: the overlap takes all values in
  `[0, 1)`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Exercise 8.2.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open TauCeti.Probability

namespace MeasureTheory

/-- **Multiplication by an independent sign preserves a symmetric law.** The law `ρ` of the sign is
arbitrary, and `ν` is a law on a real vector space that is invariant under `x ↦ -x`. -/
theorem measurePreserving_smul_of_ae_eq_one_or_eq_neg_one {E : Type*} [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] [MeasurableSMul₂ ℝ E] {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {ν : Measure E} [SFinite ν] [ν.IsNegInvariant]
    (h : ∀ᵐ x ∂ρ, x = 1 ∨ x = -1) :
    MeasurePreserving (fun p : ℝ × E => p.1 • p.2) (ρ.prod ν) ν := by
  refine measurePreserving_snd.comp ((MeasurePreserving.id ρ).skew_product
    (g := fun x y => x • y) (by fun_prop) (h.mono fun x hx => ?_))
  rcases hx with rfl | rfl
  · simp
  · simp

end MeasureTheory

namespace ProbabilityTheory

variable {r q : ℝ}

/-- A function of `X₀ (√r X₀ + Z)` for a random sign `X₀` and an independent standard Gaussian
variable `Z` has the mean of the function of `√r + Z`. -/
private theorem integral_rademacher_prod_eq {G : ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    ∫ p : ℝ × ℝ, G (p.1 * (√r * p.1 + p.2)) ∂rademacherMeasure.prod (gaussianReal 0 1) =
      ∫ z, G (√r + z) ∂gaussianReal 0 1 := by
  have h1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_rademacherMeasure
  have h3 := (measurePreserving_smul_of_ae_eq_one_or_eq_neg_one (ν := gaussianReal 0 1)
    h1).integral_comp_of_aestronglyMeasurable (g := fun z => G (√r + z))
      (hG.comp (measurable_const_add √r)).aestronglyMeasurable
  rw [← h3]
  refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae h1).mono fun p hp => ?_)
  have h2 : p.1 * p.1 = 1 := by rcases hp with h | h <;> simp [h]
  exact congrArg G (by linear_combination √r * h2)

/-- The overlap of the scalar channel with random signs is the mean of `tanh² (r + √r Z)`, and by
the Nishimori identity also the mean of `tanh (r + √r Z)`. -/
theorem scalarChannelOverlap_rademacher_eq_integral_tanh (hr : 0 ≤ r) :
    ∫ z, tanh (r + √r * z) ∂gaussianReal 0 1 = scalarChannelOverlap rademacherMeasure r ∧
      ∫ z, tanh (r + √r * z) ^ 2 ∂gaussianReal 0 1 = scalarChannelOverlap rademacherMeasure r := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2
  have hz (z : ℝ) : √r * (√r + z) = r + √r * z := by rw [mul_add, mul_self_sqrt hr]
  have h1 := Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1) |>.ae
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_rademacherMeasure
  have hn (u : ℝ) : √r * (-1 * u) = -(√r * u) := by ring
  constructor
  · rw [← integral_mul_scalarChannelPosteriorMean_eq_overlap h2 hr]
    simp only [scalarChannelPosteriorMean_rademacher, ← hz]
    rw [← integral_rademacher_prod_eq (G := fun x => tanh (√r * x)) (by fun_prop)]
    refine integral_congr_ae (h1.mono fun p hp => ?_)
    rcases hp with h | h <;> simp only [h, one_mul, hn, tanh_neg, neg_one_mul (tanh _)]
  · rw [scalarChannelOverlap_rademacher_eq]
    simp only [← hz]
    rw [← integral_rademacher_prod_eq (G := fun x => tanh (√r * x) ^ 2) (by fun_prop)]
    refine integral_congr_ae (h1.mono fun p hp => ?_)
    rcases hp with h | h <;> simp only [h, one_mul, hn, tanh_neg, neg_sq]

/-- **The free entropy of the scalar channel with random signs** is the mean of
`log cosh (r + √r Z)` minus `r / 2`. -/
theorem scalarChannelFreeEntropy_rademacher_eq (hr : 0 ≤ r) :
    scalarChannelFreeEntropy rademacherMeasure r =
      ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r / 2 := by
  have hz (z : ℝ) : √r * (√r + z) = r + √r * z := by rw [mul_add, mul_self_sqrt hr]
  have h1 := Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1) |>.ae
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_rademacherMeasure
  have hn (u : ℝ) : √r * (-1 * u) = -(√r * u) := by ring
  have hi : Integrable (fun z => log (cosh (r + √r * z))) (gaussianReal 0 1) :=
    Real.lipschitzWith_log_cosh.integrable_comp_add_mul_gaussianReal r √r
  have hZ (y : ℝ) : log (∫ x, exp (√r * x * y - r * x ^ 2 / 2) ∂rademacherMeasure) =
      log (cosh (√r * y)) - r / 2 := by
    have h : ∫ x, exp (√r * x * y - r * x ^ 2 / 2) ∂rademacherMeasure =
        exp (-(r / 2)) * cosh (√r * y) := scalarChannelZ_rademacher r y
    rw [h, log_mul (exp_ne_zero _) (cosh_pos _).ne', log_exp]
    ring
  have h3 : ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r / 2 =
      ∫ z, (log (cosh (r + √r * z)) - r / 2) ∂gaussianReal 0 1 := by
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [h3, scalarChannelFreeEntropy_def]
  simp only [hZ, ← hz]
  rw [← integral_rademacher_prod_eq (G := fun x => log (cosh (√r * x)) - r / 2) (by fun_prop)]
  refine integral_congr_ae (h1.mono fun p hp => ?_)
  rcases hp with h | h <;> simp only [h, one_mul, hn, cosh_neg]

/-- Every number in `[0, 1)` is the overlap of the scalar channel with random signs. -/
theorem exists_scalarChannelOverlap_rademacher_eq (hq : q ∈ Ico (0 : ℝ) 1) :
    ∃ r, 0 ≤ r ∧ scalarChannelOverlap rademacherMeasure r = q := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le ae_abs_le_one_rademacherMeasure 2
  have hlim : Tendsto (fun r : ℝ => ∫ z, tanh (r + √r * z) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ _z : ℝ, 1 ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => by fun_prop) (.of_forall fun r => .of_forall fun z =>
        (abs_tanh_lt_one _).le) (integrable_const _) (.of_forall fun z =>
          tendsto_tanh_atTop.comp ?_)
    have h1 : Tendsto (fun r : ℝ => √r * (√r + z)) atTop atTop :=
      tendsto_sqrt_atTop.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ z
        tendsto_sqrt_atTop)
    exact h1.congr' ((eventually_ge_atTop 0).mono fun r hr => by
      rw [mul_add, mul_self_sqrt hr])
  rw [integral_const, probReal_univ, one_smul] at hlim
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_const_le hq.2).and (eventually_ge_atTop 0)).exists
  rw [(scalarChannelOverlap_rademacher_eq_integral_tanh hR0).1] at hR
  obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hR0
    ((continuousOn_scalarChannelOverlap h2).mono Icc_subset_Ici_self)
    ⟨by simpa [scalarChannelOverlap_rademacher_zero] using hq.1, hR⟩
  exact ⟨r, hr.1, hrq⟩

end ProbabilityTheory

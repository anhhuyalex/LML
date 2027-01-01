/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyReferenceMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# The free entropy of an output channel as the entropy of a mixture

An output channel has the density `f · s` with respect to `ν`, and the input `s` is Gaussian with
the variance `d ^ 2`. The part of the input with the variance `t * d ^ 2` is known. If this part is
counted as an observation, then the free entropy is the integral of `G * log G` for the mixture `G`
of the densities over the unknown part. So statements on the entropy of mixtures apply to output
channels.

The densities have an envelope `M` such that `M` and `M * log M` are integrable. For a finite
measure `ν` this includes densities that are bounded by a constant.

## Main results

* `ProbabilityTheory.outputFreeEntropy_eq_integral_prod`: the free entropy as such an integral.
* `ProbabilityTheory.integral_integral_prod_split_gaussianReal`: the mean over both parts of the
  input is the mean over the input.

## References

* No source found for this form. It is used for the relaxation of the hypotheses of Theorem 1 in
  J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {t : ℝ}

/-- **The free entropy of an output channel is the entropy of a mixture**, in which the known part
of the input belongs to the observation. The densities `h · s` have the envelope `M`. -/
theorem outputFreeEntropy_eq_integral_prod {h : Y → ℝ → ℝ} {M : Y → ℝ} (hMm : Measurable M)
    (hM : Integrable M ν) (hML : Integrable (fun y => M y * log (M y)) ν)
    (hhm : Measurable (Function.uncurry h)) (hh : ∀ y s, h y s ∈ Icc 0 (M y)) (d : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : outputFreeEntropy ν h (d ^ 2) (t * d ^ 2) = ∫ p : Y × ℝ,
      (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1) *
        log (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1)
          ∂ν.prod (gaussianReal 0 1) := by
  have h1 := outputFreeEntropy_add_sq (ν := ν) (fun y => hhm.of_uncurry_left (x := y))
    (√t * d) (√(1 - t) * d)
  have h2 (v w : ℝ) : √t * d * v + √(1 - t) * d * w = d * (√t * v + √(1 - t) * w) := by ring
  have h3 : (√t * d) ^ 2 + (√(1 - t) * d) ^ 2 = d ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  rw [h3, mul_pow √t, sq_sqrt ht.1] at h1
  simp only [h2] at h1
  rw [h1]
  refine (integral_prod (fun p : Y × ℝ =>
    (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1) *
      log (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1)) ?_).symm
  exact integrable_mixture_mul_log_of_le (M := fun p : Y × ℝ => M p.1)
    (f := fun p w => h p.1 (d * (√t * p.2 + √(1 - t) * w))) (by fun_prop) (hM.comp_fst _)
    (hML.comp_fst _) (hhm.comp (f := fun q : (Y × ℝ) × ℝ =>
      (q.1.1, d * (√t * q.1.2 + √(1 - t) * q.2))) (by fun_prop)) fun _ _ => hh _ _

/-- **A standard Gaussian variable is the sum of two independent ones** with the variances `t` and
`1 - t`. Here this is used for the mean of `∫ y, H y z ∂ν`, where `|H y z| ≤ B y` for an integrable
function `B`. -/
theorem integral_integral_prod_split_gaussianReal {H : Y → ℝ → ℝ} {B : Y → ℝ}
    (hH : Measurable (Function.uncurry H)) (hB : Integrable B ν) (hb : ∀ y z, |H y z| ≤ B y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ w, ∫ p : Y × ℝ, H p.1 (√t * p.2 + √(1 - t) * w) ∂ν.prod (gaussianReal 0 1) ∂gaussianReal 0 1 =
      ∫ z, ∫ y, H y z ∂ν ∂gaussianReal 0 1 := by
  have h1 := map_mul_add_mul_prod_gaussianReal (a := √t) (b := √(1 - t)) (c := 1)
    (by rw [sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]; ring)
  have h2 : Measurable fun z => ∫ y, H y z ∂ν := (hH.comp measurable_swap).integral_prod_right'
  have h3 := integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (φ := fun z : ℝ × ℝ => √t * z.1 + √(1 - t) * z.2) (by fun_prop) h2.aestronglyMeasurable
  have h4 : Integrable (fun z : ℝ × ℝ => ∫ y, H y (√t * z.1 + √(1 - t) * z.2) ∂ν)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (h2.comp (f := fun z : ℝ × ℝ => √t * z.1 + √(1 - t) * z.2)
      (by fun_prop)).aestronglyMeasurable (∫ y, B y ∂ν) (.of_forall fun z =>
        norm_integral_le_of_norm_le hB (.of_forall fun y => hb _ _))
  have h5 : Integrable (fun q : ℝ × Y × ℝ => H q.2.1 (√t * q.2.2 + √(1 - t) * q.1))
      ((gaussianReal 0 1).prod (ν.prod (gaussianReal 0 1))) :=
    ((hB.comp_fst (gaussianReal 0 1)).comp_snd (gaussianReal 0 1)).mono'
      (hH.comp (f := fun q : ℝ × Y × ℝ => (q.2.1, √t * q.2.2 + √(1 - t) * q.1))
        (by fun_prop)).aestronglyMeasurable (.of_forall fun q => hb _ _)
  simp only [h1, one_mul, Measure.map_id'] at h3
  rw [h3, integral_prod_symm _ h4]
  exact integral_congr_ae (h5.prod_right_ae.mono fun w hw => integral_prod_symm _ hw)

end ProbabilityTheory

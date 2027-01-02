/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapNotation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RademacherScalarChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelFreeEntropy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOptimalOverlap
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The constant path at the optimal overlap with the teacher

Let the energy of the Ising perceptron with a teacher be the logarithm of the probability density of
the labels. The variational value at the overlap `s` with the teacher is an infimum over monotone
paths (`teacherParisiValue`). This file computes the functional at the constant path `s`, for every
`s ∈ [0, 1)`: it is the replica-symmetric potential of the generalized linear model at `s`.

So the variational value at `s` is at most this potential. The supremum over `s` of both is the
replica-symmetric free entropy, and this has two consequences. Every overlap `s ∈ [0, 1)` at which
the variational value reaches its supremum is an optimal overlap of the generalized linear model. At
the unique optimal overlap the constant path is a minimizer.

## Main results

* `SpinGlasses.integral_monotonePathRecursion_const_log_density_eq`: the energy of the constant path
  is the free entropy of the output channel.
* `SpinGlasses.mul_integral_add_stepPathConjugate_const_eq`: the functional at the constant path is
  the replica-symmetric potential.
* `SpinGlasses.teacherParisiValue_log_density_le`: the upper bound at every overlap.
* `SpinGlasses.isOptimalGLMOverlap_of_glmRSFreeEntropy_le_teacherParisiValue`: a maximizer is an
  optimal overlap.
* `SpinGlasses.coe_teacherParisiValue_eq_const_path`: the constant path is a minimizer.

## References

* No source found for these statements. Replica symmetry for a student who knows the channel is
  expected in physics, see L. Zdeborová and F. Krzakala, *Statistical physics of inference:
  thresholds and algorithms*, Advances in Physics (2016), arXiv:1511.02476.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Function (uncurry)
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {η : Measure Θ} {ν : Measure Y}
  {p : Y → ℝ → ℝ} {g : Θ → ℝ → Y} {D m K : Y → ℝ} {C α q r : ℝ}

/-- The recursion of the logarithm of a positive function `ρ` at the constant path `q`, if the
overlap with the teacher is `q` and the field of the teacher is `z`. -/
private theorem monotonePathRecursion_const_log_eq {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hρ0 : ∀ s, 0 < ρ s) (hC : ∀ s, |Real.log (ρ s)| ≤ C) (hq : q ∈ Ico (0 : ℝ) 1) (z : ℝ) :
    monotonePathRecursion (fun y => Real.log (ρ (q * z + √(1 - q ^ 2) * y))) 1
        (fun _ => max ((q - q ^ 2) / (1 - q ^ 2)) 0) =
      ∫ x, Real.log (∫ w, ρ (√q * (√q * z + √(1 - q) * x) + √(1 - q) * w)
        ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  set c := (q - q ^ 2) / (1 - q ^ 2) with hc
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
  have hc0 : 0 ≤ c := div_nonneg (by nlinarith [hq.1, hq.2]) hq2.le
  have hc1 : 1 - c = (1 - q) / (1 - q ^ 2) := by rw [hc]; field_simp; ring
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc0, by
    have : 0 ≤ 1 - c := hc1 ▸ div_nonneg (by linarith [hq.2]) hq2.le
    linarith⟩
  have e1 : √(1 - q ^ 2) * √c = √q * √(1 - q) := by
    rw [← Real.sqrt_mul hq2.le, ← Real.sqrt_mul hq.1, hc, mul_div_cancel₀ _ hq2.ne']
    congr 1; ring
  have e2 : √(1 - q ^ 2) * √(1 - c) = √(1 - q) := by
    rw [← Real.sqrt_mul hq2.le, hc1, mul_div_cancel₀ _ hq2.ne']
  have e3 (x w : ℝ) : q * z + √(1 - q ^ 2) * (√c * x + √(1 - c) * w) =
      √q * (√q * z + √(1 - q) * x) + √(1 - q) * w := by
    linear_combination x * e1 + w * e2 - z * Real.mul_self_sqrt hq.1
  rw [max_eq_left hc0, monotonePathRecursion_const_of_abs_le
    (f := fun y => Real.log (ρ (q * z + √(1 - q ^ 2) * y)))
    (hρ.log.comp (f := fun y => q * z + √(1 - q ^ 2) * y) (by fun_prop)) (fun _ => hC _) hcI]
  simp only [e3, Real.exp_log (hρ0 _)]

/-- **The energy of the constant path** `q` at the overlap `q` with the teacher is the free
entropy of the output channel. The labels `g θ z` have the density `p` with respect to `ν`. -/
theorem integral_monotonePathRecursion_const_log_density_eq [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s))
    (hq : q ∈ Ico (0 : ℝ) 1) :
    ∫ θ, monotonePathRecursion (atOverlap[fun θ z y => Real.log (p (g θ z) y), q] θ) 1
      (fun _ => max ((q - q ^ 2) / (1 - q ^ 2)) 0) ∂η.prod (gaussianReal 0 1) =
      outputFreeEntropy ν p 1 q := by
  obtain ⟨L, hL⟩ : ∃ L : Y → ℝ → ℝ, ∀ y z, ∫ x, Real.log (∫ w,
      p y (√q * (√q * z + √(1 - q) * x) + √(1 - q) * w) ∂gaussianReal 0 1) ∂gaussianReal 0 1 =
        L y z := ⟨_, fun _ _ => rfl⟩
  have h1 (θ : Θ × ℝ) : monotonePathRecursion
      (atOverlap[fun θ z y => Real.log (p (g θ z) y), q] θ) 1
        (fun _ => max ((q - q ^ 2) / (1 - q ^ 2)) 0) = L (g θ.1 θ.2) θ.2 :=
    (monotonePathRecursion_const_log_eq (hpm.of_uncurry_left (x := g θ.1 θ.2)) (hp0 _) (hC _) hq
      θ.2).trans (hL _ _)
  have hLm : Measurable (uncurry L) := by
    have h : Measurable fun u : ((Y × ℝ) × ℝ) × ℝ =>
        p u.1.1.1 (√q * (√q * u.1.1.2 + √(1 - q) * u.1.2) + √(1 - q) * u.2) :=
      hpm.comp (f := fun u : ((Y × ℝ) × ℝ) × ℝ =>
        (u.1.1.1, √q * (√q * u.1.1.2 + √(1 - q) * u.1.2) + √(1 - q) * u.2)) (by fun_prop)
    exact (funext fun x => (hL x.1 x.2).symm : uncurry L = _) ▸
      ((h.integral_prod_right' (ν := gaussianReal 0 1)).log).integral_prod_right'
        (ν := gaussianReal 0 1)
  have hLb (y : Y) (z : ℝ) : |L y z| ≤ C := by
    rw [← hL]
    have h0 (F : ℝ → ℝ) (hF : ∀ x, |F x| ≤ C) : |∫ x, F x ∂gaussianReal 0 1| ≤ C := by
      simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := F) (C := C)
        (.of_forall hF)
    refine h0 _ fun x => ?_
    have h := abs_log_integral_exp_le_of_ae_abs_le (μ := gaussianReal 0 1)
      (f := fun w => Real.log (p y (√q * (√q * z + √(1 - q) * x) + √(1 - q) * w)))
      (((hpm.of_uncurry_left (x := y)).comp (by fun_prop)).log).aemeasurable
      (.of_forall fun w => hC _ _)
    simpa only [Real.exp_log (hp0 _ _)] using h
  have hGm : Measurable fun θ : Θ × ℝ => L (g θ.1 θ.2) θ.2 := hLm.comp (hg.prodMk measurable_snd)
  simp only [h1]
  rw [integral_prod_symm _ (.of_bound hGm.aestronglyMeasurable C (.of_forall fun _ => hLb _ _)),
    ← integral_integral_mul_log_integral_eq_outputFreeEntropy hpm hp0 hC ⟨hq.1, hq.2.le⟩]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h2 := integral_map (μ := η) (φ := (g · z)) (hg.comp measurable_prodMk_right).aemeasurable
    (f := fun y => L y z) (hLm.comp measurable_prodMk_right).aestronglyMeasurable
  have h3 := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := ν) (ρ := fun y => p y z)
    (hpm.comp measurable_prodMk_right).aemeasurable (.of_forall fun y => (hp0 y z).le)
    (fun y => L y z)
  rw [hgp, h3] at h2
  simpa only [hL, smul_eq_mul] using h2.symm

/-- **The value of the constant path** `q` at the overlap `q` with the teacher is the
replica-symmetric potential. -/
theorem mul_integral_add_stepPathConjugate_const_eq [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hr : 0 ≤ r)
    (hq : scalarChannelOverlap rademacherMeasure r = q) (hq1 : q < 1) (α : ℝ) :
    ((α * ∫ θ, monotonePathRecursion (atOverlap[fun θ z y => Real.log (p (g θ z) y), q] θ) 1
      (fun _ => max ((q - q ^ 2) / (1 - q ^ 2)) 0) ∂η.prod (gaussianReal 0 1) : ℝ) : EReal) +
        stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h q) (fun _ => q) =
      ((α * outputFreeEntropy ν p 1 q + scalarChannelFreeEntropy rademacherMeasure r -
        1 / 2 * r * q : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := scalarChannelOverlap_rademacher_eq_integral_tanh hr
  rw [hq] at h1 h2
  rw [integral_monotonePathRecursion_const_log_density_eq hpm hp0 hC hg hgp
    ⟨hq ▸ scalarChannelOverlap_nonneg _ r, hq1⟩,
    stepPathConjugate_magnetizationFieldFunctional_const hr h1 h2, ← EReal.coe_add,
    scalarChannelFreeEntropy_rademacher_eq hr]
  congr 1
  ring

/-- **The replica-symmetric upper bound at every overlap** `q ∈ [0, 1)` with the teacher. Here `r`
is the signal-to-noise ratio at which the scalar channel with random signs has the overlap `q`. -/
theorem teacherParisiValue_log_density_le [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hr : 0 ≤ r)
    (hq : scalarChannelOverlap rademacherMeasure r = q) (hq1 : q < 1) (α : ℝ) :
    teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α q ≤
      α * outputFreeEntropy ν p 1 q + scalarChannelFreeEntropy rademacherMeasure r -
        1 / 2 * r * q := by
  have hq0 : 0 ≤ q := hq ▸ scalarChannelOverlap_nonneg _ r
  have hfm : Measurable fun x : Θ × ℝ × ℝ => Real.log (p (g x.1 x.2.1) x.2.2) :=
    (hpm.comp (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log
  rw [← EReal.coe_le_coe_iff,
    ← mul_integral_add_stepPathConjugate_const_eq hpm hp0 hC hg hgp hr hq hq1 α,
    (coe_teacherParisiValue_and_mem_Icc (ν := η) (α := α) (C := C.toNNReal) hfm
      (fun _ _ _ => (hC _ _).trans (Real.le_coe_toNNReal C)) ⟨by linarith, hq1⟩).1]
  exact iInf₂_le (fun _ => q) (.const ⟨hq0, hq1.le⟩)

/-- **A maximizer is an optimal overlap.** If the variational value at an overlap `q ∈ [0, 1)` with
the teacher is at least the replica-symmetric free entropy, then `q` is an optimal overlap of the
generalized linear model. So if the optimal overlap is unique, there is at most one maximizer in
`[0, 1)`. -/
theorem isOptimalGLMOverlap_of_glmRSFreeEntropy_le_teacherParisiValue [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hp : IsRegularOutputChannel ν p D m K)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 ≤ α)
    (hq : q ∈ Ico (0 : ℝ) 1) (h : glmRSFreeEntropy rademacherMeasure ν p α ≤
      teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α q) :
    IsOptimalGLMOverlap rademacherMeasure ν p α 0 q := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2
  have hm : ∫ x, x ^ 2 ∂rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  obtain ⟨r, hr, hrq⟩ := exists_scalarChannelOverlap_rademacher_eq hq
  have h1 := teacherParisiValue_log_density_le hp.measurable_density hp.density_pos hC hg hgp hr hrq
    hq.2 α
  refine ⟨r, hr, by rw [zero_add, hrq], ?_⟩
  simp only [glmSideRSFreeEntropy_zero, hm, zero_add]
  refine le_antisymm (h.trans h1) ?_
  rw [← EReal.coe_le_coe_iff, hp.coe_glmRSFreeEntropy_eq_iSup_iInf h2 hα, hm]
  refine le_iSup_of_le ⟨q, hq.1, hq.2.le⟩ (le_iInf fun r' => EReal.coe_le_coe_iff.2 ?_)
  have h3 := scalarChannelFreeEntropy_add_mul_sub_le h2 hr r'.property
  rw [hrq] at h3
  simp only
  linarith

/-- **The constant path is a minimizer.** Let `q < 1` be the only optimal overlap of the generalized
linear model, and let the channel be informative. Then the infimum over the paths at the overlap `q`
with the teacher is attained at the constant path `q`. -/
theorem coe_teacherParisiValue_eq_const_path [IsProbabilityMeasure η] [IsFiniteMeasure ν]
    (hp : IsRegularOutputChannel ν p D m K) (hC : ∀ y s, |Real.log (p y s)| ≤ C)
    (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 < α)
    (hq : ∀ r, IsOptimalGLMOverlap rademacherMeasure ν p α 0 r → r = q) (hq1 : q < 1)
    {s₁ s₂ : ℝ} (hs : ¬ (fun y => p y s₁) =ᵐ[ν] fun y => p y s₂) :
    (teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α q : EReal) =
      ((α * ∫ θ, monotonePathRecursion (atOverlap[fun θ z y => Real.log (p (g θ z) y), q] θ) 1
        (fun _ => max ((q - q ^ 2) / (1 - q ^ 2)) 0) ∂η.prod (gaussianReal 0 1) : ℝ) : EReal) +
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h q) fun _ => q := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2
  have hm : ∫ x, x ^ 2 ∂rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  obtain ⟨q', hq'⟩ := hp.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  obtain rfl := hq q' hq'
  obtain ⟨r, hr, hqr, h⟩ := hq'
  rw [zero_add] at hqr
  rw [glmSideRSFreeEntropy_zero, hm, zero_add] at h
  rw [mul_integral_add_stepPathConjugate_const_eq hp.measurable_density hp.density_pos hC hg hgp hr
    hqr.symm hq1, teacherParisiValue_log_density_eq_glmRSFreeEntropy hp hC hg hgp hα hq hq1 hs, h]

end SpinGlasses

/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
public import LeanMachineLearning.ForMathlib.Probability.Kernel.PartialGarbling
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Bayes.PartialGarblingIndependentDesign
import LeanMachineLearning.ForMathlib.Probability.Bayes.SignObservation
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weak random signs among the observations of a generalized linear model

Consider a generalized linear model with one observation more than the elements of `κ`. Every
observation `y` is kept with probability `1 - ε`. With probability `ε` it is replaced by a random
sign with the density `1 + δ u h y`, or in a reference model by a fair sign. The free entropies of
the two models differ by at most `ε (|κ| + 1)` times the information of one such sign, and this is
`δ ^ 2 / 2` times the mean square of the prediction of `h y` for a new observation `y`, up to an
error of the order `δ ^ 4`. So limits of free entropies give a lower bound for the mean square of
the optimal prediction.

## Main results

* `ProbabilityTheory.glmPredictionSecondMoment`: the mean square of the optimal prediction.
* `ProbabilityTheory.IsRegularOutputChannel.glmFreeEntropy_sign_sub_le`: the bound.

## References

No source found for this form. The use of a small number of additional observations is from
J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
Section 5.1.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y κ ι : Type*} [MeasurableSpace Y] [Fintype κ] [Fintype ι]

variable (κ ι) in
/-- The mean square of the optimal prediction of `k (φ · x / √n)`, for a new row `φ` of the design
and the signal `x`, from the observations of a generalized linear model with standard Gaussian
design. The prediction is the posterior mean. -/
noncomputable def glmPredictionSecondMoment (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ)
    (k : ℝ → ℝ) : ℝ :=
  ∫ z : (ι → ℝ) × (κ → ι → ℝ), ∫ y, glmLikelihood μ f (.of z.2) y *
    ((∫ x, k ((√(Fintype.card ι))⁻¹ * ∑ i, z.1 i * x i) *
      ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i) ∂Measure.pi fun _ : ι => μ) /
        glmLikelihood μ f (.of z.2) y) ^ 2 ∂(Measure.pi fun _ : κ => ν)
    ∂(Measure.pi fun _ => gaussianReal 0 1).prod
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)

variable (κ ι) in
theorem glmPredictionSecondMoment_def (μ : Measure ℝ) (ν : Measure Y) (f : Y → ℝ → ℝ)
    (k : ℝ → ℝ) :
    glmPredictionSecondMoment κ ι μ ν f k =
      ∫ z : (ι → ℝ) × (κ → ι → ℝ), ∫ y, glmLikelihood μ f (.of z.2) y *
        ((∫ x, k ((√(Fintype.card ι))⁻¹ * ∑ i, z.1 i * x i) *
          ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i) ∂Measure.pi fun _ : ι => μ) /
            glmLikelihood μ f (.of z.2) y) ^ 2 ∂(Measure.pi fun _ : κ => ν)
        ∂(Measure.pi fun _ => gaussianReal 0 1).prod
          (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  rfl

/-- The free entropy of a generalized linear model as an average over the design. -/
theorem glmFreeEntropy_eq_integral_evidenceEntropy (μ : Measure ℝ) (ν : Measure Y)
    (f : Y → ℝ → ℝ) :
    glmFreeEntropy κ ι μ ν f = ∫ Φ : κ → ι → ℝ, evidenceEntropy (Measure.pi fun _ : κ => ν)
      (Measure.pi fun _ : ι => μ)
      (fun y x => ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ j i * x i))
      ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1 := by
  simp only [glmFreeEntropy_def, evidenceEntropy_def, glmLikelihood_def, Matrix.of_apply]

namespace IsRegularOutputChannel

variable {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ} {h : Y → ℝ}

/-- The mean output `∫ h y f y s dν(y)` of a regular channel is a measurable function of the
input. -/
theorem measurable_integral_mul_density [SFinite ν] (hf : IsRegularOutputChannel ν f C m M)
    (hh : Measurable h) : Measurable fun s => ∫ y, h y * f y s ∂ν :=
  ((hh.comp measurable_snd).mul (hf.measurable_density.comp measurable_swap)).integral_prod_right'

/-- The mean output of a channel is between `-1` and `1` if the function `h` is. -/
theorem abs_integral_mul_density_le (hf : IsRegularOutputChannel ν f C m M)
    (hh1 : ∀ y, |h y| ≤ 1) (s : ℝ) : |∫ y, h y * f y s ∂ν| ≤ 1 := by
  rw [← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf.integrable_density s) (.of_forall fun y => ?_)).trans_eq
    (hf.integral_eq_one s)
  rw [norm_mul, norm_of_nonneg (hf.density_pos y s).le]
  exact mul_le_of_le_one_left (hf.density_pos y s).le (hh1 y)

/-- The mean of `1 + c h y` over the output of a channel. -/
theorem integral_one_add_mul_density (hf : IsRegularOutputChannel ν f C m M) (hh : Measurable h)
    (hh1 : ∀ y, |h y| ≤ 1) (c s : ℝ) :
    ∫ y, (1 + c * h y) * f y s ∂ν = 1 + c * ∫ y, h y * f y s ∂ν := by
  have hi : Integrable (fun y => h y * f y s) ν :=
    (hf.integrable_density s).bdd_mul (c := 1) hh.aestronglyMeasurable (.of_forall hh1)
  simp only [add_mul, one_mul, mul_assoc]
  rw [integral_add (hf.integrable_density s) (hi.const_mul c), hf.integral_eq_one,
    integral_const_mul]

/-- **The prediction of a weak sign bounds a difference of two free entropies.** In a generalized
linear model with one observation more than the elements of `κ`, every observation `y` is replaced
with probability `ε` by a sign `u` with the density `1 + δ u h y`, or in the reference model by a
fair sign. The function `h` has values in `[-1, 1]`, and `|δ| ≤ 1 / 2`. -/
theorem glmFreeEntropy_sign_sub_le [SigmaFinite ν] (hf : IsRegularOutputChannel ν f C m M)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) {δ ε : ℝ}
    (hδ : |δ| ≤ 1 / 2) (hε : ε ∈ Ioo 0 1) :
    glmFreeEntropy (Option κ) ι μ (ν.map Sum.inl + (uniformOn (univ : Set ℤˣ)).map Sum.inr)
        (fun z s => partialGarblingDensity ν ε (fun (u : ℤˣ) y => 1 + δ * ((u : ℤ) : ℝ) * h y)
          (fun y => f y s) z) -
      glmFreeEntropy (Option κ) ι μ (ν.map Sum.inl + (uniformOn (univ : Set ℤˣ)).map Sum.inr)
        (fun z s => partialGarblingDensity ν ε (fun (_ : ℤˣ) _ => 1) (fun y => f y s) z) ≤
      ε * ((Fintype.card κ + 1) * (δ ^ 2 / 2 *
        glmPredictionSecondMoment κ ι μ ν f (fun s => ∫ y, h y * f y s ∂ν) + 3 * δ ^ 4)) := by
  have hu : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ) := .of_discrete
  have hs : Measurable fun z : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ i, z.1 i * z.2 i := by
    fun_prop
  have hfm := hf.measurable_density
  have hg (u : ℤˣ) (y : Y) : |δ * ((u : ℤ) : ℝ) * h y| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg δ) (hh1 y)).trans hδ
  have hi : Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν :=
    (hf.integrable_upper.add hf.integrable_mul_log).congr (.of_forall fun y => by
      simp only [Pi.add_apply]
      ring)
  simp only [glmFreeEntropy_eq_integral_evidenceEntropy]
  refine (integral_evidenceEntropy_option_sub_le (J := κ) (ν := ν) (a := 1 / 2) (b := 3 / 2)
    (P := Measure.pi fun _ : ι => gaussianReal 0 1) (μ := Measure.pi fun _ : ι => μ)
    (ρ := uniformOn (univ : Set ℤˣ)) (m := m) (M := M)
    (p := fun φ y x => f y ((√(Fintype.card ι))⁻¹ * ∑ i, φ i * x i))
    (g := fun u y => 1 + δ * ((u : ℤ) : ℝ) * h y)
    (hfm.comp (measurable_fst.prodMk (hs.comp measurable_snd))) hf.measurable_lower
    hf.measurable_upper hf.lower_pos (fun _ y _ => hf.mem_Icc y _) (fun _ _ => hf.integral_eq_one _)
    hi hε (by norm_num)
    (((hu.comp measurable_fst).const_mul δ).mul (hh.comp measurable_snd) |>.const_add 1)
    (fun u y => ?_) fun y => ?_).trans ?_
  · have h1 := abs_le.1 (hg u y)
    constructor <;> linarith [h1.1, h1.2]
  · rw [integral_units_uniformOn_eq]
    simp only [smul_eq_mul, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
    ring
  simp only [hf.integral_one_add_mul_density hh hh1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hε.1.le
  refine (integral_observationInformation_sign_le
    (A := fun (z : (ι → ℝ) × (κ → ι → ℝ)) (y : κ → Y) (x : ι → ℝ) =>
      ∏ j, f (y j) ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i))
    (k := fun z x => ∫ y, h y * f y ((√(Fintype.card ι))⁻¹ * ∑ i, z.1 i * x i) ∂ν)
    (Finset.measurable_fun_prod _ fun j _ => hfm.comp
      (f := fun w : (((ι → ℝ) × (κ → ι → ℝ)) × (κ → Y)) × (ι → ℝ) =>
        (w.1.2 j, (√(Fintype.card ι))⁻¹ * ∑ i, w.1.1.2 j i * w.2 i)) (by fun_prop))
    (fun _ y _ => Finset.prod_nonneg fun j _ => (hf.density_pos _ _).le) (fun z x => ?_)
    ((hf.measurable_integral_mul_density hh).comp (hs.comp
      (measurable_fst.fst.prodMk measurable_snd))) (fun _ _ => hf.abs_integral_mul_density_le hh1 _)
    hδ).trans_eq ?_
  · rw [integral_fintype_prod_eq_prod
      fun j y => f y ((√(Fintype.card ι))⁻¹ * ∑ i, z.2 j i * x i)]
    simp [hf.integral_eq_one]
  · simp only [glmPredictionSecondMoment_def, glmLikelihood_def, Matrix.of_apply]

end IsRegularOutputChannel

end ProbabilityTheory

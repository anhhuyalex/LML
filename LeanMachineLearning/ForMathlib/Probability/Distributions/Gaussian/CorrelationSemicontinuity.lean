/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelationComparison
import LeanMachineLearning.ForMathlib.Topology.Baire.LocallyUniformLimit
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Semicontinuity in the correlation of a standard Gaussian pair

Let `z` and `y` be independent standard Gaussian variables and let `θ` be independent of them. The
mean of `h θ z (s z + √(1 - s ^ 2) y)` depends on the correlation `s`. For a measurable `h ≥ 0` the
mean is a lower semicontinuous function of `s ∈ (-1, 1)`, although `h` need not be semicontinuous:
the density of the pair is continuous in `s`, and Fatou's lemma applies.

It follows that errors which tend to `0` for every correlation are uniformly small near most
correlations, by Baire's theorem.

## Main results

* `ProbabilityTheory.lintegral_correlated_gaussian_eq`: the mean as an integral with the density.
* `ProbabilityTheory.lowerSemicontinuous_lintegral_correlated_gaussian`: the semicontinuity.
* `ProbabilityTheory.eventually_residual_tendsto_lintegral_correlated_gaussian`: means that tend to
  `0` for every correlation in `(-1, 1)` tend to `0` uniformly near most correlations.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {h : (Θ × ℝ) × ℝ → ℝ≥0∞}

/-- **The mean over a standard Gaussian pair** with the correlation `s ∈ (-1, 1)`, written with the
density of the second variable given the first. -/
theorem lintegral_correlated_gaussian_eq (hh : Measurable h) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∫⁻ p, h (p.1, s * p.1.2 + √(1 - s ^ 2) * p.2)
        ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) =
      ∫⁻ p, gaussianPDF (s * p.1.2) (1 - s ^ 2).toNNReal p.2 * h p
        ∂(ν.prod (gaussianReal 0 1)).prod volume := by
  have hs0 : 0 < 1 - s ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs))
  have hd : Measurable fun p : (Θ × ℝ) × ℝ =>
      gaussianPDF (s * p.1.2) (1 - s ^ 2).toNNReal p.2 * h p := by
    refine .mul ?_ hh
    simp only [gaussianPDF, gaussianPDFReal]
    fun_prop
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ hd.aemeasurable]
  refine lintegral_congr fun q => ?_
  dsimp only
  have hhq : Measurable fun w => h (q, w) := by fun_prop
  rw [← lintegral_map (f := fun w => h (q, w)) hhq (by fun_prop), gaussianReal_map_correlated,
    gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 hs0).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hhq]
  rfl

/-- **The mean over a standard Gaussian pair is lower semicontinuous in the correlation**
`s ∈ (-1, 1)`, for every measurable `h ≥ 0`. -/
theorem lowerSemicontinuous_lintegral_correlated_gaussian (hh : Measurable h) :
    LowerSemicontinuous fun s : Ioo (-1 : ℝ) 1 =>
      ∫⁻ p, h (p.1, s * p.1.2 + √(1 - (s : ℝ) ^ 2) * p.2)
        ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) := by
  simp only [fun s : Ioo (-1 : ℝ) 1 => lintegral_correlated_gaussian_eq (ν := ν) hh s.property]
  intro s
  have hvar : ∀ s : Ioo (-1 : ℝ) 1, 0 < 1 - (s : ℝ) ^ 2 := fun s =>
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 s.property))
  refine TauCeti.lowerSemicontinuousAt_lintegral (fun s => ?_) (ae_of_all _ fun p => ?_)
  · refine Measurable.aemeasurable (.mul ?_ hh)
    simp only [gaussianPDF, gaussianPDFReal]
    fun_prop
  · refine ContinuousAt.lowerSemicontinuousAt (ENNReal.Tendsto.mul_const ?_
      (.inl (gaussianPDF_pos _ (Real.toNNReal_pos.2 (hvar s)).ne' _).ne'))
    simp only [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (hvar _).le]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : √(2 * Real.pi * (1 - (s : ℝ) ^ 2)) ≠ 0 := by have := hvar s; positivity
    have h2 : 2 * (1 - (s : ℝ) ^ 2) ≠ 0 := by have := hvar s; positivity
    exact ContinuousAt.mul (.inv₀ (by fun_prop) h1) (.rexp (.div (by fun_prop) (by fun_prop) h2))

/-- **Errors that vanish for every correlation vanish uniformly near most correlations.** Let
`h n ≥ 0` be measurable. If the mean of `h n` over the standard Gaussian pair with the correlation
`s` tends to `0` for every `s ∈ (-1, 1)`, then for all `s` in a residual set the mean for the
correlation `r` tends to `0` as `n → ∞` and `r → s` together. -/
theorem eventually_residual_tendsto_lintegral_correlated_gaussian {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] [Countable ι] {h : ι → (Θ × ℝ) × ℝ → ℝ≥0∞}
    (hh : ∀ n, Measurable (h n))
    (h0 : ∀ s ∈ Ioo (-1 : ℝ) 1, Tendsto (fun n =>
      ∫⁻ p, h n (p.1, s * p.1.2 + √(1 - s ^ 2) * p.2)
        ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) atTop (𝓝 0)) :
    ∀ᶠ s in residual (Ioo (-1 : ℝ) 1), Tendsto (fun x : ι × Ioo (-1 : ℝ) 1 =>
      ∫⁻ p, h x.1 (p.1, x.2 * p.1.2 + √(1 - (x.2 : ℝ) ^ 2) * p.2)
        ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
  have : BaireSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.baireSpace
  exact eventually_residual_tendsto_uncurry_nhds_zero
    (fun n => lowerSemicontinuous_lintegral_correlated_gaussian (hh n)) fun s => h0 s s.property

end ProbabilityTheory

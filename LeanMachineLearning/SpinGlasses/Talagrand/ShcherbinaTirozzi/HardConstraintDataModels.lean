/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianOrthogonal

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.UnitVectorOrthogonal
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintRandomOverlaps
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.WithDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Interpolators for a Gaussian mixture and for a logistic model

The data are independent pairs of a vector `X` of a Euclidean space `E` of dimension `N + 1` and a
label `y = ± 1`. A point `u` of the unit sphere with `y_k ⟪X_k, u⟫ ≥ κ` for all `k` is an
interpolator with margin `κ`. So the rows of the constraints are `y_k X_k`. Let `e` be the unit
vector of the signal.

* **Gaussian mixture.** `X = m y e + Z`, where `Z` is a standard Gaussian vector and `y` is an
  independent label with any law on `{-1, 1}`. The row has the law of `S e + G`, where `S` is
  Gaussian with mean `m` and variance one, and `G` is an independent standard Gaussian vector in the
  orthogonal complement of `e`.
* **Label with a link function.** `X` is a standard Gaussian vector, and given `X` the label is `y`
  with probability `h (y ⟪e, X⟫)`, where `h t + h (-t) = 1`. The row has the law of `S e + G`, where
  `S` has the density `2 h` with respect to the standard Gaussian law. In the logistic model `h` is
  the sigmoid function of `m t`.

In both cases `S²` has an exponential moment. So the large deviation principle for the overlap
`⟪e, u⟫` of a uniform random interpolator `u` holds with exponentially small error probability.

## Main results

* `SpinGlasses.map_smul_gaussianMixture_eq`, `SpinGlasses.map_smul_linkModel_eq`: the laws of the
  rows.
* `SpinGlasses.gaussianMixture_measure_interpolators`,
  `SpinGlasses.gaussianMixture_overlap_largeDeviation`: the Gaussian mixture.
* `SpinGlasses.logistic_measure_interpolators`, `SpinGlasses.logistic_overlap_largeDeviation`: the
  logistic model.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace SpinGlasses

/-! ### The laws of the rows -/

section Rows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {e : E}

/-- **The rows of the Gaussian mixture.** The label `y` has a law on `{-1, 1}` and the vector is
`y m e + Z` with an independent standard Gaussian vector `Z`. -/
theorem map_smul_gaussianMixture_eq (he : ‖e‖ = 1) (m : ℝ) {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : ∀ᵐ y ∂β, y = 1 ∨ y = -1) :
    (β.prod (stdGaussian E)).map (fun p => p.1 • ((p.1 * m) • e + p.2)) =
      ((gaussianReal m 1).prod (stdGaussian (ℝ ∙ e)ᗮ)).map fun p => p.1 • e + (p.2 : E) := by
  have h1 : (β.prod (stdGaussian E)).map (fun p => p.1 • ((p.1 * m) • e + p.2)) =
      (stdGaussian E).map fun z => m • e + z := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × E =>
        p.1 • ((p.1 * m) • e + p.2)) hs)]
    have h2 : ∀ᵐ y ∂β, stdGaussian E (Prod.mk y ⁻¹'
        ((fun p : ℝ × E => p.1 • ((p.1 * m) • e + p.2)) ⁻¹' s)) =
          stdGaussian E ((fun z => m • e + z) ⁻¹' s) := by
      filter_upwards [hβ] with y hy
      rcases hy with rfl | rfl
      · simp [preimage]
      · conv_rhs => rw [← Measure.map_neg_eq_self (stdGaussian E)]
        rw [Measure.map_apply (by fun_prop) ((by fun_prop : Measurable fun z : E => m • e + z) hs)]
        simp [preimage, smul_add]
    rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]
  have h3 : gaussianReal m 1 = (gaussianReal 0 1).map (m + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [h1, stdGaussian_eq_map_prod_orthogonal he, Measure.map_map (by fun_prop) (by fun_prop), h3]
  conv_rhs => rw [← Measure.map_id (μ := stdGaussian (ℝ ∙ e)ᗮ)]
  rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p
  simp [add_smul, add_assoc]

variable {h : ℝ → ℝ≥0∞}

/-- A law with the density `2 h` is a probability measure, if `h t + h (-t) = 1`. -/
theorem isProbabilityMeasure_withDensity_two_mul (hm : Measurable h) (h1 : ∀ t, h t + h (-t) = 1) :
    IsProbabilityMeasure ((gaussianReal 0 1).withDensity fun s => 2 * h s) := by
  refine ⟨?_⟩
  have hneg : ∫⁻ s, h (-s) ∂gaussianReal 0 1 = ∫⁻ s, h s ∂gaussianReal 0 1 := by
    conv_rhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [lintegral_map hm (by fun_prop)]
  have h2 : ∫⁻ s, (h s + h (-s)) ∂gaussianReal 0 1 = 1 := by simp [h1]
  rw [lintegral_add_left hm, hneg, ← two_mul] at h2
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul _ hm, h2]

/-- **The rows of a model with a link function.** The vector `X` is standard Gaussian, and the label
`y = ± 1` has the conditional probability `h (y ⟪e, X⟫)`. -/
theorem map_smul_linkModel_eq (he : ‖e‖ = 1) (hm : Measurable h) :
    (((stdGaussian E).prod (Measure.dirac 1 + Measure.dirac (-1))).withDensity
        fun p : E × ℝ => h (p.2 * ⟪e, p.1⟫)).map (fun p => p.2 • p.1) =
      (((gaussianReal 0 1).withDensity fun s => 2 * h s).prod (stdGaussian (ℝ ∙ e)ᗮ)).map
        fun p => p.1 • e + (p.2 : E) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hd : Measurable fun p : E × ℝ => h (p.2 * ⟪e, p.1⟫) := hm.comp (by fun_prop)
  have hf1 : Measurable fun p : E × ℝ => f (p.2 • p.1) := hf.comp (by fun_prop)
  have hf2 : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ => f (p.1 • e + (p.2 : E)) := hf.comp (by fun_prop)
  have hg1 : Measurable fun p : ℝ × (ℝ ∙ e)ᗮ =>
      h ⟪e, p.1 • e + (p.2 : E)⟫ * f (p.1 • e + (p.2 : E)) := (hm.comp (by fun_prop)).mul hf2
  have hin (p : ℝ × (ℝ ∙ e)ᗮ) : ⟪e, p.1 • e + (p.2 : E)⟫ = p.1 :=
    inner_smul_self_add_coe_orthogonal he p.1 p.2
  have hg : Measurable fun x : E => h ⟪e, x⟫ * f x := (hm.comp (by fun_prop)).mul hf
  have hneg : ∫⁻ x, h (-⟪e, x⟫) * f (-x) ∂stdGaussian E = ∫⁻ x, h ⟪e, x⟫ * f x ∂stdGaussian E := by
    conv_rhs => rw [← Measure.map_neg_eq_self (stdGaussian E)]
    rw [lintegral_map hg (by fun_prop)]
    simp only [inner_neg_right]
  calc _ = ∫⁻ x, (h ⟪e, x⟫ * f x + h (-⟪e, x⟫) * f (-x)) ∂stdGaussian E := by
        rw [lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hd hf1,
          lintegral_prod _ (hd.mul hf1).aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
        simp
    _ = 2 * ∫⁻ x, h ⟪e, x⟫ * f x ∂stdGaussian E := by
        rw [lintegral_add_left hg, hneg, two_mul]
    _ = ∫⁻ p : ℝ × (ℝ ∙ e)ᗮ, 2 * (h ⟪e, p.1 • e + (p.2 : E)⟫ * f (p.1 • e + (p.2 : E)))
          ∂(gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ) := by
        rw [stdGaussian_eq_map_prod_orthogonal he, lintegral_map hg (by fun_prop),
          lintegral_const_mul _ hg1]
    _ = _ := by
        rw [lintegral_map hf (by fun_prop), prod_withDensity_left (hm.const_mul 2),
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf2]
        simp only [hin, Pi.mul_apply, mul_assoc]

end Rows

/-! ### Exponential moments -/

/-- The square of a Gaussian variable has an exponential moment. -/
private theorem integrable_exp_sq_gaussianReal (m : ℝ) :
    Integrable (fun s => Real.exp (1 / 4 * s ^ 2)) (gaussianReal m 1) := by
  have h3 : gaussianReal m 1 = (gaussianReal 0 1).map (m + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [h3, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ((integrable_exp_mul_sq_add_mul_gaussianReal (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (m / 2)).const_mul (Real.exp (m ^ 2 / 4))).congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The square of a variable with the density `2 h`, `h ≤ 1`, has an exponential moment. -/
private theorem integrable_exp_sq_withDensity {h : ℝ → ℝ≥0∞} (h1 : ∀ t, h t ≤ 1) :
    Integrable (fun s => Real.exp (1 / 4 * s ^ 2))
      ((gaussianReal 0 1).withDensity fun s => 2 * h s) := by
  have hle (s : ℝ) : 2 * h s ≤ 2 := (mul_le_mul_right (h1 s) 2).trans_eq (mul_one 2)
  refine ((integrable_exp_sq_gaussianReal 0).smul_measure (c := 2)
    ENNReal.ofNat_ne_top).mono_measure ?_
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ hle)

/-! ### The two models -/

section Models

/-- The rate at the overlap `x`, for the load `α`, the law `ρ` of `S` and the margin `κ`. -/
local notation "rate[" α ", " ρ ", " κ ", " x "]" =>
  thresholdLawHardInf (Measure.map (fun s : ℝ => κ - x * s) (α • ρ)) (1 - x ^ 2)

/-- The law of `S` in the logistic model with the signal strength `m`. -/
local notation "logisticOverlap[" m "]" =>
  Measure.withDensity (gaussianReal 0 1) fun s : ℝ => 2 * ENNReal.ofReal (Real.sigmoid (m * s))

/-- The law of the pair `(X, y)` in the logistic model with the signal strength `m` and the
direction `e`: the vector `X` is standard Gaussian, and the label `y = ± 1` has the conditional
probability `sigmoid (m y ⟪e, X⟫)`. -/
local notation "logisticData[" m ", " e "]" =>
  Measure.withDensity (Measure.prod (stdGaussian _) (Measure.dirac 1 + Measure.dirac (-1)))
    fun p => ENNReal.ofReal (Real.sigmoid (m * (Prod.snd p * inner ℝ e (Prod.fst p))))

/-- The link function of the logistic model is measurable. -/
private theorem measurable_ofReal_sigmoid_mul (m : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (Real.sigmoid (m * t)) :=
  ENNReal.measurable_ofReal.comp (Real.sigmoid_monotone.measurable.comp (measurable_const_mul m))

/-- The two labels have the total probability one. -/
private theorem ofReal_sigmoid_mul_add (m t : ℝ) :
    ENNReal.ofReal (Real.sigmoid (m * t)) + ENNReal.ofReal (Real.sigmoid (m * -t)) = 1 := by
  have h : Real.sigmoid (m * t) + Real.sigmoid (m * -t) = 1 := by
    rw [mul_neg, Real.sigmoid_neg, add_sub_cancel]
  rw [← ENNReal.ofReal_add (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _), h, ENNReal.ofReal_one]

/-- The law of `S` in the logistic model is a probability measure. -/
theorem isProbabilityMeasure_logisticOverlap (m : ℝ) :
    IsProbabilityMeasure (logisticOverlap[m] : Measure ℝ) :=
  isProbabilityMeasure_withDensity_two_mul (measurable_ofReal_sigmoid_mul m)
    (ofReal_sigmoid_mul_add m)

/-- The law of the data of the logistic model is a probability measure. -/
theorem isProbabilityMeasure_logisticData {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
    (he : ‖e‖ = 1) (m : ℝ) : IsProbabilityMeasure (logisticData[m, e] : Measure (E × ℝ)) := by
  have hm := measurable_ofReal_sigmoid_mul m
  have := isProbabilityMeasure_logisticOverlap m
  refine (Measure.isProbabilityMeasure_map_iff (f := fun p : E × ℝ => p.2 • p.1)
    (by fun_prop)).1 ?_
  rw [map_smul_linkModel_eq he hm]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {E : ℕ → Type*} [∀ N, NormedAddCommGroup (E N)] [∀ N, InnerProductSpace ℝ (E N)]
  [∀ N, FiniteDimensional ℝ (E N)] [∀ N, MeasurableSpace (E N)] [∀ N, BorelSpace (E N)]
  {e : ∀ N, E N} {M : ℕ → ℕ} {α : ℝ≥0} {κ : ℝ} {I : Set ℝ}
  (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1)
  (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 α)) (hα : α < 1)
  (hI : I.OrdConnected) (hI' : I.Nontrivial) (hI1 : I ⊆ Icc (-1) 1)

include hE he hM hα hI hI' hI1

/-- **The measure of the interpolators of a Gaussian mixture.** The data are `M N` independent pairs
`(y, Z)` of a label with a law on `{-1, 1}` and a standard Gaussian vector, the feature vector is `X
= y m e + Z`, and `M N / N → α < 1`. Let `I ⊆ [-1, 1]` be an interval with more than one point and
with an overlap `x₀` that has a finite rate. Outside an event of probability `K exp (-N / K)` the
uniform measure of the interpolators with an overlap in `I` is `exp (N (L ± ε))`, where `L` is the
supremum of the rate over `I`. -/
theorem gaussianMixture_measure_interpolators (m : ℝ) {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : ∀ᵐ y ∂β, y = 1 ∨ y = -1) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2
      ∂(gaussianReal m 1).prod (gaussianReal 0 1) < 1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => β.prod (stdGaussian (E N))).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, rate[α, gaussianReal m 1, κ, x]).toReal - ε)) ≤
          (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), (u : E N)⟫) ∧
              ⟪e N, (u : E N)⟫ ∈ I} ∧
        (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), (u : E N)⟫) ∧
              ⟪e N, (u : E N)⟫ ∈ I} ≤
          Real.exp (N * ((⨆ x ∈ I, rate[α, gaussianReal m 1, κ, x]).toReal + ε)))} ≤
      K * Real.exp (-N / K) :=
  exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp
    (Q := fun N => β.prod (stdGaussian (E N))) (r := fun N p => p.1 • ((p.1 * m) • e N + p.2))
    hE he hM hα (by norm_num) (integrable_exp_sq_gaussianReal m) (fun N => by fun_prop)
    (fun N => map_smul_gaussianMixture_eq (he N) m hβ) hI hI' hI1 hx₀ h₀ hε

/-- **The large deviation principle for the overlap of a random interpolator of a Gaussian
mixture**, in the setting of `gaussianMixture_measure_interpolators`. -/
theorem gaussianMixture_overlap_largeDeviation (m : ℝ) {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ : ∀ᵐ y ∂β, y = 1 ∨ y = -1) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2
      ∂(gaussianReal m 1).prod (gaussianReal 0 1) < 1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => β.prod (stdGaussian (E N))).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, rate[α, gaussianReal m 1, κ, x]).toReal -
              (⨆ x ∈ Icc (-1 : ℝ) 1, rate[α, gaussianReal m 1, κ, x]).toReal - ε)) ≤
          ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k,
              κ ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), (u : E N)⟫}]).toReal ∧
        ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k,
              κ ≤ ⟪(ω k).1 • (((ω k).1 * m) • e N + (ω k).2), (u : E N)⟫}]).toReal ≤
          Real.exp (N * ((⨆ x ∈ I, rate[α, gaussianReal m 1, κ, x]).toReal -
              (⨆ x ∈ Icc (-1 : ℝ) 1, rate[α, gaussianReal m 1, κ, x]).toReal + ε)))} ≤
      K * Real.exp (-N / K) :=
  exists_measureReal_not_exp_le_cond_uniformSphereMeasure_le_exp
    (Q := fun N => β.prod (stdGaussian (E N))) (r := fun N p => p.1 • ((p.1 * m) • e N + p.2))
    hE he hM hα (by norm_num) (integrable_exp_sq_gaussianReal m) (fun N => by fun_prop)
    (fun N => map_smul_gaussianMixture_eq (he N) m hβ) hI hI' hI1 hx₀ h₀ hε

/-- **The measure of the interpolators of the logistic model.** The data are `M N` independent pairs
`(X, y)` of a standard Gaussian vector and a label `y = ± 1` with the conditional probability
`sigmoid (m y ⟪e, X⟫)`, and `M N / N → α < 1`. Let `I ⊆ [-1, 1]` be an interval with more than one
point and with an overlap `x₀` that has a finite rate. Outside an event of probability
`K exp (-N / K)` the uniform measure of the interpolators with an overlap in `I` is
`exp (N (L ± ε))`, where `L` is the supremum of the rate over `I`. -/
theorem logistic_measure_interpolators (m : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2
      ∂(logisticOverlap[m]).prod (gaussianReal 0 1) < 1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => logisticData[m, e N]).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, rate[α, logisticOverlap[m], κ, x]).toReal - ε)) ≤
          (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪(ω k).2 • (ω k).1, (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ∧
        (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪(ω k).2 • (ω k).1, (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ≤
          Real.exp (N * ((⨆ x ∈ I, rate[α, logisticOverlap[m], κ, x]).toReal + ε)))} ≤
      K * Real.exp (-N / K) := by
  have hm := measurable_ofReal_sigmoid_mul m
  have h1 := ofReal_sigmoid_mul_add m
  have hρ := isProbabilityMeasure_logisticOverlap m
  have hQ (N : ℕ) := isProbabilityMeasure_logisticData (he N) m
  exact exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp
    (Q := fun N => logisticData[m, e N]) (r := fun N p => p.2 • p.1) hE he hM hα (by norm_num)
    (integrable_exp_sq_withDensity fun t => (h1 t).le.trans' le_self_add) (fun N => by fun_prop)
    (fun N => map_smul_linkModel_eq (he N) hm) hI hI' hI1 hx₀ h₀ hε

/-- **The large deviation principle for the overlap of a random interpolator of the logistic
model**, in the setting of `logistic_measure_interpolators`. -/
theorem logistic_overlap_largeDeviation (m : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2
      ∂(logisticOverlap[m]).prod (gaussianReal 0 1) < 1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => logisticData[m, e N]).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, rate[α, logisticOverlap[m], κ, x]).toReal -
              (⨆ x ∈ Icc (-1 : ℝ) 1, rate[α, logisticOverlap[m], κ, x]).toReal - ε)) ≤
          ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k, κ ≤ ⟪(ω k).2 • (ω k).1, (u : E N)⟫}]).toReal ∧
        ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k, κ ≤ ⟪(ω k).2 • (ω k).1, (u : E N)⟫}]).toReal ≤
          Real.exp (N * ((⨆ x ∈ I, rate[α, logisticOverlap[m], κ, x]).toReal -
              (⨆ x ∈ Icc (-1 : ℝ) 1, rate[α, logisticOverlap[m], κ, x]).toReal + ε)))} ≤
      K * Real.exp (-N / K) := by
  have hm := measurable_ofReal_sigmoid_mul m
  have h1 := ofReal_sigmoid_mul_add m
  have hρ := isProbabilityMeasure_logisticOverlap m
  have hQ (N : ℕ) := isProbabilityMeasure_logisticData (he N) m
  exact exists_measureReal_not_exp_le_cond_uniformSphereMeasure_le_exp
    (Q := fun N => logisticData[m, e N]) (r := fun N p => p.2 • p.1) hE he hM hα (by norm_num)
    (integrable_exp_sq_withDensity fun t => (h1 t).le.trans' le_self_add) (fun N => by fun_prop)
    (fun N => map_smul_linkModel_eq (he N) hm) hI hI' hI1 hx₀ h₀ hε

end Models

end SpinGlasses

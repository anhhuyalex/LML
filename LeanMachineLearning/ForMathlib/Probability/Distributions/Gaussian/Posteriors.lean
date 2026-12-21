/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPoincareRademacher
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Kernel.Posterior

/-!
# Scalar Bayesian posteriors under i.i.d. additive Gaussian noise

This file formalizes Section 7.2.1 of Krzakala--Zdeborová, *Statistical physics of inference*:
given an unknown scalar `x` and a finite family `ι` (`N = Fintype.card ι`) of conditionally i.i.d.
observations `y i ∼ N(x, Δ)` with `Δ > 0`, the joint likelihood factors as a `y`-only prefactor
times `exp (x * (∑ i, y i) / Δ - N * x² / (2 Δ))` (`prod_gaussianPDFReal_eq_mul_exp`).
Applying Tau Ceti's `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul` yields all three posteriors
of Section 7.2.1:

* `posterior_rademacher_gaussianObs`: Rademacher prior `±1` with probability `1/2` gives the
  sigmoid posterior `Real.sigmoid (2 * x * (∑ i, y i) / Δ)` (Eq. (7.7)).
* `posterior_gaussian_gaussianObs`: Gaussian prior `N(m, u)` (`u > 0`) gives the conjugate
  Gaussian posterior `N((u * ∑ y + Δ * m) / (N * u + Δ), u * Δ / (N * u + Δ))` (Eq. (7.9)).
* `posterior_gaussBernoulli_gaussianObs`: Gauss--Bernoulli prior `(1 - ρ) δ₀ + ρ N(0, 1)` gives
  the exact point-mass plus Gaussian mixture posterior (Eq. (7.10), fixing the missing
  `1 / (2 Δ (N + Δ))` factor in the printed first denominator).

## Main results

* `ProbabilityTheory.prod_gaussianPDFReal_eq_mul_exp`
* `ProbabilityTheory.ae_eq_posterior_gaussianObs_of_mul_eq_mul`
* `ProbabilityTheory.posterior_rademacher_gaussianObs`
* `ProbabilityTheory.posterior_gaussian_gaussianObs`
* `ProbabilityTheory.posterior_gaussBernoulli_gaussianObs`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.1,
  Eqs. (7.4)--(7.10).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Factorization of the Gaussian product likelihood -/

section Likelihood

variable {ι : Type*} [Fintype ι]

/-- Product of i.i.d. scalar Gaussian densities `N(x, Δ)` factored into a data-only prefactor
times the sufficient-statistic likelihood `exp (x * (∑ i, y i) / Δ - N * x² / (2 Δ))`. -/
theorem prod_gaussianPDFReal_eq_mul_exp {Δ : ℝ≥0} (hΔ : Δ ≠ 0) (x : ℝ) (y : ι → ℝ) :
    ∏ i : ι, gaussianPDFReal x Δ (y i) =
      ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) *
        exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)) := by
  have hΔ' : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← exp_sum, mul_assoc]
  congr 1
  rw [← exp_add]
  congr 1
  have hsum : ∑ i : ι, -(y i - x) ^ 2 / (2 * (Δ : ℝ)) =
      -(∑ i : ι, y i ^ 2) / (2 * Δ) +
        (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)) := by
    simp only [sub_sq, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  exact hsum

/-- **General posterior criterion for `N` i.i.d. Gaussian observations:** let `κ` be a Markov
kernel with `κ x = Measure.pi fun _ : ι => gaussianReal x Δ` (`Δ ≠ 0`). If a Markov kernel `η`
has density `f y` with respect to the prior `μ` such that
`exp (x * ∑ y / Δ - N * x² / (2 Δ)) = c y * f y x` `μ`-a.e., then `η =ᵐ[κ ∘ₘ μ] κ†μ`. -/
theorem ae_eq_posterior_gaussianObs_of_mul_eq_mul
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Δ : ℝ≥0} (hΔ : Δ ≠ 0)
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {η : Kernel (ι → ℝ) ℝ} [IsMarkovKernel η]
    {f : (ι → ℝ) → ℝ → ℝ≥0∞} {c : (ι → ℝ) → ℝ≥0∞}
    (hf : ∀ y, Measurable (f y))
    (hη : ∀ y, η y = μ.withDensity (f y))
    (heq : ∀ y, ∀ᵐ x ∂μ,
      ENNReal.ofReal (exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ))) =
        c y * f y x) :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  let L : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  have hL_meas : Measurable (Function.uncurry L) := by
    change Measurable fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i))
    fun_prop
  have hκ_dens (x : ℝ) : κ x = volume.withDensity (L x) := by
    rw [hκ x]
    have h1 (i : ι) : gaussianReal x Δ = volume.withDensity (gaussianPDF x Δ) :=
      gaussianReal_of_var_ne_zero x hΔ
    simp_rw [h1]
    have hpi := Measure.pi_withDensity (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun _ : ι => gaussianPDF x Δ) (fun _ => measurable_gaussianPDF x Δ)
    rw [hpi]
    congr 1; ext y
    simp only [L, gaussianPDF_def]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg x Δ (y i)]
  have hμ_dens : μ = μ.withDensity (fun _ => 1) := by simp
  refine ae_eq_posterior_of_mul_eq_mul (ν := μ) (ρ := volume)
    (p := fun _ => 1) (L := L) (f := f) (q := fun y => pre y * c y)
    measurable_const hL_meas hf hμ_dens hκ_dens hη fun y => ?_
  filter_upwards [heq y] with x hx
  simp only [one_mul, L, prod_gaussianPDFReal_eq_mul_exp hΔ x y,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
      exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))), pre, hx, mul_assoc]

end Likelihood

/-! ### Three scalar posteriors (Section 7.2.1) -/

section Posteriors

variable {ι : Type*} [Fintype ι]

/-- **Rademacher posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.7)): for prior `X = ±1` with probability `1/2` (`rademacher` pushed to `ℝ`) and
`y i ∼ N(x, Δ)`, the posterior probability of `x ∈ {±1}` is
`Real.sigmoid (2 * x * (∑ i, y i) / Δ)`. -/
theorem posterior_rademacher_gaussianObs {Δ : ℝ≥0} (hΔ : Δ ≠ 0)
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ) :
    let μ := rademacher.map (fun u : ℤˣ => ((u : ℤ) : ℝ))
    let f : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y x =>
      ENNReal.ofReal (2 * sigmoid (2 * x * (∑ i : ι, y i) / Δ))
    let η : Kernel (ι → ℝ) ℝ :=
      ⟨fun y => μ.withDensity (f y), by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp_rw [withDensity_apply _ hs]
        exact Measurable.lintegral_prod_right' (by fun_prop)⟩
    haveI : IsMarkovKernel η := ⟨fun y => by
      constructor
      simp only [η, Kernel.coe_mk, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        f, μ]
      rw [lintegral_map (by fun_prop) (by fun_prop)]
      rw [rademacher_def, bernoulliMeasure, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
      simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg, smul_eq_mul]
      have hpos (t : ℝ) : 0 ≤ sigmoid t := (sigmoid_pos t).le
      have hsum : sigmoid (2 * (∑ i : ι, y i) / Δ) + sigmoid (-(2 * (∑ i : ι, y i) / Δ)) = 1 :=
        sigmoid_add_sigmoid_neg _
      have heq1 : 2 * (-1 : ℝ) * (∑ i : ι, y i) / Δ = -(2 * (∑ i : ι, y i) / Δ) := by ring
      have heq2 : 2 * (1 : ℝ) * (∑ i : ι, y i) / Δ = 2 * (∑ i : ι, y i) / Δ := by ring
      rw [heq1, heq2, ← ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simp only [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [show (1 / 2 : ℝ) * (2 * sigmoid (2 * (∑ i : ι, y i) / Δ)) +
          (1 / 2 : ℝ) * (2 * sigmoid (-(2 * (∑ i : ι, y i) / Δ))) = 1 by linarith,
        ENNReal.ofReal_one]⟩
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  intro μ f η _
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (by fun_prop : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ)).aemeasurable
  refine ae_eq_posterior_gaussianObs_of_mul_eq_mul hΔ hκ (fun y => by fun_prop) (fun _ => rfl)
    (c := fun y => ENNReal.ofReal
      (exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * cosh ((∑ i : ι, y i) / Δ))) fun y => ?_
  have hae : ∀ᵐ x ∂μ, x = 1 ∨ x = -1 := by
    rw [ae_iff]
    change (rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) {x | ¬(x = 1 ∨ x = -1)} = 0
    rw [Measure.map_apply (by fun_prop) (by measurability)]
    have hempty : (fun u : ℤˣ => ((u : ℤ) : ℝ)) ⁻¹' {x | ¬(x = 1 ∨ x = -1)} = ∅ := by
      ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [hempty, measure_empty]
  filter_upwards [hae] with x hx
  have hx2 : x ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
  have hS : ∀ s : ℝ, exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * cosh ((∑ i : ι, y i) / Δ) *
      (2 * sigmoid (2 * x * (∑ i : ι, y i) / Δ)) =
      exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)) := by
    intro _
    set t := (∑ i : ι, y i) / Δ
    have hc : 2 * cosh t = exp t + exp (-t) := by rw [cosh_eq]; ring
    rcases hx with rfl | rfl
    · rw [hx2, mul_one, show 2 * (1 : ℝ) * (∑ i : ι, y i) / Δ = 2 * t by ring,
        sigmoid_eq_one_div_one_add_exp_neg, show exp (t - (Fintype.card ι : ℝ) / (2 * Δ)) =
          exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * exp t by rw [← exp_add]; ring_nf]
      have hden : 1 + exp (-(2 * t)) = exp (-t) * (exp t + exp (-t)) := by
        rw [mul_add, ← exp_add, ← exp_add]; simp [two_mul]
      have hne : exp t + exp (-t) ≠ 0 := (add_pos (exp_pos _) (exp_pos _)).ne'
      rw [show exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * cosh t * (2 * (1 / (1 + exp (-(2 * t))))) =
        exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * (2 * cosh t) / (1 + exp (-(2 * t))) by ring,
        hc, hden]
      field_simp
      rw [← exp_add]; simp
    · rw [hx2, mul_one, show 2 * (-1 : ℝ) * (∑ i : ι, y i) / Δ = -(2 * t) by ring,
        sigmoid_eq_one_div_one_add_exp_neg, neg_neg,
        show (-1 : ℝ) * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) / (2 * Δ) =
          -(Fintype.card ι : ℝ) / (2 * Δ) + (-t) by ring, exp_add]
      have hden : 1 + exp (2 * t) = exp t * (exp t + exp (-t)) := by
        rw [mul_add, ← exp_add, ← exp_add]; simp [two_mul]
      have hne : exp t + exp (-t) ≠ 0 := (add_pos (exp_pos _) (exp_pos _)).ne'
      rw [show exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * cosh t * (2 * (1 / (1 + exp (2 * t)))) =
        exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * (2 * cosh t) / (1 + exp (2 * t)) by ring,
        hc, hden]
      field_simp
      rw [← exp_add]; simp
  rw [← ENNReal.ofReal_mul (by positivity), hS 0]

/-- **Conjugate Gaussian posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.9)): for prior `X ∼ N(m, u)` (`u > 0`) and `y i ∼ N(x, Δ)` (`Δ > 0`), the posterior is
`N((u * ∑ y + Δ * m) / (N * u + Δ), u * Δ / (N * u + Δ))`. At `m = 0, u = 1` this is
`N(∑ y / (N + Δ), Δ / (N + Δ))`. -/
theorem posterior_gaussian_gaussianObs {m : ℝ} {u Δ : ℝ≥0} (hu : u ≠ 0) (hΔ : Δ ≠ 0)
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ) :
    let N : ℝ := Fintype.card ι
    let postMean : (ι → ℝ) → ℝ := fun y => (u * ∑ i : ι, y i + Δ * m) / (N * u + Δ)
    let postVar : ℝ≥0 := u * Δ / (⟨N, Nat.cast_nonneg _⟩ * u + Δ)
    let η : Kernel (ι → ℝ) ℝ :=
      ⟨fun y => gaussianReal (postMean y) postVar,
        by
          have hv : (postVar : ℝ) ≠ 0 := by
            have : (0 : ℝ) < N * u + Δ := by positivity
            positivity
          refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
          simp_rw [gaussianReal_of_var_ne_zero _ (by exact_mod_cast hv),
            withDensity_apply _ hs]
          exact Measurable.lintegral_prod_right' (by fun_prop)⟩
    haveI : IsMarkovKernel η := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
    η =ᵐ[κ ∘ₘ gaussianReal m u] κ†(gaussianReal m u) := by
  intro N postMean postVar η _
  have hu' : (0 : ℝ) < u := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu)
  have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
  have hden : (0 : ℝ) < N * u + Δ := by positivity
  have hv_ne : postVar ≠ 0 := by
    intro h
    have : (postVar : ℝ) = 0 := by exact_mod_cast h
    simp only [postVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mk] at this
    exact (div_pos (mul_pos hu' hΔ') hden).ne' this
  let L : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x y => ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  let c : (ι → ℝ) → ℝ≥0∞ := fun y =>
    pre y * ENNReal.ofReal (√(postVar / u) *
      exp (((∑ i : ι, y i) - N * m) ^ 2 / (2 * Δ * (N + Δ / u)) +
        (∑ i : ι, y i) * m / Δ - N * m ^ 2 / (2 * Δ)))
  have hκ_dens (x : ℝ) : κ x = volume.withDensity (L x) := by
    rw [hκ x]
    have h1 (i : ι) : gaussianReal x Δ = volume.withDensity (gaussianPDF x Δ) :=
      gaussianReal_of_var_ne_zero x hΔ
    simp_rw [h1]
    rw [Measure.pi_withDensity (fun _ => measurable_gaussianPDF x Δ)]
    congr 1; ext y
    simp only [L, gaussianPDF_def]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg x Δ (y i)]
  refine ae_eq_posterior_of_mul_eq_mul (ν := volume) (ρ := volume)
    (p := gaussianPDF m u) (L := L) (f := fun y x => gaussianPDF (postMean y) postVar x) (q := c)
    (measurable_gaussianPDF m u)
    (by
      change Measurable fun p : ℝ × (ι → ℝ) =>
        ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i))
      fun_prop)
    (fun y => measurable_gaussianPDF _ _)
    (gaussianReal_of_var_ne_zero m hu) hκ_dens
    (fun y => gaussianReal_of_var_ne_zero (postMean y) hv_ne) fun y => .of_forall fun x => ?_
  simp only [L, gaussianPDF_def, c, pre, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ _)]
  congr 1
  rw [prod_gaussianPDFReal_eq_mul_exp hΔ x y]
  simp only [gaussianPDFReal, postMean, postVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
    NNReal.coe_mk]
  have hsqrt : (√(2 * π * (u : ℝ)))⁻¹ =
      √((u : ℝ) * Δ / (N * u + Δ) / u) * (√(2 * π * ((u : ℝ) * Δ / (N * u + Δ))))⁻¹ := by
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_inv, ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  calc (√(2 * π * u))⁻¹ * exp (-(x - m) ^ 2 / (2 * u)) *
        ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)) *
          exp (x * (∑ i : ι, y i) / Δ - N * x ^ 2 / (2 * Δ)))
      = ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) *
          (√(u * Δ / (N * u + Δ) / u) * (√(2 * π * (u * Δ / (N * u + Δ))))⁻¹) *
          (exp (-(x - m) ^ 2 / (2 * u)) * exp (x * (∑ i : ι, y i) / Δ - N * x ^ 2 / (2 * Δ))) := by
        rw [hsqrt]; ring
    _ = _ := by
        simp only [mul_assoc, ← exp_add]
        congr 2; congr 1
        have hN : N + (Δ : ℝ) / u ≠ 0 := by positivity
        field_simp
        ring

/-- Completing the square for the standard normal density times the Gaussian-observation
likelihood factor. -/
private theorem gaussianPDFReal_zero_one_mul_exp_obs {N Δ S : ℝ} (hΔ : 0 < Δ) (hN : 0 ≤ N)
    (x : ℝ) :
    gaussianPDFReal 0 1 x * exp (x * S / Δ - N * x ^ 2 / (2 * Δ)) =
      √(Δ / (N + Δ)) * exp (S ^ 2 / (2 * Δ * (N + Δ))) *
        gaussianPDFReal (S / (N + Δ)) ⟨Δ / (N + Δ), div_nonneg hΔ.le (by linarith)⟩ x := by
  have hden : 0 < N + Δ := by linarith
  have hsqrt : (√(2 * π * (1 : ℝ≥0)))⁻¹ =
      √(Δ / (N + Δ)) * (√(2 * π * (Δ / (N + Δ))))⁻¹ := by
    simp only [NNReal.coe_one, mul_one]
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_mk]
  calc (√(2 * π * (1 : ℝ≥0)))⁻¹ * exp (-x ^ 2 / (2 * (1 : ℝ≥0))) *
        exp (x * S / Δ - N * x ^ 2 / (2 * Δ))
      = (√(Δ / (N + Δ)) * (√(2 * π * (Δ / (N + Δ))))⁻¹) *
          (exp (-x ^ 2 / 2) * exp (x * S / Δ - N * x ^ 2 / (2 * Δ))) := by
        rw [hsqrt]; simp [mul_assoc]
    _ = √(Δ / (N + Δ)) * exp (S ^ 2 / (2 * Δ * (N + Δ))) *
          ((√(2 * π * (Δ / (N + Δ))))⁻¹ *
            exp (-(x - S / (N + Δ)) ^ 2 / (2 * (Δ / (N + Δ))))) := by
        simp only [← exp_add]
        have heq : -x ^ 2 / 2 + (x * S / Δ - N * x ^ 2 / (2 * Δ)) =
            S ^ 2 / (2 * Δ * (N + Δ)) + -(x - S / (N + Δ)) ^ 2 / (2 * (Δ / (N + Δ))) := by
          field_simp; ring
        rw [heq]; ring

/-- **Gauss--Bernoulli posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.10), generalized to arbitrary mixing weight `ρ ∈ (0, 1)` and fixing the missing
`1 / (2 Δ (N + Δ))` factor in the printed first denominator): for prior
`(1 - ρ) δ₀ + ρ N(0, 1)` and `y i ∼ N(x, Δ)` (`Δ > 0`), the posterior is
`w₀(y) δ₀ + w₁(y) N(S / (N + Δ), Δ / (N + Δ))`, where `S = ∑ y i`,
`r(y) = (ρ / (1 - ρ)) √(Δ / (N + Δ)) exp (S² / (2 Δ (N + Δ)))`,
`w₀(y) = 1 / (1 + r(y))`, and `w₁(y) = 1 / (1 + r(y)⁻¹)`. -/
theorem posterior_gaussBernoulli_gaussianObs {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Δ : ℝ≥0} (hΔ : Δ ≠ 0) {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ) :
    let N : ℝ := Fintype.card ι
    let postVar : ℝ≥0 := ⟨Δ / (N + Δ), div_nonneg Δ.coe_nonneg (by positivity)⟩
    let ratio : (ι → ℝ) → ℝ := fun y =>
      (ρ / (1 - ρ)) * √(Δ / (N + Δ)) * exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * (N + Δ)))
    let post : (ι → ℝ) → Measure ℝ := fun y =>
      ENNReal.ofReal (1 / (1 + ratio y)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / (1 + (ratio y)⁻¹)) •
          gaussianReal ((∑ i : ι, y i) / (N + Δ)) postVar
    let η : Kernel (ι → ℝ) ℝ :=
      ⟨post, by
        have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
        have hden : (0 : ℝ) < N + Δ := by positivity
        have hv : postVar ≠ 0 := by
          intro h
          have : (postVar : ℝ) = 0 := by exact_mod_cast h
          exact (div_pos hΔ' hden).ne' this
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp only [post, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        refine Measurable.add ?_ ?_
        · exact (by fun_prop : Measurable fun y : ι → ℝ =>
            ENNReal.ofReal (1 / (1 + ratio y))).mul measurable_const
        · simp_rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ hs]
          exact (by fun_prop : Measurable fun y : ι → ℝ =>
            ENNReal.ofReal (1 / (1 + (ratio y)⁻¹))).mul
            (Measurable.lintegral_prod_right' (by fun_prop))⟩
    haveI : IsMarkovKernel η := ⟨fun y => by
      constructor
      have hpos : 0 < ratio y := by positivity
      simp only [η, Kernel.coe_mk, post, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        measure_univ, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [show 1 / (1 + ratio y) + 1 / (1 + (ratio y)⁻¹) = 1 by field_simp; ring,
        ENNReal.ofReal_one]⟩
    let μ : Measure ℝ := ENNReal.ofReal (1 - ρ) • Measure.dirac 0 +
      ENNReal.ofReal ρ • gaussianReal 0 1
    haveI : IsProbabilityMeasure μ := ⟨by
      simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add (by linarith) hρ0.le, show 1 - ρ + ρ = 1 by ring,
        ENNReal.ofReal_one]⟩
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  intro N postVar ratio post η _ μ _
  have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hden : 0 < N + (Δ : ℝ) := by linarith
  have hv_ne : postVar ≠ 0 := by
    intro h
    have : (postVar : ℝ) = 0 := by exact_mod_cast h
    exact (div_pos hΔ' hden).ne' this
  let L : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x y => ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  let lik : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y x =>
    ENNReal.ofReal (exp (x * (∑ i : ι, y i) / Δ - N * x ^ 2 / (2 * Δ)))
  have hκ_dens (x : ℝ) : κ x = volume.withDensity (L x) := by
    rw [hκ x]
    have h1 (i : ι) : gaussianReal x Δ = volume.withDensity (gaussianPDF x Δ) :=
      gaussianReal_of_var_ne_zero x hΔ
    simp_rw [h1]
    rw [Measure.pi_withDensity (fun _ => measurable_gaussianPDF x Δ)]
    congr 1; ext y
    simp only [L, gaussianPDF_def]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg x Δ (y i)]
  refine ae_eq_posterior_of_compProd_eq <| Measure.ext_prod fun {B A} hB hA => ?_
  have hLHS : ((κ ∘ₘ μ) ⊗ₘ η) (B ×ˢ A) =
      ∫⁻ y in B, η y A ∂(κ ∘ₘ μ) := by
    rw [Measure.compProd_apply_prod hB hA]
  have hmarg : κ ∘ₘ μ = volume.withDensity (fun y =>
      pre y * (ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal (ratio y)))) := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
    simp_rw [hκ_dens, withDensity_apply _ hs]
    have hL_m : Measurable fun p : ℝ × (ι → ℝ) => L p.1 p.2 := by
      change Measurable fun p : ℝ × (ι → ℝ) =>
        ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i))
      fun_prop
    rw [← lintegral_lintegral_swap (hL_m.aemeasurable.restrict)]
    refine setLIntegral_congr_fun hs fun y _ => ?_
    simp only [L, prod_gaussianPDFReal_eq_mul_exp hΔ _ y,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
        exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))), pre, lintegral_const_mul _ (by fun_prop)]
    congr 1
    simp only [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, exp_zero, ENNReal.ofReal_one, mul_one]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
    have hsq (x : ℝ) : gaussianPDF 0 1 x *
        ENNReal.ofReal (exp (x * (∑ i : ι, y i) / Δ - N * x ^ 2 / (2 * Δ))) =
        ENNReal.ofReal (√(Δ / (N + Δ)) * exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * (N + Δ)))) *
          gaussianPDF ((∑ i : ι, y i) / (N + Δ)) postVar x := by
      simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ _)]
      congr 1
      exact gaussianPDFReal_zero_one_mul_exp_obs hΔ' hN x
    simp_rw [Pi.mul_apply, hsq]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    have hprob : ∫⁻ x, gaussianPDF ((∑ i : ι, y i) / (N + Δ)) postVar x = 1 := by
      rw [← withDensity_apply _ MeasurableSet.univ,
        ← gaussianReal_of_var_ne_zero _ hv_ne, measure_univ]
    rw [hprob, mul_one, mul_add, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hρ0.le,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ρ)]
    congr 1; rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ρ)]
    congr 1; simp only [ratio]; field_simp
  have hRHS : ((μ ⊗ₘ κ).map Prod.swap) (B ×ˢ A) =
      ∫⁻ y in B, pre y * (ENNReal.ofReal (1 - ρ) * (1 : Set ℝ).indicator (fun _ => 1) 0 *
        (A.indicator 1 0) +
        ENNReal.ofReal ρ * ∫⁻ x in A, gaussianPDF 0 1 x * lik y x) ∂volume := by
    rw [Measure.map_apply measurable_swap (hB.prod hA), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hA hB]
    simp_rw [hκ_dens, withDensity_apply _ hB]
    have hL_m : Measurable fun p : ℝ × (ι → ℝ) => L p.1 p.2 := by
      change Measurable fun p : ℝ × (ι → ℝ) =>
        ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i))
      fun_prop
    rw [← lintegral_lintegral_swap (hL_m.aemeasurable.restrict)]
    refine setLIntegral_congr_fun hB fun y _ => ?_
    simp only [L, prod_gaussianPDFReal_eq_mul_exp hΔ _ y,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
        exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))), pre, lik, setLIntegral_const_mul _ (by fun_prop)]
    congr 1
    simp only [μ, Measure.restrict_add, Measure.restrict_smul, lintegral_add_measure,
      lintegral_smul_measure, smul_eq_mul, setLIntegral_dirac, zero_mul, zero_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, exp_zero,
      ENNReal.ofReal_one, mul_one, Set.indicator_univ, Pi.one_apply, Set.indicator_apply]
    congr 1; by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
    congr 1
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  rw [hLHS, hRHS, hmarg, Measure.restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine setLIntegral_congr_fun hB fun y _ => ?_
  simp only [Pi.mul_apply, mul_assoc]
  congr 1
  simp only [η, Kernel.coe_mk, post, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
  have hsq (x : ℝ) : gaussianPDF 0 1 x * lik y x =
      ENNReal.ofReal (√(Δ / (N + Δ)) * exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * (N + Δ)))) *
        gaussianPDF ((∑ i : ι, y i) / (N + Δ)) postVar x := by
    simp only [lik, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ _)]
    congr 1
    exact gaussianPDFReal_zero_one_mul_exp_obs hΔ' hN x
  simp_rw [hsq]
  rw [setLIntegral_const_mul _ (measurable_gaussianPDF _ _),
    ← withDensity_apply _ hA, ← gaussianReal_of_var_ne_zero _ hv_ne]
  have hpos : 0 < ratio y := by positivity
  have h1 : ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal (ratio y)) *
      ENNReal.ofReal (1 / (1 + ratio y)) = ENNReal.ofReal (1 - ρ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpos.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have h2 : ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal (ratio y)) *
      ENNReal.ofReal (1 / (1 + (ratio y)⁻¹)) =
      ENNReal.ofReal ρ * ENNReal.ofReal
        (√(Δ / (N + Δ)) * exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * (N + Δ)))) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpos.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hρ0.le]
    congr 1; simp only [ratio]; field_simp
  rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
  by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]

end Posteriors

end ProbabilityTheory

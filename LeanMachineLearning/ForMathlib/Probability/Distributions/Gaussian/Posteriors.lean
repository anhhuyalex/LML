/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPoincareRademacher
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.PiWithDensity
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
  calc ∑ i : ι, -(y i - x) ^ 2 / (2 * (Δ : ℝ))
      = (-(∑ i : ι, y i ^ 2) + 2 * x * ∑ i : ι, y i - (Fintype.card ι : ℝ) * x ^ 2) /
          (2 * (Δ : ℝ)) := by
        rw [← Finset.sum_div]
        congr 1
        simp only [sub_sq, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = -(∑ i : ι, y i ^ 2) / (2 * (Δ : ℝ)) +
          (x * (∑ i : ι, y i) / (Δ : ℝ) - (Fintype.card ι : ℝ) * x ^ 2 / (2 * (Δ : ℝ))) := by
        field_simp; ring

/-- The product Gaussian kernel `x ↦ ∏ i, N(x, Δ)` written as Lebesgue measure with its product
density. -/
private theorem pi_gaussianReal_eq_withDensity {Δ : ℝ≥0} (hΔ : Δ ≠ 0) (x : ℝ) :
    Measure.pi (fun _ : ι => gaussianReal x Δ) =
      volume.withDensity fun y : ι → ℝ => ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i)) := by
  have hpi : Measure.pi (fun _ : ι => gaussianReal x Δ) =
      volume.withDensity fun y : ι → ℝ => ∏ i : ι, gaussianPDF x Δ (y i) := by
    have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF x Δ)) := by
      rw [← gaussianReal_of_var_ne_zero x hΔ]; infer_instance
    rw [show (fun _ : ι => gaussianReal x Δ) = fun _ : ι => volume.withDensity (gaussianPDF x Δ)
        from funext fun _ => gaussianReal_of_var_ne_zero x hΔ]
    exact TauCeti.pi_withDensity (fun _ : ι => (volume : Measure ℝ))
      (fun _ : ι => measurable_gaussianPDF x Δ)
  rw [hpi]
  refine congrArg (volume.withDensity ·) (funext fun y => ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg x Δ (y i)).symm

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
    change Measurable fun p : ℝ × (ι → ℝ) =>
      ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i))
    fun_prop
  have hκ_dens (x : ℝ) : κ x = volume.withDensity (L x) := by
    rw [hκ x, pi_gaussianReal_eq_withDensity hΔ x]
  refine ae_eq_posterior_of_mul_eq_mul (ν := μ) (ρ := volume)
    (p := fun _ => 1) (L := L) (f := f) (q := fun y => pre y * c y)
    measurable_const hL_meas hf (by simp) hκ_dens hη fun y => ?_
  filter_upwards [heq y] with x hx
  have hpre : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)) := by
    positivity
  simp only [one_mul, L, prod_gaussianPDFReal_eq_mul_exp hΔ x y]
  rw [show (√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
      exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)) *
      exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)) =
      ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) *
        exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)) by ring,
    ENNReal.ofReal_mul hpre]
  simp only [pre, hx, mul_assoc]

end Likelihood

/-! ### Three scalar posteriors (Section 7.2.1) -/

section Posteriors

variable {ι : Type*} [Fintype ι]

/-- Pointwise identity underlying the Rademacher posterior (Eq. (7.7)). -/
private theorem exp_cosh_mul_two_sigmoid_eq {N Δ S x : ℝ} (hx : x = 1 ∨ x = -1) :
    exp (-N / (2 * Δ)) * cosh (S / Δ) * (2 * sigmoid (2 * x * S / Δ)) =
      exp (x * S / Δ - N * x ^ 2 / (2 * Δ)) := by
  set t := S / Δ
  have hc : 2 * cosh t = exp t + exp (-t) := by rw [cosh_eq]; ring
  have hne : exp t + exp (-t) ≠ 0 := (add_pos (exp_pos _) (exp_pos _)).ne'
  rcases hx with rfl | rfl
  · have hden : 1 + exp (-(2 * t)) = exp (-t) * (exp t + exp (-t)) := by
      rw [mul_add, ← exp_add, ← exp_add]; simp [two_mul]
    rw [one_pow, mul_one, mul_one, one_mul, show (2 : ℝ) * S / Δ = 2 * t by ring,
      sigmoid_def, show S / Δ - N / (2 * Δ) = -N / (2 * Δ) + t by ring, exp_add]
    rw [show exp (-N / (2 * Δ)) * cosh t * (2 * (1 + exp (-(2 * t)))⁻¹) =
      exp (-N / (2 * Δ)) * (2 * cosh t) / (1 + exp (-(2 * t))) by ring, hc, hden]
    field_simp
    rw [← exp_add]; simp
  · have hden : 1 + exp (2 * t) = exp t * (exp t + exp (-t)) := by
      rw [mul_add, ← exp_add, ← exp_add, show t + t = 2 * t by ring, add_neg_cancel, exp_zero,
        add_comm]
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one, show 2 * (-1 : ℝ) * S / Δ = -(2 * t) by ring,
      sigmoid_def, neg_neg, show (-1 : ℝ) * S / Δ - N / (2 * Δ) = -N / (2 * Δ) + (-t) by ring,
      exp_add]
    rw [show exp (-N / (2 * Δ)) * cosh t * (2 * (1 + exp (2 * t))⁻¹) =
      exp (-N / (2 * Δ)) * (2 * cosh t) / (1 + exp (2 * t)) by ring, hc, hden]
    field_simp
    rw [← exp_add]; simp

/-- **Rademacher posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.7)): for prior `X = ±1` with probability `1/2` (`rademacher` pushed to `ℝ`) and
`y i ∼ N(x, Δ)`, the posterior probability of `x ∈ {±1}` is
`Real.sigmoid (2 * x * (∑ i, y i) / Δ)`. -/
theorem posterior_rademacher_gaussianObs {Δ : ℝ≥0} (hΔ : Δ ≠ 0)
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {η : Kernel (ι → ℝ) ℝ} [IsMarkovKernel η]
    (hη : ∀ y, η y = (rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)).withDensity fun x =>
      ENNReal.ofReal (2 * sigmoid (2 * x * (∑ i : ι, y i) / Δ))) :
    η =ᵐ[κ ∘ₘ rademacher.map (fun u : ℤˣ => ((u : ℤ) : ℝ))]
      κ†(rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) := by
  have hm : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ) := by fun_prop
  have : IsProbabilityMeasure (rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ae_eq_posterior_gaussianObs_of_mul_eq_mul hΔ hκ (fun y => by fun_prop) hη
    (c := fun y => ENNReal.ofReal
      (exp (-(Fintype.card ι : ℝ) / (2 * Δ)) * cosh ((∑ i : ι, y i) / Δ))) fun y => ?_
  have hae : ∀ᵐ x ∂(rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)), x = 1 ∨ x = -1 := by
    rw [ae_iff, Measure.map_apply hm (by measurability)]
    have hempty : (fun u : ℤˣ => ((u : ℤ) : ℝ)) ⁻¹' {x | ¬(x = 1 ∨ x = -1)} = ∅ := by
      ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [hempty, measure_empty]
  filter_upwards [hae] with x hx
  rw [← ENNReal.ofReal_mul (by positivity), exp_cosh_mul_two_sigmoid_eq hx]

/-- Completing the square for a Gaussian prior `N(m, u)` times `N` i.i.d. observations
`N(x, Δ)`. -/
private theorem gaussianPDFReal_mul_exp_obs {N m Δ S : ℝ} {u : ℝ≥0} (hu : 0 < (u : ℝ)) (hΔ : 0 < Δ)
    (hN : 0 ≤ N) (x : ℝ) :
    gaussianPDFReal m u x * exp (x * S / Δ - N * x ^ 2 / (2 * Δ)) =
      √((u : ℝ) * Δ / (N * u + Δ) / u) *
        exp ((S - N * m) ^ 2 / (2 * Δ * (N + Δ / u)) + S * m / Δ - N * m ^ 2 / (2 * Δ)) *
        gaussianPDFReal ((u * S + Δ * m) / (N * u + Δ))
          (Real.toNNReal ((u : ℝ) * Δ / (N * u + Δ))) x := by
  have hden : 0 < N * (u : ℝ) + Δ := by positivity
  have hden2 : 0 < N + Δ / (u : ℝ) := by positivity
  have hv_coe : ((Real.toNNReal ((u : ℝ) * Δ / (N * u + Δ))) : ℝ) =
      (u : ℝ) * Δ / (N * u + Δ) := Real.coe_toNNReal _ (by positivity)
  have hsqrt : (√(2 * π * (u : ℝ)))⁻¹ =
      √((u : ℝ) * Δ / (N * u + Δ) / u) * (√(2 * π * ((u : ℝ) * Δ / (N * u + Δ))))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  simp only [gaussianPDFReal, hv_coe]
  calc (√(2 * π * (u : ℝ)))⁻¹ * exp (-(x - m) ^ 2 / (2 * (u : ℝ))) *
        exp (x * S / Δ - N * x ^ 2 / (2 * Δ))
      = (√((u : ℝ) * Δ / (N * u + Δ) / u) * (√(2 * π * ((u : ℝ) * Δ / (N * u + Δ))))⁻¹) *
          (exp (-(x - m) ^ 2 / (2 * (u : ℝ))) * exp (x * S / Δ - N * x ^ 2 / (2 * Δ))) := by
        rw [hsqrt]; ring
    _ = √((u : ℝ) * Δ / (N * u + Δ) / u) *
          exp ((S - N * m) ^ 2 / (2 * Δ * (N + Δ / u)) + S * m / Δ - N * m ^ 2 / (2 * Δ)) *
          ((√(2 * π * ((u : ℝ) * Δ / (N * u + Δ))))⁻¹ *
            exp (-(x - ((u : ℝ) * S + Δ * m) / (N * u + Δ)) ^ 2 /
              (2 * ((u : ℝ) * Δ / (N * u + Δ))))) := by
        rw [← exp_add]
        have hexp : -(x - m) ^ 2 / (2 * (u : ℝ)) + (x * S / Δ - N * x ^ 2 / (2 * Δ)) =
            ((S - N * m) ^ 2 / (2 * Δ * (N + Δ / (u : ℝ))) + S * m / Δ - N * m ^ 2 / (2 * Δ)) +
              -(x - ((u : ℝ) * S + Δ * m) / (N * u + Δ)) ^ 2 /
                (2 * ((u : ℝ) * Δ / (N * u + Δ))) := by
          field_simp; ring
        rw [hexp, exp_add]; ring

/-- The joint likelihood `(x, y) ↦ ∏ i, N(x, Δ)(y i)` of `N` Gaussian observations is measurable. -/
private theorem measurable_uncurry_gaussianObsLikelihood (Δ : ℝ≥0) :
    Measurable fun p : ℝ × (ι → ℝ) => ENNReal.ofReal (∏ i : ι, gaussianPDFReal p.1 Δ (p.2 i)) := by
  refine Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun i _ => ?_)
  have : Measurable fun p : ℝ × (ι → ℝ) =>
      (√(2 * π * (Δ : ℝ)))⁻¹ * exp (-(p.2 i - p.1) ^ 2 / (2 * (Δ : ℝ))) := by fun_prop
  exact this

/-- **Conjugate Gaussian posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.9)): for prior `X ∼ N(m, u)` (`u > 0`) and `y i ∼ N(x, Δ)` (`Δ > 0`), the posterior is
`N((u * ∑ y + Δ * m) / (N * u + Δ), u * Δ / (N * u + Δ))`. At `m = 0, u = 1` this is
`N(∑ y / (N + Δ), Δ / (N + Δ))`. -/
theorem posterior_gaussian_gaussianObs {m : ℝ} {u Δ : ℝ≥0} (hu : u ≠ 0) (hΔ : Δ ≠ 0)
    {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {η : Kernel (ι → ℝ) ℝ} [IsMarkovKernel η]
    (hη : ∀ y, η y = gaussianReal
      ((u * ∑ i : ι, y i + Δ * m) / ((Fintype.card ι : ℝ) * u + Δ))
      (u * Δ / (⟨(Fintype.card ι : ℝ), Nat.cast_nonneg _⟩ * u + Δ))) :
    η =ᵐ[κ ∘ₘ gaussianReal m u] κ†(gaussianReal m u) := by
  have hu' : (0 : ℝ) < u := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu)
  have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) * u + Δ := by positivity
  set vpost : ℝ≥0 := Real.toNNReal ((u : ℝ) * Δ / ((Fintype.card ι : ℝ) * u + Δ))
  have hv_coe : (vpost : ℝ) = (u : ℝ) * Δ / ((Fintype.card ι : ℝ) * u + Δ) :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hu'.le hΔ'.le) hden.le)
  have hv_ne : vpost ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  let L : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x y => ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  let c : (ι → ℝ) → ℝ≥0∞ := fun y => pre y * ENNReal.ofReal
    (√(u * Δ / ((Fintype.card ι : ℝ) * u + Δ) / u) *
      exp (((∑ i : ι, y i) - (Fintype.card ι : ℝ) * m) ^ 2 /
          (2 * Δ * ((Fintype.card ι : ℝ) + Δ / u)) +
        (∑ i : ι, y i) * m / Δ - (Fintype.card ι : ℝ) * m ^ 2 / (2 * Δ)))
  refine ae_eq_posterior_of_mul_eq_mul (ν := volume) (ρ := volume)
    (p := gaussianPDF m u) (L := L)
    (f := fun y x => gaussianPDF ((u * ∑ i : ι, y i + Δ * m) / ((Fintype.card ι : ℝ) * u + Δ))
      vpost x) (q := c)
    (measurable_gaussianPDF m u)
    (measurable_uncurry_gaussianObsLikelihood Δ)
    (fun y => measurable_gaussianPDF _ _)
    (gaussianReal_of_var_ne_zero m hu)
    (fun x => by rw [hκ x, pi_gaussianReal_eq_withDensity hΔ x])
    (fun y => by
      rw [hη y, show u * Δ / (⟨(Fintype.card ι : ℝ), Nat.cast_nonneg _⟩ * u + Δ) = vpost from by
        apply NNReal.eq; rw [hv_coe]; push_cast; rfl,
        gaussianReal_of_var_ne_zero _ hv_ne]) fun y => .of_forall fun x => ?_
  have hpre_nn : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)) := by
    positivity
  have hfac_nn : 0 ≤ √(u * Δ / ((Fintype.card ι : ℝ) * u + Δ) / u) *
      exp (((∑ i : ι, y i) - (Fintype.card ι : ℝ) * m) ^ 2 /
          (2 * Δ * ((Fintype.card ι : ℝ) + Δ / u)) +
        (∑ i : ι, y i) * m / Δ - (Fintype.card ι : ℝ) * m ^ 2 / (2 * Δ)) := by positivity
  have hsq := gaussianPDFReal_mul_exp_obs (N := (Fintype.card ι : ℝ)) (m := m) (u := u)
    (Δ := (Δ : ℝ)) (S := ∑ i : ι, y i) hu' hΔ' hN x
  simp only [gaussianPDF_def, c, pre, L]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m u x),
    mul_assoc, ← ENNReal.ofReal_mul hfac_nn, ← ENNReal.ofReal_mul hpre_nn]
  congr 1
  rw [prod_gaussianPDFReal_eq_mul_exp hΔ x y]
  linear_combination ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
    exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) * hsq

/-- Completing the square for the standard normal density times the Gaussian-observation
likelihood factor (the `m = 0, u = 1` case of `gaussianPDFReal_mul_exp_obs`). -/
private theorem gaussianPDFReal_zero_one_mul_exp_obs {N Δ S : ℝ} (hΔ : 0 < Δ) (hN : 0 ≤ N)
    (x : ℝ) :
    gaussianPDFReal 0 1 x * exp (x * S / Δ - N * x ^ 2 / (2 * Δ)) =
      √(Δ / (N + Δ)) * exp (S ^ 2 / (2 * Δ * (N + Δ))) *
        gaussianPDFReal (S / (N + Δ)) (Real.toNNReal (Δ / (N + Δ))) x := by
  have h := gaussianPDFReal_mul_exp_obs (N := N) (m := 0) (u := 1) (Δ := Δ) (S := S)
    (by simp : (0 : ℝ) < (1 : ℝ≥0)) hΔ hN x
  simpa using h

/-- The sufficient-statistic factor `(y, x) ↦ exp (x ∑ y i / Δ - N x² / (2 Δ))` of the Gaussian
observation likelihood is measurable. -/
private theorem measurable_uncurry_gaussianObsTilt (Δ : ℝ≥0) :
    Measurable fun p : (ι → ℝ) × ℝ =>
      ENNReal.ofReal
        (exp (p.2 * (∑ i : ι, p.1 i) / Δ - (Fintype.card ι : ℝ) * p.2 ^ 2 / (2 * Δ))) := by
  have hsum : Measurable fun p : (ι → ℝ) × ℝ => ∑ i : ι, p.1 i :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst
  exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
    (((measurable_snd.mul hsum).div_const _).sub
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const _)))

/-- The standard normal density times the Gaussian-observation tilt `exp (x S / Δ - N x² / (2 Δ))`
is a multiple of a Gaussian density in `x` (`gaussianPDFReal_zero_one_mul_exp_obs` on `ℝ≥0∞`). -/
private theorem gaussianPDF_zero_one_mul_gaussianObsTilt {Δ : ℝ≥0} (hΔ : Δ ≠ 0) (y : ι → ℝ)
    (x : ℝ) :
    gaussianPDF 0 1 x *
        ENNReal.ofReal
          (exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ))) =
      ENNReal.ofReal (√(Δ / ((Fintype.card ι : ℝ) + Δ)) *
        exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))) *
        gaussianPDF ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
          (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ))) x := by
  have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hfac : 0 ≤ √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
      exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ))) := by positivity
  simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul hfac]
  exact congrArg ENNReal.ofReal (gaussianPDFReal_zero_one_mul_exp_obs hΔ' hN x)

/-- Averaging the Gaussian-observation tilt over the prior `(1 - ρ) δ₀ + ρ N(0, 1)` restricted to
`A` gives the `δ₀` part plus the Gaussian part with the completed-square weight. -/
private theorem lintegral_gaussianObsTilt_mixture {ρ : ℝ} {Δ : ℝ≥0} (hΔ : Δ ≠ 0)
    {μ : Measure ℝ}
    (hμ : μ = ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • gaussianReal 0 1)
    {A : Set ℝ} (hA : MeasurableSet A) (y : ι → ℝ) :
    ∫⁻ x in A, ENNReal.ofReal
        (exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ))) ∂μ =
      ENNReal.ofReal (1 - ρ) * A.indicator 1 0 +
        ENNReal.ofReal ρ *
          ENNReal.ofReal (√(Δ / ((Fintype.card ι : ℝ) + Δ)) *
            exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))) *
          gaussianReal ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
            (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ))) A := by
  set lik : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y x =>
    ENNReal.ofReal (exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)))
  have hlik_y : Measurable (lik y) :=
    (measurable_uncurry_gaussianObsTilt Δ).comp measurable_prodMk_left
  have hdir : ∫⁻ a in A, lik y a ∂Measure.dirac 0 = A.indicator 1 0 := by
    rw [← lintegral_indicator hA, lintegral_dirac' _ (hlik_y.indicator hA)]
    by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0, lik]
  rw [hμ, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, hdir, gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hlik_y]
  have hsq_eq : (gaussianPDF 0 1 * lik y) = fun x =>
      ENNReal.ofReal (√(Δ / ((Fintype.card ι : ℝ) + Δ)) *
        exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))) *
        gaussianPDF ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
          (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ))) x :=
    funext (gaussianPDF_zero_one_mul_gaussianObsTilt hΔ y)
  rw [hsq_eq, lintegral_const_mul _ (measurable_gaussianPDF _ _), ← withDensity_apply _ hA,
    ← gaussianReal_of_var_ne_zero _ (by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; have : (0 : ℝ) < Δ := hΔ.bot_lt; positivity),
    ← mul_assoc]

/-- **Bayes' formula on rectangles for the Gauss--Bernoulli prior** (Krzakala--Zdeborová,
Eq. (7.10)): the swapped joint law of the prior `(1 - ρ) δ₀ + ρ N(0, 1)` and `N` i.i.d. Gaussian
observations gives the rectangle `B × A` the mass of the marginal density times the posterior. -/
private theorem gaussianObs_joint_swap_apply_prod {ρ : ℝ}
    {Δ : ℝ≥0} (hΔ : Δ ≠ 0) {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • gaussianReal 0 1)
    {B : Set (ι → ℝ)} {A : Set ℝ} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ((μ ⊗ₘ κ).map Prod.swap) (B ×ˢ A) =
      ∫⁻ y in B,
        ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
            exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) *
          (ENNReal.ofReal (1 - ρ) * A.indicator 1 0 +
            ENNReal.ofReal ρ *
              ENNReal.ofReal (√(Δ / ((Fintype.card ι : ℝ) + Δ)) *
                exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))) *
              gaussianReal ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
                (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ))) A)
        ∂volume := by
  let L : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x y => ENNReal.ofReal (∏ i : ι, gaussianPDFReal x Δ (y i))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  let lik : (ι → ℝ) → ℝ → ℝ≥0∞ := fun y x =>
    ENNReal.ofReal (exp (x * (∑ i : ι, y i) / Δ - (Fintype.card ι : ℝ) * x ^ 2 / (2 * Δ)))
  have hL_m : Measurable (Function.uncurry L) := measurable_uncurry_gaussianObsLikelihood Δ
  have hlik_m : Measurable (Function.uncurry lik) := measurable_uncurry_gaussianObsTilt Δ
  rw [Measure.map_apply measurable_swap (hB.prod hA), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hA hB]
  have hκ_d (x : ℝ) : κ x B = ∫⁻ y in B, L x y := by
    rw [hκ x, pi_gaussianReal_eq_withDensity hΔ x, withDensity_apply _ hB]
  rw [lintegral_congr hκ_d]
  have hL_ind : Measurable (Function.uncurry fun x y => B.indicator (L x) y) := by
    have : (Function.uncurry fun x y => B.indicator (L x) y) =
        (Set.univ ×ˢ B).indicator (Function.uncurry L) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ B <;> simp [hy]
    rw [this]; exact hL_m.indicator (MeasurableSet.univ.prod hB)
  calc ∫⁻ x in A, ∫⁻ y in B, L x y ∂volume ∂μ
      = ∫⁻ x in A, ∫⁻ y, B.indicator (L x) y ∂volume ∂μ := by
        refine setLIntegral_congr_fun hA fun x _ => (lintegral_indicator hB (L x)).symm
    _ = ∫⁻ y, ∫⁻ x in A, B.indicator (L x) y ∂μ ∂volume :=
        lintegral_lintegral_swap hL_ind.aemeasurable
    _ = ∫⁻ y in B, ∫⁻ x in A, L x y ∂μ ∂volume := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ B <;> simp [hy]
    _ = _ := by
        refine setLIntegral_congr_fun hB fun y _ => ?_
        have hpre_nn : 0 ≤ (√(2 * π * Δ))⁻¹ ^ Fintype.card ι *
            exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)) := by positivity
        have hL_eq : ∀ x, L x y = pre y * lik y x := fun x => by
          dsimp only [L, pre, lik]
          rw [prod_gaussianPDFReal_eq_mul_exp hΔ x y, ENNReal.ofReal_mul hpre_nn]
        rw [setLIntegral_congr_fun hA fun x _ => hL_eq x]
        have hlik_y : Measurable (lik y) := hlik_m.comp measurable_prodMk_left
        rw [lintegral_const_mul _ hlik_y]
        refine congrArg (pre y * ·) ?_
        exact lintegral_gaussianObsTilt_mixture hΔ hμ hA y

/-- **Output law of the Gauss--Bernoulli observation model:** for the prior
`μ = (1 - ρ) δ₀ + ρ N(0, 1)` and `N` i.i.d. `N(x, Δ)` observations, the law of the observation has
Lebesgue density `pre(y) * (1 - ρ) * (1 + r(y))`, where `pre` is the `N(0, Δ)` product density and
`r(y) = (ρ / (1 - ρ)) √(Δ / (N + Δ)) exp (S² / (2 Δ (N + Δ)))`. -/
private theorem bind_gaussBernoulli_gaussianObs_eq_withDensity {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {Δ : ℝ≥0} (hΔ : Δ ≠ 0) {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • gaussianReal 0 1) :
    κ ∘ₘ μ = volume.withDensity fun y : ι → ℝ =>
      ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ))) *
        (ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal ((ρ / (1 - ρ)) *
          √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
            exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))))) := by
  set pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  set ratio : (ι → ℝ) → ℝ := fun y =>
    (ρ / (1 - ρ)) * √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
      exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))
  ext s hs
  have h := gaussianObs_joint_swap_apply_prod hΔ hκ hμ hs MeasurableSet.univ
  have hbind : ((μ ⊗ₘ κ).map Prod.swap) (s ×ˢ Set.univ) = (κ ∘ₘ μ) s := by
    rw [Measure.map_apply measurable_swap (hs.prod MeasurableSet.univ), Set.preimage_swap_prod,
      Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.bind_apply hs κ.aemeasurable]
    simp
  rw [hbind] at h
  rw [h, withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun y _ => ?_
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [measure_univ]
  have hpre_eq : ENNReal.ofReal ((√(2 * π * (Δ : ℝ)))⁻¹ ^ Fintype.card ι *
      exp (-(∑ i : ι, y i ^ 2) / (2 * (Δ : ℝ)))) = pre y := rfl
  simp only [mul_one, hpre_eq]
  refine congrArg (pre y * ·) ?_
  have hfac_nn : 0 ≤ √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
      exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ))) := by positivity
  have hratio_nn : 0 ≤ ratio y := by simp only [ratio]; positivity
  rw [← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_add (by linarith) (mul_nonneg hρ0.le hfac_nn),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hratio_nn,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ρ)]
  congr 1; simp only [ratio]; field_simp

/-- Odds-weight identity: `a (1 + r) / (1 + r) = a` in `ℝ≥0∞`. -/
private theorem ofReal_mul_one_add_ofReal_mul_ofReal_one_div {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    ENNReal.ofReal a * (1 + ENNReal.ofReal r) * ENNReal.ofReal (1 / (1 + r)) =
      ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr.le,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- Odds-weight identity: `a (1 + r) / (1 + r⁻¹) = a r` in `ℝ≥0∞`. -/
private theorem ofReal_mul_one_add_ofReal_mul_ofReal_one_div_inv {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) :
    ENNReal.ofReal a * (1 + ENNReal.ofReal r) * ENNReal.ofReal (1 / (1 + r⁻¹)) =
      ENNReal.ofReal (a * r) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr.le,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- **Gauss--Bernoulli posterior under `N` i.i.d. Gaussian observations** (Krzakala--Zdeborová,
Eq. (7.10), generalized to arbitrary mixing weight `ρ ∈ (0, 1)` and fixing the missing
`1 / (2 Δ (N + Δ))` factor in the printed first denominator): for prior
`μ = (1 - ρ) δ₀ + ρ N(0, 1)` and `y i ∼ N(x, Δ)` (`Δ > 0`), the posterior is
`w₀(y) δ₀ + w₁(y) N(S / (N + Δ), Δ / (N + Δ))`, where `S = ∑ y i`,
`r(y) = (ρ / (1 - ρ)) √(Δ / (N + Δ)) exp (S² / (2 Δ (N + Δ)))`,
`w₀(y) = 1 / (1 + r(y))`, and `w₁(y) = 1 / (1 + r(y)⁻¹)`. -/
theorem posterior_gaussBernoulli_gaussianObs {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {Δ : ℝ≥0} (hΔ : Δ ≠ 0) {κ : Kernel ℝ (ι → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = Measure.pi fun _ : ι => gaussianReal x Δ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • gaussianReal 0 1)
    {η : Kernel (ι → ℝ) ℝ} [IsMarkovKernel η]
    (hη : ∀ y, η y =
      ENNReal.ofReal (1 / (1 + (ρ / (1 - ρ)) * √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
        exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ))))) • Measure.dirac 0 +
      ENNReal.ofReal (1 / (1 + ((ρ / (1 - ρ)) * √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
        exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ))))⁻¹)) •
        gaussianReal ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
          (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ)))) :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  have hΔ' : (0 : ℝ) < Δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΔ)
  let ratio : (ι → ℝ) → ℝ := fun y =>
    (ρ / (1 - ρ)) * √(Δ / ((Fintype.card ι : ℝ) + Δ)) *
      exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))
  let pre : (ι → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((√(2 * π * Δ))⁻¹ ^ Fintype.card ι * exp (-(∑ i : ι, y i ^ 2) / (2 * Δ)))
  have hmarg := bind_gaussBernoulli_gaussianObs_eq_withDensity hρ0 hρ1 hΔ hκ hμ
  refine ae_eq_posterior_of_compProd_eq <| Measure.ext_prod fun {B A} hB hA => ?_
  have hd_m : Measurable fun y : ι → ℝ =>
      pre y * (ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal (ratio y))) := by
    simp only [pre, ratio]; fun_prop
  have hη_m : Measurable fun y : ι → ℝ => η y A := η.measurable_coe hA
  rw [Measure.compProd_apply_prod hB hA,
    gaussianObs_joint_swap_apply_prod hΔ hκ hμ hB hA, hmarg,
    restrict_withDensity hB, lintegral_withDensity_eq_lintegral_mul _ hd_m hη_m]
  refine setLIntegral_congr_fun hB fun y _ => ?_
  have hpre_eq : ENNReal.ofReal ((√(2 * (π * (Δ : ℝ))))⁻¹ ^ Fintype.card ι *
      exp ((-∑ i : ι, y i ^ 2) / (2 * (Δ : ℝ)))) = pre y := by
    simp only [pre, mul_assoc]
  simp only [Pi.mul_apply, mul_assoc, hpre_eq]
  refine congrArg (pre y * ·) ?_
  have hpos : 0 < ratio y := by positivity
  have h1 := ofReal_mul_one_add_ofReal_mul_ofReal_one_div (by linarith : 0 ≤ 1 - ρ) hpos
  have h2 : ENNReal.ofReal (1 - ρ) * (1 + ENNReal.ofReal (ratio y)) *
      ENNReal.ofReal (1 / (1 + (ratio y)⁻¹)) =
      ENNReal.ofReal ρ * ENNReal.ofReal (√(Δ / ((Fintype.card ι : ℝ) + Δ)) *
        exp ((∑ i : ι, y i) ^ 2 / (2 * Δ * ((Fintype.card ι : ℝ) + Δ)))) := by
    rw [ofReal_mul_one_add_ofReal_mul_ofReal_one_div_inv (by linarith) hpos,
      ← ENNReal.ofReal_mul hρ0.le]
    congr 1; simp only [ratio]; field_simp
  have hηy : η y A = ENNReal.ofReal (1 / (1 + ratio y)) * A.indicator 1 0 +
      ENNReal.ofReal (1 / (1 + (ratio y)⁻¹)) *
        gaussianReal ((∑ i : ι, y i) / ((Fintype.card ι : ℝ) + Δ))
          (Real.toNNReal (Δ / ((Fintype.card ι : ℝ) + Δ))) A := by
    rw [hη y, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA]
  rw [hηy, mul_add, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← mul_assoc, ← mul_assoc, h1]
  · rw [← mul_assoc, ← mul_assoc, h2, mul_assoc]
    simp only [mul_assoc]

end Posteriors

end ProbabilityTheory

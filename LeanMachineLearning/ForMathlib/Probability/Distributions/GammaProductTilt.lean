/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogProductLaplace
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# The logarithm of gamma variables and the tilted product

The logarithm of a gamma variable of shape `a` and rate `r` has density
`r ^ a / Γ a * exp (a t - r exp t)`. For independent averages `χ² n / n`, that is gamma variables
of equal shape and rate `n / 2`, the expectations weighted by the Gaussian evidence
`R ^ (-p / 2) exp (-p s / (2 R))` of their product `R` are therefore tilted integrals to which
Laplace's method applies.

## Main results

* `ProbabilityTheory.map_log_gammaMeasure`: the law of the logarithm of a gamma variable.
* `ProbabilityTheory.tendsto_integral_prod_gammaMeasure_evidence`: as `p → ∞` with shapes
  `p * a ℓ / 2`, the evidence-weighted mean of the product tends to the root of
  `R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
  networks*, PhD thesis, Harvard University, 2024, Proposition 13.1.1 (replica method).
-/

@[expose] public section

open Filter Topology Real MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- **The logarithm of a gamma variable** has density `r ^ a / Γ a * exp (a t - r exp t)`. -/
theorem map_log_gammaMeasure (a r : ℝ) :
    (gammaMeasure a r).map Real.log =
      volume.withDensity fun t => ENNReal.ofReal (r ^ a / Gamma a * exp (a * t - r * exp t)) := by
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hpdf : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [lintegral_map hh measurable_log, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf.aemeasurable (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hh.aemeasurable]
  have h0 : ∫⁻ x, (gammaPDF a r * fun x => h (log x)) x =
      ∫⁻ x in Ioi 0, (gammaPDF a r * fun x => h (log x)) x := by
    rw [← setLIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
      lintegral_union measurableSet_Ici (Iio_disjoint_Ici le_rfl),
      setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm,
      setLIntegral_eq_zero measurableSet_Iio, zero_add]
    intro x hx
    simp [gammaPDF_of_neg hx]
  have himage : exp '' univ = Ioi 0 := by rw [image_univ, range_exp]
  rw [h0, ← himage, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ => (hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn, setLIntegral_univ]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, log_exp, abs_of_pos (exp_pos t)]
  rw [gammaPDF_of_nonneg (exp_pos t).le, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos t).le]
  congr 2
  rw [← exp_mul, sub_eq_add_neg (a * t), exp_add,
    show a * t = t + t * (a - 1) by ring, exp_add]
  ring

variable {κ : Type*} [Fintype κ]

/-- The logarithms of independent gamma variables have a product density. -/
theorem map_log_pi_gammaMeasure {a r : κ → ℝ} (ha : ∀ ℓ, 0 < a ℓ) (hr : ∀ ℓ, 0 < r ℓ) :
    (Measure.pi fun ℓ => gammaMeasure (a ℓ) (r ℓ)).map (fun x ℓ => Real.log (x ℓ)) =
      volume.withDensity fun t => ENNReal.ofReal
        ((∏ ℓ, r ℓ ^ a ℓ / Gamma (a ℓ)) * exp (∑ ℓ, (a ℓ * t ℓ - r ℓ * exp (t ℓ)))) := by
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (ha ℓ) (hr ℓ)
  have hc (ℓ : κ) : 0 ≤ r ℓ ^ a ℓ / Gamma (a ℓ) :=
    div_nonneg (rpow_nonneg (hr ℓ).le _) (Gamma_pos_of_pos (ha ℓ)).le
  have (ℓ : κ) : SigmaFinite ((gammaMeasure (a ℓ) (r ℓ)).map Real.log) := by
    infer_instance
  rw [Measure.pi_map_pi fun ℓ => measurable_log.aemeasurable]
  simp only [map_log_gammaMeasure]
  have (ℓ : κ) : SigmaFinite (volume.withDensity fun t => ENNReal.ofReal
      (r ℓ ^ a ℓ / Gamma (a ℓ) * exp (a ℓ * t - r ℓ * exp t))) := by
    rw [← map_log_gammaMeasure]
    infer_instance
  rw [TauCeti.pi_withDensity _ fun ℓ => by fun_prop, volume_pi]
  congr 1
  funext t
  rw [← ENNReal.ofReal_prod_of_nonneg fun ℓ _ => mul_nonneg (hc ℓ) (exp_pos _).le,
    Finset.prod_mul_distrib, exp_sum]

/-- The evidence-weighted integral of a function of gamma variables, in logarithmic variables. -/
private lemma integral_pi_gammaMeasure_evidence {b : κ → ℝ} (hb : ∀ ℓ, 0 < b ℓ) (p s : ℝ)
    (k : ℕ) :
    (∫ x, (∏ ℓ, x ℓ) ^ k * ((∏ ℓ, x ℓ) ^ (-(p / 2)) * exp (-(p * s / (2 * ∏ ℓ, x ℓ))))
        ∂(Measure.pi fun ℓ => gammaMeasure (b ℓ) (b ℓ))) =
      (∏ ℓ, b ℓ ^ b ℓ / Gamma (b ℓ)) * ∫ t : κ → ℝ, exp (k * ∑ ℓ, t ℓ) *
        exp ((∑ ℓ, (b ℓ * t ℓ - b ℓ * exp (t ℓ))) - p / 2 * (∑ ℓ, t ℓ) -
          p * s / 2 * exp (-∑ ℓ, t ℓ)) := by
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (hb ℓ) (hb ℓ)
  set F : (κ → ℝ) → ℝ := fun t => exp (k * ∑ ℓ, t ℓ) *
    exp (-(p / 2) * (∑ ℓ, t ℓ) - p * s / 2 * exp (-∑ ℓ, t ℓ)) with hF
  have hlog : Measurable fun (x : κ → ℝ) ℓ => log (x ℓ) := by fun_prop
  have hpos : ∀ᵐ x ∂(Measure.pi fun ℓ => gammaMeasure (b ℓ) (b ℓ)), ∀ ℓ, 0 < x ℓ := by
    refine eventually_all.2 fun ℓ => (measurePreserving_eval _ ℓ).quasiMeasurePreserving.ae ?_
    exact TauCeti.Probability.ae_pos_gammaMeasure (b ℓ) (b ℓ)
  have h1 : (∫ x, (∏ ℓ, x ℓ) ^ k * ((∏ ℓ, x ℓ) ^ (-(p / 2)) * exp (-(p * s / (2 * ∏ ℓ, x ℓ))))
        ∂(Measure.pi fun ℓ => gammaMeasure (b ℓ) (b ℓ))) =
      ∫ t, F t ∂((Measure.pi fun ℓ => gammaMeasure (b ℓ) (b ℓ)).map fun x ℓ => log (x ℓ)) := by
    rw [integral_map hlog.aemeasurable (by fun_prop)]
    refine integral_congr_ae (hpos.mono fun x hx => ?_)
    have hP : ∏ ℓ, x ℓ = exp (∑ ℓ, log (x ℓ)) := by
      simp only [exp_sum, exp_log (hx _)]
    simp only [hF]
    rw [hP, ← exp_natCast_mul, ← exp_mul]
    congr 1
    rw [← exp_add]
    congr 1
    rw [exp_neg]
    ring
  rw [h1, map_log_pi_gammaMeasure hb hb, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hC : 0 ≤ ∏ ℓ, b ℓ ^ b ℓ / Gamma (b ℓ) := Finset.prod_nonneg fun ℓ _ =>
    div_nonneg (rpow_nonneg (hb ℓ).le _) (Gamma_pos_of_pos (hb ℓ)).le
  simp only [ENNReal.toReal_ofReal (mul_nonneg hC (exp_pos _).le), smul_eq_mul, hF]
  rw [sub_sub, sub_eq_add_neg (∑ ℓ, (b ℓ * t ℓ - b ℓ * exp (t ℓ))), exp_add,
    show -(p / 2 * ∑ ℓ, t ℓ + p * s / 2 * exp (-∑ ℓ, t ℓ)) =
      -(p / 2) * (∑ ℓ, t ℓ) - p * s / 2 * exp (-∑ ℓ, t ℓ) by ring]
  ring

/-- **The evidence-weighted mean of a product of chi-squared averages.** Let `x ℓ` be independent
gamma variables of shape and rate `p * a ℓ / 2` (the law of `χ² n / n` with `n = p * a ℓ`), let
`R = ∏ ℓ, x ℓ`, and weight by `R ^ (-p / 2) * exp (-p * s / (2 * R))`. As `p → ∞`, with
`a → α` and `s → σ`, the weighted mean of `R` tends to the root of
`R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)`. -/
theorem tendsto_integral_prod_gammaMeasure_evidence {ι : Type*} {l : Filter ι} {p s : ι → ℝ}
    {a : ι → κ → ℝ} {α : κ → ℝ} {σ R : ℝ} (hp : Tendsto p l atTop) (hp0 : ∀ i, 0 < p i)
    (ha0 : ∀ i ℓ, 0 < a i ℓ) (hs0 : ∀ i, 0 ≤ s i) (ha : Tendsto a l (𝓝 α))
    (hs : Tendsto s l (𝓝 σ)) (hα : ∀ ℓ, 0 < α ℓ) (hσ : 0 ≤ σ)
    (hpos : ∀ ℓ, 0 < 1 + (σ / R - 1) / α ℓ) (hR : R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)) :
    Tendsto (fun i =>
      (∫ x, (∏ ℓ, x ℓ) * ((∏ ℓ, x ℓ) ^ (-(p i / 2)) * exp (-(p i * s i / (2 * ∏ ℓ, x ℓ))))
        ∂(Measure.pi fun ℓ => gammaMeasure (p i * a i ℓ / 2) (p i * a i ℓ / 2))) /
      ∫ x, (∏ ℓ, x ℓ) ^ (-(p i / 2)) * exp (-(p i * s i / (2 * ∏ ℓ, x ℓ)))
        ∂(Measure.pi fun ℓ => gammaMeasure (p i * a i ℓ / 2) (p i * a i ℓ / 2))) l (𝓝 R) := by
  refine (tendsto_integral_exp_sum_tilted_logProduct hp (fun i ℓ => (ha0 i ℓ).le) hs0 ha hs hα hσ
    hpos hR).congr fun i => ?_
  have hb (ℓ : κ) : 0 < p i * a i ℓ / 2 := by
    have := hp0 i
    have := ha0 i ℓ
    positivity
  have h1 := integral_pi_gammaMeasure_evidence hb (p i) (s i) 1
  have h0 := integral_pi_gammaMeasure_evidence hb (p i) (s i) 0
  simp only [pow_one, Nat.cast_one, one_mul, pow_zero, Nat.cast_zero, zero_mul, exp_zero] at h0 h1
  have hC : (∏ ℓ, (p i * a i ℓ / 2) ^ (p i * a i ℓ / 2) / Gamma (p i * a i ℓ / 2)) ≠ 0 :=
    (Finset.prod_pos fun ℓ _ => div_pos (rpow_pos_of_pos (hb ℓ) _)
      (Gamma_pos_of_pos (hb ℓ))).ne'
  have he (t : κ → ℝ) : (∑ ℓ, (p i * a i ℓ / 2 * t ℓ - p i * a i ℓ / 2 * exp (t ℓ))) -
      p i / 2 * (∑ ℓ, t ℓ) - p i * s i / 2 * exp (-∑ ℓ, t ℓ) =
        p i / 2 * ((∑ ℓ, a i ℓ * (t ℓ - exp (t ℓ))) - (∑ ℓ, t ℓ) -
          s i * exp (-∑ ℓ, t ℓ)) := by
    have e : ∑ ℓ, (p i * a i ℓ / 2 * t ℓ - p i * a i ℓ / 2 * exp (t ℓ)) =
        p i / 2 * ∑ ℓ, a i ℓ * (t ℓ - exp (t ℓ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [e]
    ring
  rw [h1, h0, mul_div_mul_left _ _ hC]
  simp only [he]
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

end ProbabilityTheory

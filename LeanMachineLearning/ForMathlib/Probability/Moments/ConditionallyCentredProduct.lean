/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Products with a conditionally centred factor

Let `δ` have the law `Q` and let `y` have the law `κ δ` given `δ`. Let `W (δ, y)` have the
conditional mean zero and a conditional second moment of at most `V`. Then `a δ * W (δ, y)` has the
mean zero and a second moment of at most `V * ∫ a ^ 2 ∂Q`. By the Cauchy–Schwarz inequality its mean
product with any square integrable `L` is controlled by the variance of `L`, not by its second
moment.

In statistics `W` is a score, `a` depends on the hidden variables, and `L` is a function of the
observations, for example the logarithm of their density.

## Main results

* `ProbabilityTheory.memLp_mul_of_condSecondMoment_le`,
  `ProbabilityTheory.integral_mul_eq_zero_of_condMean_eq_zero` and
  `ProbabilityTheory.integral_sq_mul_le_of_condSecondMoment_le`: the moments of the product.
* `ProbabilityTheory.sq_integral_mul_mul_le_mul_variance`: the bound of the covariance.
* `ProbabilityTheory.sq_integral_mul_mul_density_le_mul_variance`: the same bound for a law that is
  given by a density with respect to a product measure.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y] {Q : Measure D} [IsFiniteMeasure Q]
  {κ : Kernel D Y} [IsFiniteKernel κ] {a : D → ℝ} {W : D × Y → ℝ} {V : ℝ}

/-- The square of the product is integrable if the conditional second moment of `W` is bounded. -/
private theorem integrable_sq_mul (ha : MemLp a 2 Q) (hW : Measurable W)
    (hi : ∀ᵐ δ ∂Q, Integrable (fun y => W (δ, y) ^ 2) (κ δ))
    (hV : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ^ 2 ∂κ δ ≤ V) :
    AEStronglyMeasurable (fun p : D × Y => a p.1 * W p) (Q ⊗ₘ κ) ∧
      Integrable (fun p : D × Y => (a p.1 * W p) ^ 2) (Q ⊗ₘ κ) := by
  have hm : AEStronglyMeasurable (fun p : D × Y => a p.1 * W p) (Q ⊗ₘ κ) :=
    (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst_compProd Q κ)).mul hW.aestronglyMeasurable
  refine ⟨hm, (Measure.integrable_compProd_iff (hm.pow 2)).2 ⟨hi.mono fun δ h => ?_, ?_⟩⟩
  · simpa [mul_pow] using h.const_mul (a δ ^ 2)
  · have h1 : StronglyMeasurable fun δ => ∫ y, W (δ, y) ^ 2 ∂κ δ :=
      (hW.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
    have h2 (δ : D) : ∫ y, ‖((fun p : D × Y => a p.1 * W p) ^ 2) (δ, y)‖ ∂κ δ =
        a δ ^ 2 * ∫ y, W (δ, y) ^ 2 ∂κ δ := by
      simp [mul_pow, integral_const_mul]
    simp only [h2]
    refine (ha.integrable_sq.const_mul V).mono'
      ((ha.aestronglyMeasurable.pow 2).mul h1.aestronglyMeasurable) (hV.mono fun δ h => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- The product of a square integrable function of `δ` and a function with a bounded conditional
second moment is square integrable. -/
theorem memLp_mul_of_condSecondMoment_le (ha : MemLp a 2 Q) (hW : Measurable W)
    (hi : ∀ᵐ δ ∂Q, Integrable (fun y => W (δ, y) ^ 2) (κ δ))
    (hV : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ^ 2 ∂κ δ ≤ V) :
    MemLp (fun p : D × Y => a p.1 * W p) 2 (Q ⊗ₘ κ) :=
  have h := integrable_sq_mul ha hW hi hV
  (memLp_two_iff_integrable_sq h.1).2 h.2

/-- **The mean of a product with a conditionally centred factor is zero.** -/
theorem integral_mul_eq_zero_of_condMean_eq_zero
    (hi : Integrable (fun p : D × Y => a p.1 * W p) (Q ⊗ₘ κ))
    (h0 : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ∂κ δ = 0) : ∫ p, a p.1 * W p ∂(Q ⊗ₘ κ) = 0 := by
  rw [Measure.integral_compProd hi]
  exact integral_eq_zero_of_ae (h0.mono fun δ h => by simp [integral_const_mul, h])

/-- The second moment of `a δ * W (δ, y)` is at most `V * ∫ a ^ 2 ∂Q` if the conditional second
moment of `W` is at most `V`. -/
theorem integral_sq_mul_le_of_condSecondMoment_le (ha : MemLp a 2 Q) (hW : Measurable W)
    (hi : ∀ᵐ δ ∂Q, Integrable (fun y => W (δ, y) ^ 2) (κ δ))
    (hV : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ^ 2 ∂κ δ ≤ V) :
    ∫ p, (a p.1 * W p) ^ 2 ∂(Q ⊗ₘ κ) ≤ V * ∫ δ, a δ ^ 2 ∂Q := by
  rw [Measure.integral_compProd (integrable_sq_mul ha hW hi hV).2]
  simp only [mul_pow, integral_const_mul]
  rw [← integral_const_mul V]
  refine integral_mono_of_nonneg (.of_forall fun δ => mul_nonneg (sq_nonneg _)
    (integral_nonneg fun y => sq_nonneg _)) (ha.integrable_sq.const_mul V) (hV.mono fun δ h => ?_)
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- **The Cauchy–Schwarz inequality with a conditionally centred factor.** If `W` has the
conditional mean zero and a conditional second moment of at most `V`, then the square of the mean of
`a * W * L` is at most `V * (∫ a ^ 2 ∂Q)` times the variance of `L`. -/
theorem sq_integral_mul_mul_le_mul_variance (ha : MemLp a 2 Q) (hW : Measurable W)
    (h0 : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ∂κ δ = 0)
    (hi : ∀ᵐ δ ∂Q, Integrable (fun y => W (δ, y) ^ 2) (κ δ))
    (hV : ∀ᵐ δ ∂Q, ∫ y, W (δ, y) ^ 2 ∂κ δ ≤ V) {L : D × Y → ℝ} (hL : MemLp L 2 (Q ⊗ₘ κ)) :
    (∫ p, a p.1 * W p * L p ∂(Q ⊗ₘ κ)) ^ 2 ≤ V * (∫ δ, a δ ^ 2 ∂Q) * Var[L; Q ⊗ₘ κ] := by
  have h := memLp_mul_of_condSecondMoment_le ha hW hi hV
  exact (sq_integral_mul_le_integral_sq_mul_variance h hL
    (integral_mul_eq_zero_of_condMean_eq_zero (h.integrable one_le_two) h0)).trans
      (mul_le_mul_of_nonneg_right (integral_sq_mul_le_of_condSecondMoment_le ha hW hi hV)
        (variance_nonneg _ _))

variable {P : Measure D} [SFinite P] {ν : Measure Y}
    [SFinite ν] {e : D → ℝ} {p : D → Y → ℝ} (hem : Measurable e) (he : ∀ δ, 0 ≤ e δ)
    (hei : Integrable e P) (hpm : Measurable (Function.uncurry p)) (hp : ∀ δ y, 0 ≤ p δ y)
    (h1 : ∀ δ, ∫ y, p δ y ∂ν = 1) (ham : Measurable a)
    (ha : Integrable (fun δ => a δ ^ 2 * e δ) P) (hW : Measurable W)
    (h0 : ∀ δ, ∫ y, W (δ, y) * p δ y ∂ν = 0)
    (hi : ∀ δ, Integrable (fun y => W (δ, y) ^ 2 * p δ y) ν)
    (hV : ∀ δ, ∫ y, W (δ, y) ^ 2 * p δ y ∂ν ≤ V) {L : D × Y → ℝ}
    (hL : MemLp L 2 ((P.prod ν).withDensity fun z => ENNReal.ofReal (e z.1 * p z.1 z.2)))

include hem he hei hpm hp h1 ham ha hW h0 hi hV hL

/-- The integrability of the product and the bound of its mean for a law given by a density. -/
private theorem density_facts :
    Integrable (fun z => a z.1 * W z * L z * (e z.1 * p z.1 z.2)) (P.prod ν) ∧
      (∫ z, a z.1 * W z * L z * (e z.1 * p z.1 z.2) ∂P.prod ν) ^ 2 ≤
      V * (∫ δ, a δ ^ 2 * e δ ∂P) *
        Var[L; (P.prod ν).withDensity fun z => ENNReal.ofReal (e z.1 * p z.1 z.2)] := by
  have hpi (δ : D) : Integrable (p δ) ν := .of_integral_ne_zero (by simp [h1 δ])
  have hpm' : Measurable (Function.uncurry fun δ y => ENNReal.ofReal (p δ y)) := hpm.ennreal_ofReal
  let κ : Kernel D Y := (Kernel.const D ν).withDensity fun δ y => ENNReal.ofReal (p δ y)
  have hκ (δ : D) : κ δ = ν.withDensity fun y => ENNReal.ofReal (p δ y) := by
    rw [Kernel.withDensity_apply _ hpm', Kernel.const_apply]
  have : IsMarkovKernel κ := ⟨fun δ => ⟨by
    rw [hκ, withDensity_apply _ .univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (hpi δ) (.of_forall (hp δ)), h1, ENNReal.ofReal_one]⟩⟩
  have hQ : IsFiniteMeasure (P.withDensity fun δ => ENNReal.ofReal (e δ)) :=
    isFiniteMeasure_withDensity_ofReal hei.2
  have hJ : (P.withDensity fun δ => ENNReal.ofReal (e δ)) ⊗ₘ κ =
      (P.prod ν).withDensity fun z => ENNReal.ofReal (e z.1 * p z.1 z.2) := by
    rw [Measure.withDensity_compProd_withDensity hem.ennreal_ofReal hpm', Measure.compProd_const]
    simp only [ENNReal.ofReal_mul (he _)]
  have eκ (δ : D) (F : Y → ℝ) : ∫ y, F y ∂κ δ = ∫ y, F y * p δ y ∂ν := by
    rw [hκ, integral_withDensity_eq_integral_toReal_smul
      hpm.of_uncurry_left.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, mul_comm]
  have iκ (δ : D) : Integrable (fun y => W (δ, y) ^ 2) (κ δ) := by
    rw [hκ, integrable_withDensity_iff hpm.of_uncurry_left.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp _ _)] using hi δ
  have ha' : MemLp a 2 (P.withDensity fun δ => ENNReal.ofReal (e δ)) := by
    rw [memLp_two_iff_integrable_sq ham.aestronglyMeasurable,
      integrable_withDensity_iff hem.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (he _)] using ha
  have hem' : Measurable fun z : D × Y => ENNReal.ofReal (e z.1 * p z.1 z.2) :=
    ((hem.comp measurable_fst).mul hpm).ennreal_ofReal
  have hint := (memLp_mul_of_condSecondMoment_le (κ := κ) ha' hW (.of_forall iκ)
    (.of_forall fun δ => (eκ δ _).trans_le (hV δ))).integrable_mul (hJ ▸ hL)
  rw [hJ, integrable_withDensity_iff hem' (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint
  have key := sq_integral_mul_mul_le_mul_variance (κ := κ) ha' hW
    (.of_forall fun δ => (eκ δ _).trans (h0 δ)) (.of_forall iκ)
    (.of_forall fun δ => (eκ δ _).trans_le (hV δ)) (hJ ▸ hL)
  rw [hJ, integral_withDensity_eq_integral_toReal_smul hem'
    (.of_forall fun _ => ENNReal.ofReal_lt_top), integral_withDensity_eq_integral_toReal_smul
      hem.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)] at key
  refine ⟨by simpa only [ENNReal.toReal_ofReal (mul_nonneg (he _) (hp _ _))] using! hint, ?_⟩
  simpa only [ENNReal.toReal_ofReal (he _), ENNReal.toReal_ofReal (mul_nonneg (he _) (hp _ _)),
    smul_eq_mul, mul_comm (e _ * p _ _), mul_comm (e _) (a _ ^ 2)] using key

/-- The product in `sq_integral_mul_mul_density_le_mul_variance` is integrable. -/
theorem integrable_mul_mul_density :
    Integrable (fun z => a z.1 * W z * L z * (e z.1 * p z.1 z.2)) (P.prod ν) :=
  (density_facts hem he hei hpm hp h1 ham ha hW h0 hi hV hL).1

/-- **The Cauchy–Schwarz inequality with a conditionally centred factor, for densities.** The pair
`(δ, y)` has the density `e δ * p δ y` with respect to `P.prod ν`, where `p δ` is a probability
density for every `δ` (`h1`). The factor `W` has the conditional mean zero (`h0`) and a conditional
second moment of at most `V` (`hi`, `hV`), and `a` is square integrable with the weight `e`. -/
theorem sq_integral_mul_mul_density_le_mul_variance :
    (∫ z, a z.1 * W z * L z * (e z.1 * p z.1 z.2) ∂P.prod ν) ^ 2 ≤
      V * (∫ δ, a δ ^ 2 * e δ ∂P) *
        Var[L; (P.prod ν).withDensity fun z => ENNReal.ofReal (e z.1 * p z.1 z.2)] :=
  (density_facts hem he hei hpm hp h1 ham ha hW h0 hi hV hL).2

end ProbabilityTheory

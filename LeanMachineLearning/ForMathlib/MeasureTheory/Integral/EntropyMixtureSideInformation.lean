/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyMixtureComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The entropy of a mixture of product densities with side information

Observations `y k`, `k ∈ κ`, are independent given a hidden variable `ξ` and side information `z`,
and the density of `y k` is `a k z · ξ`. The side information has the density `R · ξ` with respect
to a measure `τ`. The density of all data is the mixture
`G z y = ∫ (∏ k, a k z (y k) ξ) * R z ξ ∂μ`. This file compares the integrals of `G * log G` for two
families of densities `a` and `b` and the same side information.

The comparison follows from the one without side information in `EntropyMixtureComparison.lean`. For
a fixed `z` the factor `R z` is a weight of the law of the hidden variable, and the bound there is
for every finite measure. The bounds for the different `z` are then combined with the
Cauchy-Schwarz inequality. Nothing is assumed about the size of `R`. In applications, `z` contains
the design and the output of a Gaussian side channel, whose likelihood is not bounded.

## Main results

* `MeasureTheory.abs_integral_integral_pi_mixture_mul_log_sub_le`: the comparison.
* `MeasureTheory.integrable_pi_mixture_weight_mul_log`: `G * log G` is integrable if `R * log R` is.

## References

* No source found for these statements.
-/

public section

open Real Set

namespace MeasureTheory

variable {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ] {τ : Measure Z}
  {μ : Measure Ξ} {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, MeasurableSpace (E k)]
  {ρ : ∀ k, Measure (E k)} [∀ k, IsFiniteMeasure (ρ k)] {a b : ∀ k, Z → E k → Ξ → ℝ}
  {R : Z → Ξ → ℝ} {K : ℝ}

/-- The density of all data is jointly measurable. -/
private theorem measurable_prod_mul_weight
    (ham : ∀ k, Measurable fun p : (Z × E k) × Ξ => a k p.1.1 p.1.2 p.2)
    (hRm : Measurable (Function.uncurry R)) : Measurable fun q : (Z × (∀ k, E k)) × Ξ =>
      (∏ k, a k q.1.1 (q.1.2 k) q.2) * R q.1.1 q.2 :=
  (Finset.measurable_fun_prod _ fun k _ => (ham k).comp
    (f := fun q : (Z × (∀ k, E k)) × Ξ => ((q.1.1, q.1.2 k), q.2)) (by fun_prop)).mul
      (hRm.comp (f := fun q : (Z × (∀ k, E k)) × Ξ => (q.1.1, q.2)) (by fun_prop))

/-- The integral of `G * log G` over the observations is measurable in the side information. -/
private theorem measurable_integral_pi_mixture_weight_mul_log [SFinite μ]
    (ham : ∀ k, Measurable fun p : (Z × E k) × Ξ => a k p.1.1 p.1.2 p.2)
    (hRm : Measurable (Function.uncurry R)) :
    Measurable fun z => ∫ y : (∀ k, E k), (∫ ξ, (∏ k, a k z (y k) ξ) * R z ξ ∂μ) *
      log (∫ ξ, (∏ k, a k z (y k) ξ) * R z ξ ∂μ) ∂Measure.pi ρ := by
  have h : Measurable fun p : Z × (∀ k, E k) => ∫ ξ, (∏ k, a k p.1 (p.2 k) ξ) * R p.1 ξ ∂μ :=
    (measurable_prod_mul_weight ham hRm).integral_prod_right'
  exact (h.mul h.log).integral_prod_right'

omit [Fintype κ] in
/-- The weighted distance of two densities in `L¹` is integrable. -/
private theorem integrable_weight_mul_integral_abs_sub {k : κ}
    (ham : Measurable fun p : (Z × E k) × Ξ => a k p.1.1 p.1.2 p.2)
    (hbm : Measurable fun p : (Z × E k) × Ξ => b k p.1.1 p.1.2 p.2)
    (ha : ∀ z y ξ, a k z y ξ ∈ Icc 0 K) (hb : ∀ z y ξ, b k z y ξ ∈ Icc 0 K)
    (hR : Integrable (Function.uncurry R) (τ.prod μ)) : Integrable (fun q : Z × Ξ =>
      R q.1 q.2 * ∫ y, |a k q.1 y q.2 - b k q.1 y q.2| ∂ρ k) (τ.prod μ) := by
  have hr : Measurable fun q : (Z × Ξ) × E k => ((q.1.1, q.2), q.1.2) := by fun_prop
  have h : Measurable fun q : Z × Ξ => ∫ y, |a k q.1 y q.2 - b k q.1 y q.2| ∂ρ k :=
    (continuous_abs.measurable.comp ((ham.comp hr).sub (hbm.comp hr))).integral_prod_right'
  exact hR.mul_bdd (c := K * (ρ k).real univ) h.aestronglyMeasurable (.of_forall fun q =>
    norm_integral_le_of_norm_le_const (.of_forall fun y => (abs_abs _).trans_le
      (abs_sub_le_of_nonneg_of_le (ha _ _ _).1 (ha _ _ _).2 (hb _ _ _).1 (hb _ _ _).2)))

/-- The comparison for a fixed value of the side information. -/
private theorem abs_integral_pi_mixture_weight_mul_log_sub_le {a b : ∀ k, E k → Ξ → ℝ} {w : Ξ → ℝ}
    (hK : 1 ≤ K) (ham : ∀ k, Measurable (Function.uncurry (a k)))
    (hbm : ∀ k, Measurable (Function.uncurry (b k))) (ha : ∀ k y ξ, a k y ξ ∈ Icc 0 K)
    (hb : ∀ k y ξ, b k y ξ ∈ Icc 0 K) (ha1 : ∀ k ξ, ∫ y, a k y ξ ∂ρ k = 1)
    (hb1 : ∀ k ξ, ∫ y, b k y ξ ∂ρ k = 1) (hw0 : ∀ ξ, 0 ≤ w ξ) (hw : Integrable w μ) :
    |∫ y : (∀ k, E k), (∫ ξ, (∏ k, a k (y k) ξ) * w ξ ∂μ) *
          log (∫ ξ, (∏ k, a k (y k) ξ) * w ξ ∂μ) ∂Measure.pi ρ -
        ∫ y : (∀ k, E k), (∫ ξ, (∏ k, b k (y k) ξ) * w ξ ∂μ) *
          log (∫ ξ, (∏ k, b k (y k) ξ) * w ξ ∂μ) ∂Measure.pi ρ| ≤
      (1 + √K * (1 + log K)) * ∑ k, √((ρ k).real univ) * (√(∫ ξ, w ξ ∂μ) *
        √(∫ ξ, w ξ * ∫ y, |a k y ξ - b k y ξ| ∂ρ k ∂μ)) := by
  have hfin : IsFiniteMeasure (μ.withDensity fun ξ => ENNReal.ofReal (w ξ)) :=
    isFiniteMeasure_withDensity_ofReal hw.2
  have hint (F : Ξ → ℝ) : ∫ ξ, F ξ ∂(μ.withDensity fun ξ => ENNReal.ofReal (w ξ)) =
      ∫ ξ, w ξ * F ξ ∂μ :=
    TauCeti.MeasureTheory.integral_withDensity_ofReal hw.aemeasurable (.of_forall hw0) F
  have hu : (μ.withDensity fun ξ => ENNReal.ofReal (w ξ)).real univ = ∫ ξ, w ξ ∂μ := by
    simpa using hint fun _ => 1
  have h := abs_integral_pi_mixture_mul_log_sub_le (ρ := ρ) hK
    (μ := μ.withDensity fun ξ => ENNReal.ofReal (w ξ)) ham hbm ha hb ha1 hb1
  simpa only [hint, hu, mul_comm (w _) (∏ _, _)] using h

/-- **The entropy of a mixture of product densities with side information is continuous in the
densities.** Given the hidden variable `ξ` and the side information `z`, the observations `y k` are
independent with densities `a k z · ξ ≤ K` with respect to `ρ k`. The side information has the
density `R · ξ ≥ 0` with respect to `τ`, and `R` is integrable. If the densities `a k` are replaced
by `b k ≤ K`, then the integral of `G * log G` for the density `G` of all data changes by at most a
constant times the sum over `k` of the square roots of the mean distances of `a k` and `b k` in
`L¹`. The mean is over the joint law of `z` and `ξ`, which has the density `R`. -/
theorem abs_integral_integral_pi_mixture_mul_log_sub_le [SFinite τ] [SFinite μ] (hK : 1 ≤ K)
    (ham : ∀ k, Measurable fun p : (Z × E k) × Ξ => a k p.1.1 p.1.2 p.2)
    (hbm : ∀ k, Measurable fun p : (Z × E k) × Ξ => b k p.1.1 p.1.2 p.2)
    (ha : ∀ k z y ξ, a k z y ξ ∈ Icc 0 K) (hb : ∀ k z y ξ, b k z y ξ ∈ Icc 0 K)
    (ha1 : ∀ k z ξ, ∫ y, a k z y ξ ∂ρ k = 1) (hb1 : ∀ k z ξ, ∫ y, b k z y ξ ∂ρ k = 1)
    (hRm : Measurable (Function.uncurry R)) (hR0 : ∀ z ξ, 0 ≤ R z ξ)
    (hR : Integrable (Function.uncurry R) (τ.prod μ)) :
    |∫ z, ∫ y : (∀ k, E k), (∫ ξ, (∏ k, a k z (y k) ξ) * R z ξ ∂μ) *
          log (∫ ξ, (∏ k, a k z (y k) ξ) * R z ξ ∂μ) ∂Measure.pi ρ ∂τ -
        ∫ z, ∫ y : (∀ k, E k), (∫ ξ, (∏ k, b k z (y k) ξ) * R z ξ ∂μ) *
          log (∫ ξ, (∏ k, b k z (y k) ξ) * R z ξ ∂μ) ∂Measure.pi ρ ∂τ| ≤
      (1 + √K * (1 + log K)) * ∑ k, √((ρ k).real univ) * (√(∫ z, ∫ ξ, R z ξ ∂μ ∂τ) *
        √(∫ z, ∫ ξ, R z ξ * ∫ y, |a k z y ξ - b k z y ξ| ∂ρ k ∂μ ∂τ)) := by
  have hT (k : κ) := integrable_weight_mul_integral_abs_sub (ρ := ρ) (ham k) (hbm k) (ha k) (hb k)
    hR
  have hS0 (z : Z) : 0 ≤ ∫ ξ, R z ξ ∂μ := integral_nonneg (hR0 z)
  have hT0 (k : κ) (z : Z) : 0 ≤ ∫ ξ, R z ξ * ∫ y, |a k z y ξ - b k z y ξ| ∂ρ k ∂μ :=
    integral_nonneg fun ξ => mul_nonneg (hR0 z ξ) (integral_nonneg fun _ => abs_nonneg _)
  have hi (k : κ) : Integrable (fun z => √((ρ k).real univ) * (√(∫ ξ, R z ξ ∂μ) *
      √(∫ ξ, R z ξ * ∫ y, |a k z y ξ - b k z y ξ| ∂ρ k ∂μ))) τ :=
    ((memLp_two_sqrt_of_integrable hR.integral_prod_left (.of_forall hS0)).integrable_mul
      (memLp_two_sqrt_of_integrable (hT k).integral_prod_left (.of_forall (hT0 k)))).const_mul _
  rw [← norm_eq_abs]
  refine ((measurable_integral_pi_mixture_weight_mul_log ham
    hRm).aestronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le
      (measurable_integral_pi_mixture_weight_mul_log hbm hRm).aestronglyMeasurable
      ((integrable_finsetSum Finset.univ fun k _ => hi k).const_mul (1 + √K * (1 + log K)))
      ?_).trans ?_
  · filter_upwards [hR.prod_right_ae] with z hz
    exact abs_integral_pi_mixture_weight_mul_log_sub_le hK
      (fun k => (ham k).comp (f := fun p : E k × Ξ => ((z, p.1), p.2)) (by fun_prop))
      (fun k => (hbm k).comp (f := fun p : E k × Ξ => ((z, p.1), p.2)) (by fun_prop))
      (fun k => ha k z) (fun k => hb k z) (fun k => ha1 k z) (fun k => hb1 k z) (hR0 z) hz
  · have hc : 0 ≤ 1 + √K * (1 + log K) := by
      have := log_nonneg hK
      positivity
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hc
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sqrt_mul_sqrt_le_of_integrable
      hR.integral_prod_left (hT k).integral_prod_left (.of_forall hS0) (.of_forall (hT0 k)))
        (sqrt_nonneg _)

/-- **The integrand `G * log G` of a mixture with side information is integrable** if the densities
of the observations are bounded, and if the density `R` of the side information and `R * log R` are
integrable. -/
theorem integrable_pi_mixture_weight_mul_log [IsFiniteMeasure τ] [IsFiniteMeasure μ]
    (ham : ∀ k, Measurable fun p : (Z × E k) × Ξ => a k p.1.1 p.1.2 p.2)
    (ha : ∀ k z y ξ, a k z y ξ ∈ Icc 0 K) (hRm : Measurable (Function.uncurry R))
    (hR0 : ∀ z ξ, 0 ≤ R z ξ) (hR : Integrable (Function.uncurry R) (τ.prod μ))
    (hRL : Integrable (fun q : Z × Ξ => R q.1 q.2 * log (R q.1 q.2)) (τ.prod μ)) :
    Integrable (fun p : Z × (∀ k, E k) => (∫ ξ, (∏ k, a k p.1 (p.2 k) ξ) * R p.1 ξ ∂μ) *
      log (∫ ξ, (∏ k, a k p.1 (p.2 k) ξ) * R p.1 ξ ∂μ)) (τ.prod (Measure.pi ρ)) := by
  have hm := measurable_prod_mul_weight ham hRm
  have hP (z : Z) (y : ∀ k, E k) (ξ : Ξ) : ∏ k, a k z (y k) ξ ∈ Icc 0 (K ^ Fintype.card κ) :=
    ⟨Finset.prod_nonneg fun k _ => (ha _ _ _ _).1, (Finset.prod_le_prod₀
      (fun k _ => (ha _ _ _ _).1) fun k _ => (ha _ _ _ _).2).trans_eq (by simp)⟩
  -- an integrable function of `z` and `ξ` is integrable over all data
  have hT {F : Z × Ξ → ℝ} (hF : Integrable F (τ.prod μ)) :
      Integrable (fun q : (Z × (∀ k, E k)) × Ξ => F (q.1.1, q.2))
        ((τ.prod (Measure.pi ρ)).prod μ) :=
    (measurePreserving_prodRightComm τ (Measure.pi ρ) μ).integrable_comp_of_integrable
      (hF.comp_fst (Measure.pi ρ))
  refine Measure.integrable_marginal_mul_log_left (τ.prod (Measure.pi ρ)) μ
    (g := fun q : (Z × (∀ k, E k)) × Ξ => (∏ k, a k q.1.1 (q.1.2 k) q.2) * R q.1.1 q.2) ?_ ?_
  · refine ((hT hR).norm.const_mul (K ^ Fintype.card κ)).mono' hm.aestronglyMeasurable
      (.of_forall fun q => ?_)
    rw [norm_mul, norm_of_nonneg (hP _ _ _).1]
    exact mul_le_mul_of_nonneg_right (hP _ _ _).2 (norm_nonneg _)
  · refine (((hT hRL).norm.const_mul (K ^ Fintype.card κ)).add
      ((hT hR).const_mul (1 + (K ^ Fintype.card κ) ^ 2))).mono' (hm.mul hm.log).aestronglyMeasurable
        (.of_forall fun q => ?_)
    obtain ⟨h0, h1⟩ := hP q.1.1 q.1.2 q.2
    rw [mul_log_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [norm_mul, norm_of_nonneg (hR0 _ _)]
      exact mul_le_mul_of_nonneg_right ((abs_mul_log_le_one_add_sq _).trans
        (add_le_add_right (pow_le_pow_left₀ h0 h1 2) 1)) (hR0 _ _)

end MeasureTheory

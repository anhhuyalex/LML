/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Differences of squares of Gaussian variables

Let `U` and `V` be centered jointly Gaussian with equal variances. Then `U - V` and `U + V` are
independent, so `U² - V²` is a product of two independent Gaussian variables. This gives its law and
its exponential moments. The formula for a general quadratic form of a Gaussian vector, with a
determinant, is `integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_pi_gaussianReal`.

* `ProbabilityTheory.integrable_and_integral_exp_mul_mul_gaussianReal_prod`: the product of two
  independent Gaussian variables.
* `ProbabilityTheory.HasGaussianLaw.map_sq_sub_sq`,
  `ProbabilityTheory.HasGaussianLaw.integrable_and_mgf_sq_sub_sq`: the law of `U² - V²` and its
  exponential moments.
* `ProbabilityTheory.iIndepFun.cgf_sum_sq_inner_sub_sq_inner`,
  `ProbabilityTheory.iIndepFun.cgf_sum_sq_inner_sub_sq_inner_le`: the squared lengths of the images
  of two vectors under a Gaussian random projection.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.26.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-- **The exponential moment of the product of two independent centered Gaussian variables** with
variances `v` and `w`: `𝔼 exp (t x y) = (1 - t² v w)^{-1/2}` for `t² v w < 1`. -/
theorem integrable_and_integral_exp_mul_mul_gaussianReal_prod {v w : ℝ≥0} {t : ℝ}
    (ht : t ^ 2 * (v * w) < 1) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)))
        ((gaussianReal 0 v).prod (gaussianReal 0 w)) ∧
      ∫ p : ℝ × ℝ, Real.exp (t * (p.1 * p.2)) ∂(gaussianReal 0 v).prod (gaussianReal 0 w) =
        (√(1 - t ^ 2 * (v * w)))⁻¹ := by
  have hin (x : ℝ) := integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero (v := w) (l := 0)
    (by simp) (t * x)
  have hin1 (x : ℝ) : Integrable (fun y ↦ Real.exp (t * (x * y))) (gaussianReal 0 w) := by
    simpa [mul_assoc] using (hin x).1
  have hin2 (x : ℝ) : ∫ y, Real.exp (t * (x * y)) ∂gaussianReal 0 w =
      Real.exp (t ^ 2 * w / 2 * x ^ 2) := by
    have h := (hin x).2
    simp only [zero_mul, zero_add, mul_zero, sub_zero, Real.sqrt_one, inv_one, one_mul, mul_one,
      mul_assoc] at h
    rw [h]
    ring_nf
  have hout := integrable_and_integral_exp_mul_sq_add_mul_gaussianReal_zero (v := v)
    (l := t ^ 2 * w / 2) (by linarith) 0
  simp only [zero_mul, add_zero] at hout
  have hi : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)))
      ((gaussianReal 0 v).prod (gaussianReal 0 w)) := by
    refine (integrable_prod_iff (by fun_prop)).2 ⟨.of_forall hin1, ?_⟩
    simpa only [Real.norm_eq_abs, Real.abs_exp, hin2] using hout.1
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp only [hin2]
  rw [hout.2]
  simp
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ} {t : ℝ}

/-- **The difference and the sum of two centered jointly Gaussian variables with equal variances are
independent**, with variances `2 (Var U ∓ cov (U, V))`. -/
theorem HasGaussianLaw.map_sub_add_eq_prod (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : P[U] = 0) (hV : P[V] = 0) (hUV : Var[U; P] = Var[V; P]) :
    P.map (fun ω ↦ (U ω - V ω, U ω + V ω)) =
      (gaussianReal 0 (2 * (Var[U; P] - cov[U, V; P])).toNNReal).prod
        (gaussianReal 0 (2 * (Var[U; P] + cov[U, V; P])).toNNReal) := by
  have := h.isProbabilityMeasure
  have hU2 : MemLp U 2 P := h.fst.memLp_two
  have hV2 : MemLp V 2 P := h.snd.memLp_two
  have hpair : HasGaussianLaw (fun ω ↦ ((U - V) ω, (U + V) ω)) P :=
    h.map ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcov : cov[U - V, U + V; P] = 0 := by
    rw [covariance_sub_left hU2 hV2 (hU2.add hV2), covariance_add_right hU2 hU2 hV2,
      covariance_add_right hV2 hU2 hV2, covariance_comm V U]
    rw [covariance_self hU2.aemeasurable, covariance_self hV2.aemeasurable, hUV]
    ring
  have hm1 : P[U - V] = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hU2.integrable one_le_two) (hV2.integrable one_le_two), hU, hV, sub_zero]
  have hm2 : P[U + V] = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (hU2.integrable one_le_two) (hV2.integrable one_le_two), hU, hV, add_zero]
  have hv1 : Var[U - V; P] = 2 * (Var[U; P] - cov[U, V; P]) := by
    rw [variance_sub hU2 hV2, ← hUV]
    ring
  have hv2 : Var[U + V; P] = 2 * (Var[U; P] + cov[U, V; P]) := by
    rw [variance_add hU2 hV2, ← hUV]
    ring
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hpair.fst.aemeasurable
    hpair.snd.aemeasurable).1 (hpair.indepFun_of_covariance_eq_zero hcov)
  rw [hpair.fst.map_eq_gaussianReal, hpair.snd.map_eq_gaussianReal, hm1, hm2] at hprod
  rw [hv1, hv2] at hprod
  exact hprod

/-- For equal variances, the covariance lies between `-Var U` and `Var U`. -/
private theorem HasGaussianLaw.abs_covariance_le_of_variance_eq
    (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P) (hUV : Var[U; P] = Var[V; P]) :
    0 ≤ Var[U; P] - cov[U, V; P] ∧ 0 ≤ Var[U; P] + cov[U, V; P] := by
  have := h.isProbabilityMeasure
  have hU2 : MemLp U 2 P := h.fst.memLp_two
  have hV2 : MemLp V 2 P := h.snd.memLp_two
  have h1 := variance_nonneg (U - V) P
  have h2 := variance_nonneg (U + V) P
  rw [variance_sub hU2 hV2] at h1
  rw [variance_add hU2 hV2] at h2
  constructor <;> linarith

/-- **The exponential moment of the difference of the squares** of two centered jointly Gaussian
variables with equal variances: `𝔼 exp (t (U² - V²)) = (1 - 4 t² (Var(U)² - cov(U, V)²))^{-1/2}`. -/
theorem HasGaussianLaw.integrable_and_mgf_sq_sub_sq (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : P[U] = 0) (hV : P[V] = 0) (hUV : Var[U; P] = Var[V; P])
    (ht : 4 * t ^ 2 * (Var[U; P] ^ 2 - cov[U, V; P] ^ 2) < 1) :
    Integrable (fun ω ↦ Real.exp (t * (U ω ^ 2 - V ω ^ 2))) P ∧
      mgf (fun ω ↦ U ω ^ 2 - V ω ^ 2) P t =
        (√(1 - 4 * t ^ 2 * (Var[U; P] ^ 2 - cov[U, V; P] ^ 2)))⁻¹ := by
  obtain ⟨h1, h2⟩ := h.abs_covariance_le_of_variance_eq hUV
  have hvar : t ^ 2 * (((2 * (Var[U; P] - cov[U, V; P])).toNNReal : ℝ) *
      (2 * (Var[U; P] + cov[U, V; P])).toNNReal) =
      4 * t ^ 2 * (Var[U; P] ^ 2 - cov[U, V; P] ^ 2) := by
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
    ring
  have key := integrable_and_integral_exp_mul_mul_gaussianReal_prod (hvar.trans_lt ht)
  have hm : AEMeasurable (fun ω ↦ (U ω - V ω, U ω + V ω)) P :=
    (h.fst.aemeasurable.sub h.snd.aemeasurable).prodMk (h.fst.aemeasurable.add h.snd.aemeasurable)
  have hc : Continuous fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)) := by fun_prop
  rw [← h.map_sub_add_eq_prod hU hV hUV, integrable_map_measure hc.aestronglyMeasurable hm,
    integral_map hm hc.aestronglyMeasurable, hvar] at key
  have he (ω : Ω) : t * ((U ω - V ω) * (U ω + V ω)) = t * (U ω ^ 2 - V ω ^ 2) := by ring
  simpa only [mgf, Function.comp_def, he] using key

/-- The difference of the squares as the product of two independent standard Gaussian variables. -/
private theorem HasGaussianLaw.map_sq_sub_sq_eq_map_mul
    (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : P[U] = 0) (hV : P[V] = 0) (hUV : Var[U; P] = Var[V; P]) :
    P.map (fun ω ↦ U ω ^ 2 - V ω ^ 2) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun p ↦ 2 * √(Var[U; P] ^ 2 - cov[U, V; P] ^ 2) * (p.1 * p.2) := by
  obtain ⟨h1, h2⟩ := h.abs_covariance_le_of_variance_eq hUV
  have hm : AEMeasurable (fun ω ↦ (U ω - V ω, U ω + V ω)) P :=
    (h.fst.aemeasurable.sub h.snd.aemeasurable).prodMk (h.fst.aemeasurable.add h.snd.aemeasurable)
  have hmul : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2 := by fun_prop
  have hL : P.map (fun ω ↦ U ω ^ 2 - V ω ^ 2) =
      (P.map (fun ω ↦ (U ω - V ω, U ω + V ω))).map fun p ↦ p.1 * p.2 := by
    rw [AEMeasurable.map_map_of_aemeasurable hmul.aemeasurable hm]
    congr 1 with ω
    simp only [Function.comp_apply]
    ring
  have hprod (v w : ℝ≥0) : (gaussianReal 0 v).prod (gaussianReal 0 w) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map (√v * ·) (√w * ·)) := by
    rw [gaussianReal_zero_eq_map_sqrt_mul v, gaussianReal_zero_eq_map_sqrt_mul w,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [hL, h.map_sub_add_eq_prod hU hV hUV, hprod, Measure.map_map hmul (by fun_prop)]
  congr 1 with p
  have h3 : √(Var[U; P] ^ 2 - cov[U, V; P] ^ 2) =
      √(Var[U; P] - cov[U, V; P]) * √(Var[U; P] + cov[U, V; P]) := by
    rw [← Real.sqrt_mul h1]
    ring_nf
  have h4 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  have h5 {x : ℝ} (hx : 0 ≤ x) : √((2 * x).toNNReal : ℝ) = √2 * √x := by
    rw [Real.coe_toNNReal _ (by linarith), Real.sqrt_mul zero_le_two]
  rw [h5 h1, h5 h2, h3]
  linear_combination √(Var[U; P] - cov[U, V; P]) * √(Var[U; P] + cov[U, V; P]) * p.1 * p.2 * h4

/-- **The law of the difference of the squares** of two centered jointly Gaussian variables with
equal variances: `U² - V²` has the law of `√(Var(U)² - cov(U, V)²) (x² - y²)` for independent
standard Gaussian variables `x` and `y`. -/
theorem HasGaussianLaw.map_sq_sub_sq (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU : P[U] = 0) (hV : P[V] = 0) (hUV : Var[U; P] = Var[V; P]) :
    P.map (fun ω ↦ U ω ^ 2 - V ω ^ 2) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun p ↦ √(Var[U; P] ^ 2 - cov[U, V; P] ^ 2) * (p.1 ^ 2 - p.2 ^ 2) := by
  set c := √(Var[U; P] ^ 2 - cov[U, V; P] ^ 2)
  set Q : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1) with hQ
  have hg : HasGaussianLaw (fun p : ℝ × ℝ ↦ (p.1, p.2)) Q := IsGaussian.hasGaussianLaw_id
  have hfst : MeasurePreserving Prod.fst Q (gaussianReal 0 1) := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd Q (gaussianReal 0 1) := measurePreserving_snd
  have h1 : ∫ p, p.1 ∂Q = 0 := by
    exact (hfst.hasLaw.integral_eq).trans integral_id_gaussianReal
  have h2 : ∫ p, p.2 ∂Q = 0 := by
    exact (hsnd.hasLaw.integral_eq).trans integral_id_gaussianReal
  have hv1 : Var[fun p : ℝ × ℝ ↦ p.1; Q] = 1 := by
    rw [hfst.hasLaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hv2 : Var[fun p : ℝ × ℝ ↦ p.2; Q] = 1 := by
    rw [hsnd.hasLaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hc0 : cov[fun p : ℝ × ℝ ↦ p.1, fun p ↦ p.2; Q] = 0 :=
    (indepFun_prod measurable_id measurable_id).covariance_eq_zero hg.fst.memLp_two
      hg.snd.memLp_two
  have hQ2 := hg.map_sq_sub_sq_eq_map_mul h1 h2 (hv1.trans hv2.symm)
  rw [hv1, hc0] at hQ2
  have hscale := congrArg (Measure.map (c * ·)) hQ2
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    at hscale
  rw [h.map_sq_sub_sq_eq_map_mul hU hV hUV]
  refine Eq.trans ?_ hscale.symm
  congr 1 with p
  simp only [Function.comp_apply]
  norm_num
  ring

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] {X : ι → Ω → E} {a b : E}

/-- The exponential moment of `⟪a, x⟫² - ⟪b, x⟫²` for a standard Gaussian vector `x` and vectors `a`
and `b` of the same length. -/
theorem integrable_and_mgf_sq_inner_sub_sq_inner_stdGaussian (hab : ‖a‖ = ‖b‖)
    (ht : 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) < 1) :
    Integrable (fun x ↦ Real.exp (t * (⟪a, x⟫ ^ 2 - ⟪b, x⟫ ^ 2))) (stdGaussian E) ∧
      mgf (fun x ↦ ⟪a, x⟫ ^ 2 - ⟪b, x⟫ ^ 2) (stdGaussian E) t =
        (√(1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2)))⁻¹ := by
  have hg : HasGaussianLaw (fun x : E ↦ (⟪a, x⟫, ⟪b, x⟫)) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map ((innerSL ℝ a).prod (innerSL ℝ b))
  have hmean (c : E) : ∫ x, ⟪c, x⟫ ∂stdGaussian E = 0 := by
    simpa using (innerSL ℝ c).integral_comp_id_comm (μ := stdGaussian E) IsGaussian.integrable_id
  have hvar (c : E) : Var[fun x ↦ ⟪c, x⟫; stdGaussian E] = ‖c‖ ^ 2 := by
    rw [← covariance_self (by fun_prop), TauCeti.Probability.covariance_inner_stdGaussian,
      real_inner_self_eq_norm_sq]
  have h := hg.integrable_and_mgf_sq_sub_sq (t := t) (hmean a) (hmean b) (by rw [hvar, hvar, hab])
  rw [hvar, TauCeti.Probability.covariance_inner_stdGaussian, ← pow_mul] at h
  exact h ht

/-- **The cumulant generating function of the difference of the squared lengths of two Gaussian
random projections**: the rows `X i` are independent standard Gaussian vectors, and `a` and `b` have
the same length. -/
theorem iIndepFun.cgf_sum_sq_inner_sub_sq_inner (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stdGaussian E) P) (hab : ‖a‖ = ‖b‖)
    (ht : 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) < 1) :
    cgf (fun ω ↦ ∑ i, (⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2)) P t =
      -(Fintype.card ι / 2) * Real.log (1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2)) := by
  have hstd := integrable_and_mgf_sq_inner_sub_sq_inner_stdGaussian hab ht
  have hone (i : ι) : Integrable (fun ω ↦ Real.exp (t * (⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2))) P ∧
      mgf (fun ω ↦ ⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2) P t =
        (√(1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2)))⁻¹ := by
    have hm := (hlaw i).aemeasurable
    rw [← (hlaw i).map_eq, integrable_map_measure (by fun_prop) hm,
      mgf_map hm (by fun_prop)] at hstd
    exact hstd
  have hind : iIndepFun (fun i ω ↦ ⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2) P :=
    hX.comp (fun _ x ↦ ⟪a, x⟫ ^ 2 - ⟪b, x⟫ ^ 2) fun _ ↦ by fun_prop
  have hsum := hind.cgf_sum₀ (t := t) (s := Finset.univ) (fun i ↦ by
    have := (hlaw i).aemeasurable
    fun_prop) fun i _ ↦ (hone i).1
  simp only [cgf, (hone _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : 0 ≤ 1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) := by linarith
  have hfun : (fun ω ↦ ∑ i, (⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2)) =
      ∑ i, fun ω ↦ ⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2 := by
    ext
    simp
  rw [cgf, hfun, hsum]
  rw [Real.log_inv, Real.log_sqrt hpos]
  ring

/-- **The difference of the squared lengths of two Gaussian random projections is sub-gamma**, with
variance and scale governed by `‖a - b‖`. -/
theorem iIndepFun.cgf_sum_sq_inner_sub_sq_inner_le (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stdGaussian E) P) (hab : ‖a‖ = ‖b‖) (ht0 : 0 ≤ t)
    (ht : 2 * t * ‖a‖ * ‖a - b‖ < 1) :
    cgf (fun ω ↦ ∑ i, (⟪a, X i ω⟫ ^ 2 - ⟪b, X i ω⟫ ^ 2)) P t ≤
      Fintype.card ι / 2 * ((2 * t * ‖a‖ * ‖a - b‖) ^ 2 / (1 - 2 * t * ‖a‖ * ‖a - b‖)) := by
  set s := 2 * t * ‖a‖ * ‖a - b‖ with hs
  have hs0 : 0 ≤ s := by positivity
  have hle : 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) ≤ s ^ 2 := by
    have h1 := norm_sub_sq_real a b
    have h2 : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
    rw [← hab] at h1 h2
    have h3 : ‖a‖ ^ 4 - ⟪a, b⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖a - b‖ ^ 2 := by nlinarith
    calc 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) ≤ 4 * t ^ 2 * (‖a‖ ^ 2 * ‖a - b‖ ^ 2) := by gcongr
      _ = s ^ 2 := by rw [hs]; ring
  have hs1 : s ^ 2 ≤ s := by nlinarith
  rw [hX.cgf_sum_sq_inner_sub_sq_inner hlaw hab (by linarith), neg_mul, ← mul_neg]
  gcongr
  have hpos : 0 < 1 - s := by linarith
  have h1 : 1 - s ≤ 1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) := by linarith
  have h2 : 1 - s ^ 2 ≤ 1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2) := by linarith
  calc -Real.log (1 - 4 * t ^ 2 * (‖a‖ ^ 4 - ⟪a, b⟫ ^ 2)) ≤ -Real.log (1 - s ^ 2) :=
        neg_le_neg (Real.log_le_log (by linarith) h2)
    _ ≤ (1 - s ^ 2)⁻¹ - 1 := by
        linarith [Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - s ^ 2)]
    _ = s ^ 2 / (1 - s ^ 2) := by
        have : 1 - s ^ 2 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ s ^ 2 / (1 - s) := by gcongr

end ProbabilityTheory

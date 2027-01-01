/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelProduct
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelScore
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionallyCentredProduct
import TauCeti.Probability.Moments.Sample.Mean

/-!
# The remainder in the derivative of the free entropy of a generalized linear model

The derivative of the free entropy along the adaptive interpolation contains the mean of
`(ρ - |x| ^ 2 / n) * (∑ k, f'' / f) * log Z` under the joint law of the hidden variables and the
observations. For fixed hidden variables the sum of the scores has the mean zero. So this mean is a
covariance, and it is small if the variance of `log Z` grows at most linearly in the dimension.

The hidden variables may take values in any measurable space, and `log Z` is replaced by any square
integrable function.

## Main results

* `ProbabilityTheory.sq_integral_mul_sum_score_mul_le`: the bound of the covariance.
* `ProbabilityTheory.sq_integral_mul_integral_fderiv_fderiv_glm_le`: the bound for the remainder in
  the derivative of the free entropy.
* `ProbabilityTheory.glmJointLaw`: the joint law of the model, a probability measure by
  `ProbabilityTheory.isProbabilityMeasure_glmJointLaw`.
* `ProbabilityTheory.sq_integral_log_glmPartition_add_one_mul_le`: the bound with the variance of
  `log Z`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix A.5.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ D Y : Type*} [Fintype κ] [MeasurableSpace D] [MeasurableSpace Y] {P : Measure D}
  [SFinite P] {ν : Measure Y} [SigmaFinite ν] {f : Y → ℝ → ℝ} {C M : Y → ℝ}

omit [Fintype κ] in
private theorem measurable_score (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) :
    Measurable fun z : Y × ℝ => deriv (deriv (f z.1)) z.2 / f z.1 z.2 := by
  have h1 := stronglyMeasurable_uncurry_of_hasDerivAt (G' := fun y => deriv (f y))
    hfm.stronglyMeasurable fun y s => ((H y).contDiff.differentiable two_ne_zero s).hasDerivAt
  have h2 := stronglyMeasurable_uncurry_of_hasDerivAt (G' := fun y => deriv (deriv (f y)))
    h1 fun y s => ((H y).contDiff.differentiable_deriv_two s).hasDerivAt
  exact h2.measurable.div hfm

section

variable (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν)
    {e a : D → ℝ} (hem : Measurable e) (he : ∀ δ, 0 ≤ e δ) (hei : Integrable e P)
    (ham : Measurable a) (ha : Integrable (fun δ => a δ ^ 2 * e δ) P) {s : D → κ → ℝ}
    (hs : Measurable s) {L : D × (κ → Y) → ℝ}
    (hL : MemLp L 2 ((P.prod (Measure.pi fun _ => ν)).withDensity
      fun z => ENNReal.ofReal (e z.1 * ∏ k, f (z.2 k) (s z.1 k))))

include hfm H hM h1 hi hem he hei ham ha hs hL

/-- The integrability of the product and the bound of its mean. -/
private theorem sum_score_facts :
    Integrable (fun z : D × (κ → Y) => a z.1 *
      (∑ k, deriv (deriv (f (z.2 k))) (s z.1 k) / f (z.2 k) (s z.1 k)) * L z *
        (e z.1 * ∏ k, f (z.2 k) (s z.1 k))) (P.prod (Measure.pi fun _ => ν)) ∧
      (∫ z : D × (κ → Y), a z.1 * (∑ k, deriv (deriv (f (z.2 k))) (s z.1 k) / f (z.2 k) (s z.1 k)) *
        L z * (e z.1 * ∏ k, f (z.2 k) (s z.1 k)) ∂P.prod (Measure.pi fun _ => ν)) ^ 2 ≤
      (Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) * (∫ δ, a δ ^ 2 * e δ ∂P) *
        Var[L; (P.prod (Measure.pi fun _ => ν)).withDensity
          fun z => ENNReal.ofReal (e z.1 * ∏ k, f (z.2 k) (s z.1 k))] := by
  have hz (k : κ) : Measurable fun z : D × (κ → Y) => (z.2 k, s z.1 k) := by fun_prop
  have hpm : Measurable (Function.uncurry fun (δ : D) (y : κ → Y) => ∏ k, f (y k) (s δ k)) :=
    Finset.measurable_prod _ fun k _ => hfm.comp (hz k)
  have hW : Measurable fun z : D × (κ → Y) =>
      ∑ k, deriv (deriv (f (z.2 k))) (s z.1 k) / f (z.2 k) (s z.1 k) :=
    Finset.measurable_sum _ fun k _ => (measurable_score hfm H).comp (hz k)
  have h2 (δ : D) := integral_sum_score_mul_prod_eq_zero hfm H hM h1 hi (s δ)
  have h3 (δ : D) := integrable_sq_sum_score_mul_prod hfm H hM h1 hi (s δ)
  have h4 (δ : D) := integral_sq_sum_score_mul_prod_le hfm H hM h1 hi (s δ)
  have h5 (δ : D) : ∫ y : κ → Y, ∏ k, f (y k) (s δ k) ∂(Measure.pi fun _ => ν) = 1 := by
    rw [integral_fintype_prod_eq_prod (fun k y => f y (s δ k))]
    simp [h1]
  have h6 (δ : D) (y : κ → Y) : 0 ≤ ∏ k, f (y k) (s δ k) :=
    Finset.prod_nonneg fun k _ => ((H (y k)).pos _).le
  exact ⟨integrable_mul_mul_density hem he hei hpm h6 h5 ham ha hW h2 h3 h4 hL,
    sq_integral_mul_mul_density_le_mul_variance hem he hei hpm h6 h5 ham ha hW h2 h3 h4 hL⟩

/-- The product in `sq_integral_mul_sum_score_mul_le` is integrable. -/
theorem integrable_mul_sum_score_mul :
    Integrable (fun z : D × (κ → Y) => a z.1 *
      (∑ k, deriv (deriv (f (z.2 k))) (s z.1 k) / f (z.2 k) (s z.1 k)) * L z *
        (e z.1 * ∏ k, f (z.2 k) (s z.1 k))) (P.prod (Measure.pi fun _ => ν)) :=
  (sum_score_facts hfm H hM h1 hi hem he hei ham ha hs hL).1

/-- **The covariance of the second-order scores and a function of the model.** The hidden variables
`δ` have the density `e` with respect to `P`, and for fixed `δ` the observations are independent
with the densities `f · (s δ k)`. Then the square of the mean of
`a δ * (∑ k, f'' / f) * L` is at most the number of observations times `∫ (1 + C) ^ 2 * M` times
the second moment of `a` times the variance of `L`, for every square integrable function `L` of the
hidden variables and the observations. -/
theorem sq_integral_mul_sum_score_mul_le :
    (∫ z : D × (κ → Y), a z.1 * (∑ k, deriv (deriv (f (z.2 k))) (s z.1 k) / f (z.2 k) (s z.1 k)) *
        L z * (e z.1 * ∏ k, f (z.2 k) (s z.1 k)) ∂P.prod (Measure.pi fun _ => ν)) ^ 2 ≤
      (Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) * (∫ δ, a δ ^ 2 * e δ ∂P) *
        Var[L; (P.prod (Measure.pi fun _ => ν)).withDensity
          fun z => ENNReal.ofReal (e z.1 * ∏ k, f (z.2 k) (s z.1 k))] :=
  (sum_score_facts hfm H hM h1 hi hem he hei ham ha hs hL).2

end

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

variable (ν f μ) in
/-- **The joint law of the interpolating model**: the Gaussian parameters, the hidden variables and
the observations have the likelihood `glmProductLikelihood f` as density with respect to the
product of the standard Gaussian law, the prior and the reference measure of the observations. -/
noncomputable def glmJointLaw (φ c d σ : ℝ) :
    Measure ((((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y)) :=
  (Measure.prod (Measure.prod γ 𝒫) (Measure.pi fun _ => ν)).withDensity fun z => ENNReal.ofReal
    (glmProductLikelihood f z.2 (glmStatistic z.1.2.1 z.1.2.2 (glmParam φ c d σ z.1.1)))

omit [IsProbabilityMeasure μ] [SigmaFinite ν] in
theorem glmJointLaw_def (φ c d σ : ℝ) : glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ =
    (Measure.prod (Measure.prod γ 𝒫) (Measure.pi fun _ => ν)).withDensity fun z => ENNReal.ofReal
      (glmProductLikelihood f z.2 (glmStatistic z.1.2.1 z.1.2.2 (glmParam φ c d σ z.1.1))) := (rfl)

/-- **The density of the side channel has the mean one** for every value of the hidden variables. -/
theorem integral_exp_glmStatistic_snd (x : ι → ℝ) (w : κ → ℝ) (φ c d σ : ℝ) :
    ∫ g, exp (glmStatistic x w (glmParam φ c d σ g)).2 ∂γ = 1 := by
  have h (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) : exp (glmStatistic x w (glmParam φ c d σ g)).2 =
      exp (-(d ^ 2 * (∑ i, x i ^ 2) / 2)) *
        exp (∑ j, Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun i => d * x i) j * g j) := by
    rw [← exp_add, glmStatistic_apply]
    simp only [glmParam_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [neg_add_eq_sub]
    simp only [mul_right_comm]
  simp only [h]
  rw [integral_const_mul, integral_exp_sum_mul_gaussianReal, ← exp_add, exp_eq_one_iff]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.sum_div,
    ← Finset.mul_sum]
  simp

/-- An integral over the hidden variables and the Gaussian parameters with the density of the side
channel is an integral over the hidden variables. -/
private theorem integrable_and_integral_mul_exp_glmStatistic_snd {F : (ι → ℝ) × (κ → ℝ) → ℝ}
    (hF : Integrable F 𝒫) (φ c d σ : ℝ) :
    Integrable (fun δ => F δ.2 * exp (glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1)).2)
      (Measure.prod γ 𝒫) ∧
    ∫ δ, F δ.2 * exp (glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1)).2 ∂Measure.prod γ 𝒫 =
      ∫ ξ, F ξ ∂𝒫 := by
  have h1 (ξ : (ι → ℝ) × (κ → ℝ)) := integral_exp_glmStatistic_snd ξ.1 ξ.2 φ c d σ
  have hm : AEStronglyMeasurable
      (fun δ => F δ.2 * exp (glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1)).2)
      (Measure.prod γ 𝒫) := by
    refine hF.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable ?_)
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  have hi : Integrable
      (fun δ => F δ.2 * exp (glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1)).2)
      (Measure.prod γ 𝒫) := by
    refine (integrable_prod_iff' hm).2 ⟨.of_forall fun ξ => ?_, hF.norm.congr (.of_forall ?_)⟩
    · exact (Integrable.of_integral_ne_zero ((h1 ξ).trans_ne one_ne_zero)).const_mul (F ξ)
    · intro ξ
      simp only [norm_mul, integral_const_mul, norm_of_nonneg (exp_pos _).le, h1, mul_one]
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp only [integral_const_mul, h1, mul_one]

/-- The mean square of the deviation of `|x| ^ 2 / n` from its mean, for a signal `x` with
independent coordinates. -/
private theorem integrable_and_integral_sq_sub_inv_card_mul_sum [Nonempty ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) =>
      (∫ x, x ^ 2 ∂μ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) ^ 2) 𝒫 ∧
    ∫ ξ, (∫ x, x ^ 2 ∂μ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) ^ 2 ∂𝒫 =
      (Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ] := by
  have h2 : MemLp (fun x : ℝ => x ^ 2) 2 μ :=
    .of_bound (by fun_prop) (B ^ 2) (hB.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hv := TauCeti.variance_finiteMean_pi (ι := ι) h2
  have hL := h2.finiteMean_pi (ι := ι)
  have he := TauCeti.integral_finiteMean_pi (ι := ι) (h2.integrable one_le_two)
  rw [variance_eq_integral hL.aestronglyMeasurable.aemeasurable, he] at hv
  have hi := (hL.sub (memLp_const (∫ x, x ^ 2 ∂μ))).integrable_sq
  simp only [Pi.sub_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul] at hv hi
  simp only [sub_sq_comm (∫ x, x ^ 2 ∂μ)]
  refine ⟨hi.comp_fst _, ?_⟩
  rw [← hv]
  exact (integral_fun_fst (μ := Measure.pi fun _ : ι => μ)
    (ν := Measure.pi fun _ : κ => gaussianReal 0 1) fun x : ι → ℝ =>
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, x i ^ 2 - ∫ x, x ^ 2 ∂μ) ^ 2).trans (by simp)

/-- **The remainder in the derivative of the free entropy.** The first factor of the integrand is a
square integrable function `L` of the Gaussian parameters and the observations, for example
`log Z + 1`. The second one is the mean of `(ρ - |x| ^ 2 / n) * ∑ k, ∂ₖ² h` over the hidden
variables, where `ρ` is the second moment of `μ`. Then the square of the integral of the product is
at most `(|κ| / n) * ∫ (1 + C) ^ 2 * M * Var (x ^ 2)` times the variance of `L` under the joint law
of the hidden variables and the observations. -/
theorem sq_integral_mul_integral_fderiv_fderiv_glm_le [DecidableEq κ] [Nonempty ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν)
    (φ c d σ : ℝ) {L : ((κ × ι) ⊕ κ ⊕ ι → ℝ) → (κ → Y) → ℝ}
    (hL : MemLp (fun z => L z.1.1 z.2) 2 (glmJointLaw ν f μ φ c d σ)) :
    (∫ y : κ → Y, ∫ g, L g y * (∫ ξ, (∫ x, x ^ 2 ∂μ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) *
        ∑ k, fderiv ℝ (fderiv ℝ (glmProductLikelihood f y))
          (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g)) (Pi.single k 1, 0) (Pi.single k 1, 0)
          ∂𝒫) ∂γ ∂Measure.pi fun _ => ν) ^ 2 ≤
      (Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) *
        ((Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ]) *
        Var[fun z => L z.1.1 z.2; glmJointLaw ν f μ φ c d σ] := by
  have hc : Continuous fun δ : ((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ)) =>
      glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1) := by
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  have he := integrable_and_integral_mul_exp_glmStatistic_snd (κ := κ) (ι := ι) (μ := μ)
    (integrable_const 1) φ c d σ
  simp only [one_mul] at he
  have ha := integrable_and_integral_sq_sub_inv_card_mul_sum (κ := κ) (ι := ι) hB
  have hae := integrable_and_integral_mul_exp_glmStatistic_snd ha.1 φ c d σ
  rw [ha.2] at hae
  have ham : Measurable fun δ : ((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ)) =>
      ∫ x, x ^ 2 ∂μ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, δ.2.1 i ^ 2 := by fun_prop
  simp only [glmJointLaw_def, glmProductLikelihood_def, mul_comm (∏ _, _) (exp _)] at hL ⊢
  have hI := integrable_mul_sum_score_mul hfm H hM h1 hi hc.snd.rexp.measurable
    (fun _ => (exp_pos _).le) he.1 ham hae.1 hc.fst.measurable hL
  have key := sq_integral_mul_sum_score_mul_le hfm H hM h1 hi hc.snd.rexp.measurable
    (fun _ => (exp_pos _).le) he.1 ham hae.1 hc.fst.measurable hL
  rw [hae.2, integral_prod_symm _ hI] at key
  refine (congrArg (· ^ 2) (integral_congr_ae ?_)).trans_le key
  filter_upwards [hI.prod_left_ae] with y hy
  rw [integral_prod _ hy]
  refine integral_congr_ae (.of_forall fun g => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h4 (k : κ) := fderiv_fderiv_glmProductLikelihood_single H y
    (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g)) k
  simp only [h4, glmProductLikelihood_def, ← Finset.sum_mul]
  ring

/-- **The joint law of the model is a probability measure** if every `f · s` is a probability
density. -/
theorem isProbabilityMeasure_glmJointLaw (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, 0 ≤ f y s) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c d σ : ℝ) :
    IsProbabilityMeasure (glmJointLaw (κ := κ) (ι := ι) ν f μ φ c d σ) := by
  have hc : Continuous fun δ : ((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ)) =>
      glmStatistic δ.2.1 δ.2.2 (glmParam φ c d σ δ.1) := by
    simp only [glmStatistic_apply, glmParam_def]
    fun_prop
  have he := integrable_and_integral_mul_exp_glmStatistic_snd (κ := κ) (ι := ι) (μ := μ)
    (integrable_const 1) φ c d σ
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at he
  have hp (s : κ → ℝ) : ∫⁻ y : κ → Y, ENNReal.ofReal (∏ k, f (y k) (s k))
      ∂(Measure.pi fun _ => ν) = 1 := by
    have h2 : ∫ y : κ → Y, ∏ k, f (y k) (s k) ∂(Measure.pi fun _ => ν) = 1 := by
      rw [integral_fintype_prod_eq_prod (fun k y => f y (s k))]
      simp [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h2.trans_ne one_ne_zero))
      (.of_forall fun y => Finset.prod_nonneg fun k _ => hf _ _), h2, ENNReal.ofReal_one]
  have hm : Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      ENNReal.ofReal (glmProductLikelihood f z.2
        (glmStatistic z.1.2.1 z.1.2.2 (glmParam φ c d σ z.1.1))) :=
    ((measurable_glmProductLikelihood hfm).comp
      (measurable_snd.prodMk (hc.measurable.comp measurable_fst))).ennreal_ofReal
  refine ⟨?_⟩
  rw [glmJointLaw_def, withDensity_apply _ .univ, setLIntegral_univ,
    lintegral_prod _ hm.aemeasurable]
  simp only [glmProductLikelihood_def, mul_comm (∏ _, _) (exp _),
    ENNReal.ofReal_mul (exp_pos _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hp, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal he.1 (.of_forall fun _ => (exp_pos _).le), he.2,
    ENNReal.ofReal_one]

/-- **The remainder is controlled by the variance of the logarithm of the partition function.** This
is `sq_integral_mul_integral_fderiv_fderiv_glm_le` for `log Z + 1`, which is the factor in the
derivative of the free entropy. The constant `1` does not change the variance. -/
theorem sq_integral_log_glmPartition_add_one_mul_le [DecidableEq κ] [Nonempty ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν)
    (φ c d σ : ℝ)
    (hL : MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
        (glmJointLaw ν f μ φ c d σ)) :
    (∫ y : κ → Y, ∫ g, (log (glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g)) + 1) *
        (∫ ξ, (∫ x, x ^ 2 ∂μ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) *
          ∑ k, fderiv ℝ (fderiv ℝ (glmProductLikelihood f y))
            (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ g)) (Pi.single k 1, 0) (Pi.single k 1, 0)
            ∂𝒫) ∂γ ∂Measure.pi fun _ => ν) ^ 2 ≤
      (Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) *
        ((Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ]) *
        Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
          log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
          glmJointLaw ν f μ φ c d σ] := by
  have := isProbabilityMeasure_glmJointLaw (κ := κ) (ι := ι) (μ := μ) hfm
    (fun y s => ((H y).pos s).le) h1 φ c d σ
  have key := sq_integral_mul_integral_fderiv_fderiv_glm_le hB hfm H hM h1 hi φ c d σ
    (L := fun g y => log (glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g)) + 1)
    (hL.add (memLp_const 1))
  rwa [variance_add_const hL.aestronglyMeasurable] at key

end ProbabilityTheory

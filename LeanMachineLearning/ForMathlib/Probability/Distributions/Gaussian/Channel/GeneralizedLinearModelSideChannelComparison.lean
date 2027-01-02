/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GaussianSideChannelComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelEndValues

/-!
# Comparison of two generalized linear models with a side channel

The interpolating generalized linear model has the free entropy `glmSideFreeEntropy`. The signal is
also observed through a Gaussian side channel, and the input of the output channel can contain known
and hidden Gaussian noise. This file shows that the free entropy is continuous in the prior and in
the output channel. The coordinates of the two signals are independent copies of a pair `(X, X')`
of square-integrable random variables, and the densities `f` and `g` of the output channels are at
most `K`. Nothing else is assumed about the densities, so they can be zero, as for labels without
noise.

The bound has two terms. The first is a constant times the number of observations times the square
root of the mean distance in `L¹` of the densities of one observation. It is the bound for the model
without a side channel. The second is the contribution of the side channel, and it is small if `X`
and `X'` are close in `L²`.

## Main results

* `ProbabilityTheory.integrable_mul_log_glm_product_of_le`: the free entropy is an absolutely
  convergent integral.
* `ProbabilityTheory.abs_glmSideFreeEntropy_map_sub_le`: the comparison.

## References

* No source found for these statements. The general comparison is in
  `GaussianSideChannelComparison.lean`, and the model without a side channel is in
  `GeneralizedLinearModelComparison.lean`.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ → ℝ} {K : ℝ}
  {κ ι : Type*} [Fintype κ] [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X X' : Ω → ℝ}

/-- The law of the design and the known noise. -/
local notation "𝒯" => Measure.prod (Measure.pi fun _ : κ × ι => gaussianReal 0 1)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The law of the variables that give the signal, and of the hidden noise. -/
local notation "𝒬" => Measure.prod (Measure.pi fun _ : ι => P)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The input of the observation `k` for the signal `X (ω i)`. -/
local notation "input[" X "," φ "," c "," σ "]" => fun k
    (t : (κ × ι → ℝ) × (κ → ℝ)) (ω : (ι → Ω) × (κ → ℝ)) =>
  ∑ i, φ * Prod.fst t (k, i) * X (Prod.fst ω i) + c * Prod.snd t k + σ * Prod.snd ω k

omit [Fintype κ] in
/-- The density of the observation `k` is a measurable function of all variables. -/
private theorem measurable_density_input (hfm : Measurable (Function.uncurry f)) (hX : Measurable X)
    (φ c σ : ℝ) (k : κ) :
    Measurable fun p : (((κ × ι → ℝ) × (κ → ℝ)) × Y) × ((ι → Ω) × (κ → ℝ)) =>
      f p.1.2 (input[X, φ, c, σ] k p.1.1 p.2) :=
  hfm.comp (f := fun p : (((κ × ι → ℝ) × (κ → ℝ)) × Y) × ((ι → Ω) × (κ → ℝ)) =>
    (p.1.2, input[X, φ, c, σ] k p.1.1 p.2)) (by fun_prop)

/-- The design, the known noise and the noise of the side channel are independent. -/
private theorem measurePreserving_split_noise :
    MeasurePreserving (fun b : (κ × ι) ⊕ κ ⊕ ι → ℝ =>
        ((fun j => b (.inl j), fun k => b (.inr (.inl k))), fun i => b (.inr (.inr i))))
      (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.prod 𝒯 (Measure.pi fun _ : ι => gaussianReal 0 1)) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp (((MeasurePreserving.id _).prod
    (measurePreserving_sumPiEquivProdPi (ι := κ) (ι' := ι) fun _ => gaussianReal 0 1)).comp
      (measurePreserving_sumPiEquivProdPi (ι := κ × ι) (ι' := κ ⊕ ι) fun _ => gaussianReal 0 1))

/-- The density of all data if the coordinates of the signal are given as random variables. -/
private theorem glmPartition_map (hfm : Measurable (Function.uncurry f)) (hX : Measurable X)
    (φ c d σ : ℝ) (y : κ → Y) (b : (κ × ι) ⊕ κ ⊕ ι → ℝ) :
    glmPartition (P.map X) (glmProductLikelihood f y) (glmParam φ c d σ b) =
      ∫ ω, (∏ k, f (y k) (input[X, φ, c, σ] k
          (fun j => b (.inl j), fun k => b (.inr (.inl k))) ω)) *
        exp (∑ i, (b (.inr (.inr i)) * (d * X (ω.1 i)) - (d * X (ω.1 i)) ^ 2 / 2)) ∂𝒬 := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable (μ := P)).2 inferInstance
  have hT : MeasurePreserving (fun ω : (ι → Ω) × (κ → ℝ) => (fun i => X (ω.1 i), ω.2)) 𝒬
      ((Measure.pi fun _ => P.map X).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    (measurePreserving_pi _ _ fun _ => ⟨hX, rfl⟩).prod (.id _)
  have hm : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) =>
      glmProductLikelihood f y (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ b)) := by
    simp only [glmProductLikelihood_def]
    have h (k : κ) : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) =>
        f (y k) ((glmStatistic ξ.1 ξ.2 (glmParam φ c d σ b)).1 k) :=
      hfm.of_uncurry_left.comp (by fun_prop)
    exact (Finset.measurable_fun_prod _ fun k _ => h k).mul (by fun_prop)
  rw [glmPartition_def, ← hT.integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [glmProductLikelihood_def, glmStatistic_apply, glmParam_def, Sum.elim_inl, Sum.elim_inr]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- The signals of the side channel are square-integrable. -/
private theorem memLp_side_signal (hX : MemLp X 2 P) (d : ℝ) (i : ι) :
    MemLp (fun p : ((κ × ι → ℝ) × (κ → ℝ)) × ((ι → Ω) × (κ → ℝ)) => d * X (p.2.1 i)) 2
      (Measure.prod 𝒯 𝒬) :=
  (hX.comp_measurePreserving ((measurePreserving_eval (fun _ : ι => P) i).comp
    (measurePreserving_fst.comp measurePreserving_snd))).const_mul d

/-- The integrand of the free entropy is integrable, and the free entropy is the integral in the
form of the general comparison. -/
private theorem integrable_and_glmSideFreeEntropy_map_eq [IsFiniteMeasure ν]
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) (hX : Measurable X) (h2 : MemLp X 2 P) (φ c d σ : ℝ) :
    Integrable (fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmPartition (P.map X) (glmProductLikelihood f z.1) (glmParam φ c d σ z.2) *
        log (glmPartition (P.map X) (glmProductLikelihood f z.1) (glmParam φ c d σ z.2)))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
    glmSideFreeEntropy κ ι (P.map X) ν f φ c d σ =
      ∫ p : ((κ × ι → ℝ) × (κ → ℝ)) × (ι → ℝ), ∫ y : κ → Y,
        (∫ ω, (∏ k, f (y k) (input[X, φ, c, σ] k p.1 ω)) *
          exp (∑ i, (p.2 i * (d * X (ω.1 i)) - (d * X (ω.1 i)) ^ 2 / 2)) ∂𝒬) *
        log (∫ ω, (∏ k, f (y k) (input[X, φ, c, σ] k p.1 ω)) *
          exp (∑ i, (p.2 i * (d * X (ω.1 i)) - (d * X (ω.1 i)) ^ 2 / 2)) ∂𝒬)
        ∂(Measure.pi fun _ => ν) ∂Measure.prod 𝒯 (Measure.pi fun _ => gaussianReal 0 1) := by
  have hi := integrable_mul_log_integral_prod_mul_exp (ρ := fun _ : κ => ν) (τ := 𝒯) (P := 𝒬)
    (a := fun k t y ω => f y (input[X, φ, c, σ] k t ω)) (V := fun i p => d * X (p.2.1 i))
    (measurable_density_input hfm hX φ c σ) (fun _ _ _ _ => hf _ _) (fun _ _ _ => hf1 _)
    (fun i => by fun_prop) (memLp_side_signal h2 d)
  have hr := measurePreserving_prodRightComm 𝒯 (Measure.pi fun _ : ι => gaussianReal 0 1)
    (Measure.pi fun _ : κ => ν)
  have hi' := hr.integrable_comp_of_integrable hi
  have hS := (measurePreserving_split_noise (κ := κ) (ι := ι)).prod
    (MeasurePreserving.id (Measure.pi fun _ : κ => ν))
  have h1 := hS.integrable_comp_of_integrable hi'
  have h3 := (integral_prod_symm _ h1.swap).trans (integral_prod _ h1).symm
  simp only [glmSideFreeEntropy_def, glmPartition_map hfm hX]
  refine ⟨h1.swap, ?_⟩
  refine (integral_prod _ h1.swap).symm.trans ((integral_prod_swap _).trans ?_)
  exact (hS.integral_comp_of_aestronglyMeasurable hi'.aestronglyMeasurable).trans
    (integral_prod _ hi')

/-- **The free entropy is an absolutely convergent integral** if the densities `f y` are at most `K`
and the prior has a finite second moment. The densities can be zero. -/
theorem integrable_mul_log_glm_product_of_le [IsFiniteMeasure ν] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) (φ c d σ : ℝ) :
    Integrable (fun z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmPartition μ (glmProductLikelihood f z.1) (glmParam φ c d σ z.2) *
        log (glmPartition μ (glmProductLikelihood f z.1) (glmParam φ c d σ z.2)))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  simpa only [Measure.map_id'] using (integrable_and_glmSideFreeEntropy_map_eq (κ := κ) (ι := ι)
    (P := μ) (X := fun x => x) hfm hf hf1 measurable_id'
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2) φ c d σ).1

/-- **The model without a side channel** is the case in which both noises and the side channel have
the strength zero, for measurable densities `f y ≤ K`. -/
theorem glmSideFreeEntropy_inv_sqrt_card_of_le [IsFiniteMeasure ν] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) :
    glmSideFreeEntropy κ ι μ ν f (√(Fintype.card ι))⁻¹ 0 0 0 = glmFreeEntropy κ ι μ ν f := by
  rw [glmSideFreeEntropy_def]
  exact integral_integral_mul_log_glm_design hfm
    (integrable_mul_log_glm_product_of_le hfm hf hf1 h2 _ _ _ _)

/-- **The free entropy of a generalized linear model with a side channel is continuous in the prior
and the output channel.** The coordinates of the two signals are independent copies of the pair
`(X, X')` of square-integrable variables, and `f, g ≤ K` are the densities of the two output
channels with respect to a finite measure `ν`. The input of the observation `k` is
`φ * ∑ i, u i * X (ω i)`, where `u` is the row `k` of the design, and `d ^ 2` is the signal-to-noise
ratio of the side channel. -/
theorem abs_glmSideFreeEntropy_map_sub_le [IsFiniteMeasure ν] (hK : 1 ≤ K)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hg : ∀ y s, g y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hg1 : ∀ s, ∫ y, g y s ∂ν = 1) (hX : Measurable X) (hX' : Measurable X') (h2 : MemLp X 2 P)
    (h2' : MemLp X' 2 P) (φ d : ℝ) :
    |glmSideFreeEntropy κ ι (P.map X) ν f φ 0 d 0 -
        glmSideFreeEntropy κ ι (P.map X') ν g φ 0 d 0| ≤
      Fintype.card κ * ((1 + √K * (1 + log K)) * √(ν.real univ) *
        √(∫ u : ι → ℝ, ∫ ω : ι → Ω, ∫ y, |f y (φ * ∑ i, u i * X (ω i)) -
          g y (φ * ∑ i, u i * X' (ω i))| ∂ν ∂(Measure.pi fun _ => P)
            ∂Measure.pi fun _ => gaussianReal 0 1)) +
      Fintype.card ι * (d ^ 2 * (√(∫ ω, X ω ^ 2 ∂P + ∫ ω, X' ω ^ 2 ∂P) *
        √(∫ ω, (X ω - X' ω) ^ 2 ∂P))) := by
  have h := abs_integral_integral_prod_mul_exp_mul_log_sub_le (ρ := fun _ : κ => ν) (τ := 𝒯)
    (P := 𝒬) (a := fun k t y ω => f y (input[X, φ, 0, 0] k t ω))
    (b := fun k t y ω => g y (input[X', φ, 0, 0] k t ω))
    (V := fun i p => d * X (p.2.1 i)) (V' := fun i p => d * X' (p.2.1 i)) hK
    (measurable_density_input hfm hX φ 0 0) (measurable_density_input hgm hX' φ 0 0)
    (fun _ _ _ _ => hf _ _) (fun _ _ _ _ => hg _ _) (fun _ _ _ => hf1 _) (fun _ _ _ => hg1 _)
    (fun i => by fun_prop) (fun i => by fun_prop) (memLp_side_signal h2 d) (memLp_side_signal h2' d)
  rw [(integrable_and_glmSideFreeEntropy_map_eq hfm hf hf1 hX h2 φ 0 d 0).2,
    (integrable_and_glmSideFreeEntropy_map_eq hgm hg hg1 hX' h2' φ 0 d 0).2]
  refine h.trans_eq (congrArg₂ _ ?_ ?_)
  · have hm : Measurable fun q : ((ι → ℝ) × (ι → Ω)) × Y =>
        |f q.2 (φ * ∑ i, q.1.1 i * X (q.1.2 i)) - g q.2 (φ * ∑ i, q.1.1 i * X' (q.1.2 i))| :=
      continuous_abs.measurable.comp ((hfm.comp (f := fun q : ((ι → ℝ) × (ι → Ω)) × Y =>
        (q.2, φ * ∑ i, q.1.1 i * X (q.1.2 i))) (by fun_prop)).sub
          (hgm.comp (f := fun q : ((ι → ℝ) × (ι → Ω)) × Y =>
            (q.2, φ * ∑ i, q.1.1 i * X' (q.1.2 i))) (by fun_prop)))
    have hi : Integrable (fun q : (ι → ℝ) × (ι → Ω) => ∫ y,
        |f y (φ * ∑ i, q.1 i * X (q.2 i)) - g y (φ * ∑ i, q.1 i * X' (q.2 i))| ∂ν)
        ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => P)) :=
      .of_bound hm.integral_prod_right'.aestronglyMeasurable (K * ν.real univ) (.of_forall fun q =>
        norm_integral_le_of_norm_le_const (.of_forall fun y => (abs_abs _).trans_le
          (abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hg _ _).1 (hg _ _).2)))
    -- the row `k` of the design and the variables of the signal
    have h3 (k : κ) : ∫ p, ∫ y, |f y (input[X, φ, 0, 0] k p.1 p.2) -
        g y (input[X', φ, 0, 0] k p.1 p.2)| ∂ν ∂Measure.prod 𝒯 𝒬 =
          ∫ u : ι → ℝ, ∫ ω : ι → Ω, ∫ y, |f y (φ * ∑ i, u i * X (ω i)) -
            g y (φ * ∑ i, u i * X' (ω i))| ∂ν ∂(Measure.pi fun _ => P)
              ∂Measure.pi fun _ => gaussianReal 0 1 := by
      simp only [zero_mul, add_zero, mul_assoc, ← Finset.mul_sum]
      exact ((((measurePreserving_pi_comp_injective (gaussianReal 0 1)
        (Prod.mk_right_injective k : Function.Injective fun i : ι => (k, i))).comp
          measurePreserving_fst).prod measurePreserving_fst).integral_comp_of_aestronglyMeasurable
            hi.aestronglyMeasurable).trans (integral_prod _ hi)
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · have h4 {F : Ω → ℝ} (hF : Measurable F) (i : ι) :
        ∫ p, F (p.2.1 i) ∂Measure.prod 𝒯 𝒬 = ∫ ω, F ω ∂P :=
      ((measurePreserving_eval (fun _ : ι => P) i).comp (measurePreserving_fst.comp
        measurePreserving_snd)).integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable
    have hn : (0 : ℝ) ≤ Fintype.card ι * d ^ 2 := by positivity
    simp only [← mul_sub, mul_pow, integral_const_mul, h4 (hX.pow_const 2), h4 (hX'.pow_const 2),
      h4 (F := fun ω => (X ω - X' ω) ^ 2) (by fun_prop), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_add, ← mul_assoc]
    rw [sqrt_mul hn, sqrt_mul hn, mul_mul_mul_comm]
    rw [mul_self_sqrt hn, ← mul_assoc]

end ProbabilityTheory

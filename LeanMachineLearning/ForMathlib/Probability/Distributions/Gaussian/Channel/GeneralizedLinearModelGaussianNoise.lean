/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GaussianOutputEntropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelEnvelope
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInputLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelMeasurableChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The replica-symmetric formula for an unbounded output with Gaussian noise

The observations of the generalized linear model are `φ (s k, a k) + z k`. Here `s k` is the
normalized product of a row of the design with the signal, the variables `a k` are independent with
the law `P`, and the noise `z k` is standard Gaussian. In `GeneralizedLinearModelEnvelope.lean` the
function `φ` is bounded. Here it can grow: it is enough that the second moment of `φ (s, a)` given
`s` is at most a function `w s` whose mean converges for the law of the input.

The proof cuts `φ` off at a large height. The free entropy of a channel with Gaussian noise is a
Lipschitz function of the signal in `L²`, so the error for one observation is at most the distance
of `φ` from the truncated function, times a constant. The same bound holds for the output channel of
the replica-symmetric formula. No regularity of `φ` is needed.

## Main results

* `ProbabilityTheory.abs_glmFreeEntropy_nonlinearKernel_sub_le`,
  `ProbabilityTheory.abs_outputFreeEntropy_nonlinearKernel_sub_le`: the comparison of two functions.
* `ProbabilityTheory.tendsto_glmFreeEntropy_nonlinearKernel_of_le`: the replica-symmetric formula.
* `ProbabilityTheory.tendsto_glmFreeEntropy_nonlinearKernel_of_linear_growth`: the formula for
  linear regression and for the rectified linear function.
* `ProbabilityTheory.tendsto_glmFreeEntropy_nonlinearKernel_of_quadratic_growth`: the formula for
  phase retrieval.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane, L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 1. No source found for the comparison of the two functions in `L²` used here.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
  [IsProbabilityMeasure μ] {φ φ' : ℝ → Ω → ℝ}

section Comparison

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The likelihood of a generalized linear model whose output has Gaussian noise, as the mean of one
exponential function over the signal and the variables of all outputs. -/
private theorem glmLikelihood_nonlinearKernel (hφ : Measurable (Function.uncurry φ))
    (Φ : κ → ι → ℝ) (y : κ → ℝ) :
    glmLikelihood μ (nonlinearKernel P φ) (.of Φ) y =
      ∫ q : (ι → ℝ) × (κ → Ω), exp (∑ k,
        (y k * φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k) -
          φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k) ^ 2 / 2))
        ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => P) := by
  have h1 : Measurable fun q : (ι → ℝ) × (κ → Ω) => exp (∑ k,
      (y k * φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k) -
        φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k) ^ 2 / 2)) := by
    have h2 (k : κ) : Measurable fun q : (ι → ℝ) × (κ → Ω) =>
        φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k) :=
      hφ.comp (f := fun q : (ι → ℝ) × (κ → Ω) =>
        ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i, q.2 k)) (by fun_prop)
    fun_prop
  rw [glmLikelihood_def, integral_prod _ (.of_bound h1.aestronglyMeasurable
    (exp (∑ k, y k ^ 2 / 2)) (.of_forall fun q => ?_))]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [nonlinearKernel_def, exp_sum, Matrix.of_apply]
    exact (integral_fintype_prod_eq_prod (μ := fun _ : κ => P) fun k a =>
      exp (y k * φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) a -
        φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) a ^ 2 / 2)).symm
  · rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [sq_nonneg (y k - φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * q.1 i) (q.2 k))]

/-- **Comparison of two generalized linear models with Gaussian noise.** The outputs are
`φ (s, a) + z` and `φ' (s, a) + z`, and `η` is the law of the input `s` of one observation. The free
entropies differ by at most the number of observations times the distance of `φ` and `φ'` in `L²`
and the square root of their second moments. -/
theorem abs_glmFreeEntropy_nonlinearKernel_sub_le {η : Measure ℝ}
    (hη : ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι → ℝ) × (ι → ℝ) => (√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j) = η)
    (hφ : Measurable (Function.uncurry φ)) (hφ' : Measurable (Function.uncurry φ'))
    (h2 : MemLp (fun e : ℝ × Ω => φ e.1 e.2) 2 (η.prod P))
    (h2' : MemLp (fun e : ℝ × Ω => φ' e.1 e.2) 2 (η.prod P)) :
    |glmFreeEntropy κ ι μ (gaussianReal 0 1) (nonlinearKernel P φ) -
        glmFreeEntropy κ ι μ (gaussianReal 0 1) (nonlinearKernel P φ')| ≤
      Fintype.card κ *
        (√(∫ e : ℝ × Ω, φ e.1 e.2 ^ 2 ∂η.prod P + ∫ e : ℝ × Ω, φ' e.1 e.2 ^ 2 ∂η.prod P) *
          √(∫ e : ℝ × Ω, (φ e.1 e.2 - φ' e.1 e.2) ^ 2 ∂η.prod P)) := by
  have hS : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
    (√(Fintype.card ι))⁻¹ * ∑ j, p.1 j * p.2 j := by fun_prop
  have hg (k : κ) : MeasurePreserving (fun p : (κ → ι → ℝ) × (ι → ℝ) × (κ → Ω) =>
        ((√(Fintype.card ι))⁻¹ * ∑ i, p.1 k i * p.2.1 i, p.2.2 k))
      ((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => P))) (η.prod P) := by
    have h3 : SFinite η := hη ▸ inferInstance
    exact (((MeasurePreserving.mk hS hη).comp
      ((measurePreserving_eval (fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) k).prod
        (.id _))).prod (measurePreserving_eval (fun _ : κ => P) k)).comp
          (measurePreserving_prodAssoc _ _ _).symm
  simp only [glmFreeEntropy_def, glmLikelihood_nonlinearKernel hφ,
    glmLikelihood_nonlinearKernel hφ']
  have h4 := abs_integral_integral_mul_log_sub_le_of_measurePreserving
    (ψ := fun e : ℝ × Ω => φ e.1 e.2) (ψ' := fun e : ℝ × Ω => φ' e.1 e.2) hg hφ hφ' h2 h2'
  exact h4

end Comparison

/-- The input of the output channel, split into a known and an unknown part, and the variable of the
output. -/
private theorem measurePreserving_split {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {η : Measure ℝ}
    (hη : (gaussianReal 0 1).map (d * ·) = η) :
    MeasurePreserving (fun p : ℝ × ℝ × Ω => (√t * d * p.1 + √(1 - t) * d * p.2.1, p.2.2))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod P)) (η.prod P) := by
  have h1 : d ^ 2 = (√t * d) ^ 2 + (√(1 - t) * d) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  have h2 : MeasurePreserving (fun z : ℝ × ℝ => √t * d * z.1 + √(1 - t) * d * z.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) η :=
    ⟨by fun_prop, (map_mul_add_mul_prod_gaussianReal h1).trans hη⟩
  have h3 : SFinite η := hη ▸ inferInstance
  exact (h2.prod (.id P)).comp (measurePreserving_prodAssoc _ _ _).symm

/-- The free entropy of an output channel with Gaussian noise, in the form of
`abs_integral_integral_mul_log_sub_le_of_measurePreserving`. -/
private theorem outputFreeEntropy_nonlinearKernel_eq (hφ : Measurable (Function.uncurry φ))
    {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {η : Measure ℝ} (hη : (gaussianReal 0 1).map (d * ·) = η)
    (h2 : MemLp (fun e : ℝ × Ω => φ e.1 e.2) 2 (η.prod P)) :
    outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) (d ^ 2) (t * d ^ 2) =
      ∫ v, ∫ y : Unit → ℝ, (∫ q : ℝ × Ω, exp (∑ k : Unit,
          (y k * φ (√t * d * v + √(1 - t) * d * q.1) q.2 -
            φ (√t * d * v + √(1 - t) * d * q.1) q.2 ^ 2 / 2)) ∂(gaussianReal 0 1).prod P) *
        log (∫ q : ℝ × Ω, exp (∑ k : Unit,
          (y k * φ (√t * d * v + √(1 - t) * d * q.1) q.2 -
            φ (√t * d * v + √(1 - t) * d * q.1) q.2 ^ 2 / 2)) ∂(gaussianReal 0 1).prod P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hV : Measurable fun p : ℝ × ℝ × Ω => φ (√t * d * p.1 + √(1 - t) * d * p.2.1) p.2.2 :=
    hφ.comp (measurePreserving_split (P := P) ht hη).measurable
  have hi := integrable_mul_log_integral_exp_of_memLp_two (K := Unit)
    (V := fun _ (p : ℝ × ℝ × Ω) => φ (√t * d * p.1 + √(1 - t) * d * p.2.1) p.2.2) (fun _ => hV)
    fun _ => h2.comp_measurePreserving (measurePreserving_split ht hη)
  have h3 : √t ^ 2 * d ^ 2 + √(1 - t) ^ 2 * d ^ 2 = d ^ 2 := by
    rw [sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  have h4 := outputFreeEntropy_add_sq (ν := gaussianReal 0 1)
    (fun y => (measurable_nonlinearKernel (P := P) hφ).of_uncurry_left (x := y))
      (√t * d) (√(1 - t) * d)
  rw [mul_pow, mul_pow, h3, sq_sqrt ht.1] at h4
  have h5 (y v : ℝ) : ∫ w, nonlinearKernel P φ y (√t * d * v + √(1 - t) * d * w) ∂gaussianReal 0 1 =
      ∫ q : ℝ × Ω, exp (y * φ (√t * d * v + √(1 - t) * d * q.1) q.2 -
        φ (√t * d * v + √(1 - t) * d * q.1) q.2 ^ 2 / 2) ∂(gaussianReal 0 1).prod P := by
    have h6 : Measurable fun q : ℝ × Ω => φ (√t * d * v + √(1 - t) * d * q.1) q.2 :=
      hV.comp measurable_prodMk_left
    rw [integral_prod _ (.of_bound (by fun_prop) (exp (y ^ 2 / 2)) (.of_forall fun q => ?_))]
    · simp only [nonlinearKernel_def]
    · rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
      linarith [sq_nonneg (y - φ (√t * d * v + √(1 - t) * d * q.1) q.2)]
  rw [h4]
  simp only [h5]
  obtain ⟨Z, hZ, hZm⟩ : ∃ Z : ℝ × ℝ → ℝ, (∀ v y, ∫ q : ℝ × Ω,
      exp (y * φ (√t * d * v + √(1 - t) * d * q.1) q.2 -
        φ (√t * d * v + √(1 - t) * d * q.1) q.2 ^ 2 / 2) ∂(gaussianReal 0 1).prod P = Z (v, y)) ∧
      Measurable Z := by
    refine ⟨fun p => ∫ q : ℝ × Ω, exp (p.2 * φ (√t * d * p.1 + √(1 - t) * d * q.1) q.2 -
      φ (√t * d * p.1 + √(1 - t) * d * q.1) q.2 ^ 2 / 2) ∂(gaussianReal 0 1).prod P,
      fun _ _ => rfl, Measurable.integral_prod_right' (f := fun r : (ℝ × ℝ) × ℝ × Ω =>
        exp (r.1.2 * φ (√t * d * r.1.1 + √(1 - t) * d * r.2.1) r.2.2 -
          φ (√t * d * r.1.1 + √(1 - t) * d * r.2.1) r.2.2 ^ 2 / 2)) ?_⟩
    have h7 : Measurable fun r : (ℝ × ℝ) × ℝ × Ω =>
        φ (√t * d * r.1.1 + √(1 - t) * d * r.2.1) r.2.2 :=
      hV.comp (f := fun r : (ℝ × ℝ) × ℝ × Ω => (r.1.1, r.2)) (by fun_prop)
    fun_prop
  simp only [Finset.univ_unique, Finset.sum_singleton, hZ] at hi ⊢
  have h8 : MeasurePreserving (fun p : ℝ × (Unit → ℝ) => (p.1, p.2 ()))
      ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ())
  have h9 : Integrable (fun p : ℝ × ℝ => Z p * log (Z p))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (h8.integrable_comp (hZm.mul hZm.log).aestronglyMeasurable).1 hi
  rw [← integral_integral_swap h9]
  refine integral_congr_ae (.of_forall fun v => ?_)
  exact (integral_comp_eval (μ := fun _ : Unit => gaussianReal 0 1) (i := ())
    (f := fun y => Z (v, y) * log (Z (v, y))) (by fun_prop)).symm

/-- **Comparison of two output channels with Gaussian noise.** The outputs are `φ (s, a) + z` and
`φ' (s, a) + z`, where `s` is a centered Gaussian input of variance `d ^ 2` with the law `η`. The
bound does not depend on the known fraction `t` of the variance. -/
theorem abs_outputFreeEntropy_nonlinearKernel_sub_le {d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {η : Measure ℝ} (hη : (gaussianReal 0 1).map (d * ·) = η)
    (hφ : Measurable (Function.uncurry φ)) (hφ' : Measurable (Function.uncurry φ'))
    (h2 : MemLp (fun e : ℝ × Ω => φ e.1 e.2) 2 (η.prod P))
    (h2' : MemLp (fun e : ℝ × Ω => φ' e.1 e.2) 2 (η.prod P)) :
    |outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ) (d ^ 2) (t * d ^ 2) -
        outputFreeEntropy (gaussianReal 0 1) (nonlinearKernel P φ') (d ^ 2) (t * d ^ 2)| ≤
      √(∫ e : ℝ × Ω, φ e.1 e.2 ^ 2 ∂η.prod P + ∫ e : ℝ × Ω, φ' e.1 e.2 ^ 2 ∂η.prod P) *
        √(∫ e : ℝ × Ω, (φ e.1 e.2 - φ' e.1 e.2) ^ 2 ∂η.prod P) := by
  rw [outputFreeEntropy_nonlinearKernel_eq hφ ht hη h2,
    outputFreeEntropy_nonlinearKernel_eq hφ' ht hη h2']
  have h3 := abs_integral_integral_mul_log_sub_le_of_measurePreserving (K := Unit)
    (ψ := fun e : ℝ × Ω => φ e.1 e.2) (ψ' := fun e : ℝ × Ω => φ' e.1 e.2)
    (fun _ => measurePreserving_split ht hη) hφ hφ' h2 h2'
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h3
  exact h3

section Limit

variable {w : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- A function `φ (s, a)` is square-integrable, if its second moment given `s` is at most an
integrable function `w s`. -/
private theorem memLp_two_and_integral_sq_le [SFinite P] (hφ : Measurable (Function.uncurry φ))
    (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P) (hφw : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ w s)
    {η : Measure ℝ} [SFinite η] (hw : Integrable w η) :
    MemLp (fun e : ℝ × Ω => φ e.1 e.2) 2 (η.prod P) ∧
      ∫ e : ℝ × Ω, φ e.1 e.2 ^ 2 ∂η.prod P ≤ ∫ s, w s ∂η := by
  have hm : Measurable fun e : ℝ × Ω => φ e.1 e.2 := hφ
  have h1 : Integrable (fun e : ℝ × Ω => φ e.1 e.2 ^ 2) (η.prod P) := by
    refine (integrable_prod_iff (by fun_prop)).2 ⟨.of_forall hφi, ?_⟩
    simp only [norm_of_nonneg (sq_nonneg _)]
    refine hw.mono' (hm.pow_const 2).aestronglyMeasurable.integral_prod_right' (.of_forall fun s =>
      ?_)
    rw [norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hφw s
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h1, ?_⟩
  rw [integral_prod _ h1]
  exact integral_mono h1.integral_prod_left hw hφw

omit [IsProbabilityMeasure P] in
/-- The data of the truncation of `φ` at the height `n`: the measurability, the square-integrability
and the bounds for the second moments. -/
private theorem truncation_bounds (hφ : Measurable (Function.uncurry φ))
    (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P) (hφw : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ w s)
    {n : ℝ} (hn : 0 ≤ n) {θ : ℝ → Ω → ℝ} (hθ : ∀ s a, θ s a = max (-n) (min n (φ s a))) :
    Measurable (Function.uncurry θ) ∧
      (∀ s, Integrable (fun a => θ s a ^ 2) P ∧ ∫ a, θ s a ^ 2 ∂P ≤ w s) ∧
      ∀ s, Integrable (fun a => (φ s a - θ s a) ^ 2) P ∧
        ∫ a, (φ s a - θ s a) ^ 2 ∂P ≤ w s := by
  have hm : Measurable fun e : ℝ × Ω => φ e.1 e.2 := hφ
  have hθm : Measurable fun e : ℝ × Ω => θ e.1 e.2 := by
    simp only [hθ]
    fun_prop
  have key {ψ : ℝ → Ω → ℝ} (hψ : Measurable fun e : ℝ × Ω => ψ e.1 e.2)
      (h : ∀ s a, |ψ s a| ≤ |φ s a|) (s : ℝ) :
      Integrable (fun a => ψ s a ^ 2) P ∧ ∫ a, ψ s a ^ 2 ∂P ≤ w s := by
    have h1 : Integrable (fun a => ψ s a ^ 2) P :=
      (hφi s).mono' ((hψ.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
        (.of_forall fun a => (norm_of_nonneg (sq_nonneg _)).trans_le (sq_le_sq.2 (h s a)))
    exact ⟨h1, (integral_mono h1 (hφi s) fun a => sq_le_sq.2 (h s a)).trans (hφw s)⟩
  refine ⟨hθm, key hθm fun s a => ?_, key (hm.sub hθm) fun s a => ?_⟩
  · exact hθ s a ▸ TauCeti.abs_max_min_le_abs hn _
  · exact hθ s a ▸ abs_sub_max_neg_min_left_le_abs hn _

/-- The bound of the comparison of `φ` with its truncation `θ`, for the law `η` of the input. -/
private theorem truncation_error_le (hφ : Measurable (Function.uncurry φ))
    (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P) (hφw : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ w s)
    {n : ℝ} (hn : 0 ≤ n) {θ : ℝ → Ω → ℝ} (hθ : ∀ s a, θ s a = max (-n) (min n (φ s a)))
    {η : Measure ℝ} [SFinite η] (hw : Integrable w η) :
    MemLp (fun e : ℝ × Ω => θ e.1 e.2) 2 (η.prod P) ∧
      √(∫ e : ℝ × Ω, φ e.1 e.2 ^ 2 ∂η.prod P + ∫ e : ℝ × Ω, θ e.1 e.2 ^ 2 ∂η.prod P) *
          √(∫ e : ℝ × Ω, (φ e.1 e.2 - θ e.1 e.2) ^ 2 ∂η.prod P) ≤
        √(∫ s, w s ∂η + ∫ s, w s ∂η) * √(∫ s, ∫ a, (φ s a - θ s a) ^ 2 ∂P ∂η) := by
  obtain ⟨h1, h2, h3⟩ := truncation_bounds hφ hφi hφw hn hθ
  have h4 := memLp_two_and_integral_sq_le hφ hφi hφw hw
  have h5 := memLp_two_and_integral_sq_le h1 (fun s => (h2 s).1) (fun s => (h2 s).2) hw
  refine ⟨h5.1, ?_⟩
  have h6 := integral_prod _ (h4.1.sub h5.1).integrable_sq
  simp only [Pi.sub_apply] at h6
  rw [h6]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (add_le_add h4.2 h5.2)) (sqrt_nonneg _)

/-- **Approximation by bounded functions.** There are functions `θ n` with `|θ n| ≤ n`, such that
the bound `E n ν` of the comparison of `φ` with `θ n`, for an input with the law `ν`, converges
along the laws `η i` of the input and tends to zero for the limit law `η₀`. -/
private theorem exists_bounded_approximation (hφ : Measurable (Function.uncurry φ))
    (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P) (hφw : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ w s)
    (hwm : Measurable w) {T : Type*} {l : Filter T} {ι : T → Type*} [∀ i, Fintype (ι i)]
    {η : T → Measure ℝ} {η₀ : Measure ℝ}
    (hη : ∀ i, ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι i → ℝ) × (ι i → ℝ) => (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) = η i)
    (hη₀ : (gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·) = η₀)
    (hw : ∀ i, Integrable w (η i)) (hw₀ : Integrable w η₀)
    (hwlim : Tendsto (fun i => ∫ s, w s ∂η i) l (𝓝 (∫ s, w s ∂η₀)))
    (h2 : Integrable (fun x => x ^ 2) μ)
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    ∃ (θ : ℕ → ℝ → Ω → ℝ) (E : ℕ → Measure ℝ → ℝ), (∀ n, Measurable (Function.uncurry (θ n))) ∧
      (∀ n s a, |θ n s a| ≤ n) ∧ (∀ n ν, 0 ≤ E n ν) ∧
      (∀ n, Tendsto (fun i => E n (η i)) l (𝓝 (E n η₀))) ∧
      Tendsto (fun n => E n η₀) atTop (𝓝 0) ∧
      ∀ n (ν : Measure ℝ) [SFinite ν], Integrable w ν →
        MemLp (fun e : ℝ × Ω => θ n e.1 e.2) 2 (ν.prod P) ∧
        √(∫ e : ℝ × Ω, φ e.1 e.2 ^ 2 ∂ν.prod P + ∫ e : ℝ × Ω, θ n e.1 e.2 ^ 2 ∂ν.prod P) *
          √(∫ e : ℝ × Ω, (φ e.1 e.2 - θ n e.1 e.2) ^ 2 ∂ν.prod P) ≤ E n ν := by
  have hs₀ : SFinite η₀ := hη₀ ▸ inferInstance
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ → Ω → ℝ, ∀ n s a, θ n s a = max (-(n : ℝ)) (min n (φ s a)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have ht (n : ℕ) := truncation_bounds hφ hφi hφw n.cast_nonneg (hθ n)
  have he (ν : Measure ℝ) [SFinite ν] (hν : Integrable w ν) (n : ℕ) :=
    truncation_error_le hφ hφi hφw n.cast_nonneg (hθ n) hν
  -- the error of the truncation, for the law `ν` of the input
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Measure ℝ → ℝ, ∀ n ν, √(∫ s, w s ∂ν + ∫ s, w s ∂ν) *
    √(∫ s, ∫ a, (φ s a - θ n s a) ^ 2 ∂P ∂ν) = E n ν := ⟨_, fun _ _ => rfl⟩
  have hE0 (n : ℕ) (ν : Measure ℝ) : 0 ≤ E n ν := hE n ν ▸ by positivity
  simp only [hE] at he
  refine ⟨θ, E, fun n => (ht n).1, fun n s a => hθ n s a ▸
    abs_max_neg_min_left_le n.cast_nonneg _, hE0, fun n => ?_, ?_, fun n ν _ hν => he ν hν n⟩
  · simp only [← hE]
    refine (hwlim.add hwlim).sqrt.mul (tendsto_integral_sum_mul_gaussianReal_of_le hη hη₀ h2
      hcard hwm hw hw₀ hwlim ?_ fun s => ?_).sqrt
    · have h3 : Measurable fun e : ℝ × Ω => (φ e.1 e.2 - θ n e.1 e.2) ^ 2 :=
        (hφ.sub (ht n).1).pow_const 2
      exact h3.integral_prod_right'
    · rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact ((ht n).2.2 s).2
  · have hφ2 := (memLp_two_and_integral_sq_le hφ hφi hφw hw₀).1
    have h3 := ((hφ2.tendsto_integral_sq_sub_truncation.comp
      tendsto_natCast_atTop_atTop).sqrt).const_mul √(∫ s, w s ∂η₀ + ∫ s, w s ∂η₀)
    rw [sqrt_zero, mul_zero] at h3
    refine h3.congr fun n => ?_
    have h4 := integral_prod _ (hφ2.sub (he η₀ hw₀ n).1).integrable_sq
    simp only [Pi.sub_apply, hθ] at h4
    simp only [← hE, hθ, ← h4, Function.comp_apply]

/-- **The replica-symmetric formula for an unbounded output with Gaussian noise.** The observations
are `φ (s, a) + z`, where `s` is the normalized product of a row of the design with the signal, the
variable `a` has the law `P`, and `z` is standard Gaussian. The second moment of `φ (s, a)` given
`s` is at most `w s`. The means of `w` for the laws `η i` of the input converge to its mean for the
centered Gaussian law `η₀`, whose variance is the second moment of the prior. Then the free entropy
per coordinate of the signal converges to the replica-symmetric formula. -/
theorem tendsto_glmFreeEntropy_nonlinearKernel_of_le (hφ : Measurable (Function.uncurry φ))
    (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P) (hφw : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ w s)
    (hwm : Measurable w) {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {η : T → Measure ℝ} {η₀ : Measure ℝ}
    (hη : ∀ i, ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
      (fun p : (ι i → ℝ) × (ι i → ℝ) => (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) = η i)
    (hη₀ : (gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·) = η₀)
    (hw : ∀ i, Integrable w (η i)) (hw₀ : Integrable w η₀)
    (hwlim : Tendsto (fun i => ∫ s, w s ∂η i) l (𝓝 (∫ s, w s ∂η₀)))
    (h2 : Integrable (fun x => x ^ 2) μ) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hlim fun i => by positivity
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hs (i : T) : SFinite (η i) := hη i ▸ inferInstance
  have hs₀ : SFinite η₀ := hη₀ ▸ inferInstance
  have hφ2 (ν : Measure ℝ) [SFinite ν] (hν : Integrable w ν) :=
    (memLp_two_and_integral_sq_le hφ hφi hφw hν).1
  obtain ⟨θ, E, hθm, hθ, hE0, hElim, hE₀, he⟩ := exists_bounded_approximation hφ hφi hφw hwm hη hη₀
    hw hw₀ hwlim h2 hcard
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_dist_of_tendsto_dist_of_forall_dist_le
    (p := (atTop : Filter ℕ)) (a := fun n i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P (θ n)))
    (b := fun n => glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P (θ n)) α)
    (.of_forall fun n => tendsto_iff_dist_tendsto_zero.1 (tendsto_glmFreeEntropy_nonlinearKernel
      (hθm n) (hθ n) h2 hlim hcard)) (fun ε hε => ?_) ?_)
  · have h3 := hE₀.const_mul (α + 1)
    rw [mul_zero] at h3
    filter_upwards [h3.eventually_lt_const hε] with n hn
    filter_upwards [((hElim n).const_mul (α + 1)).eventually_le_const hn,
      (tendsto_sub_nhds_zero_iff.2 hlim).eventually_le_const one_pos] with i hi hκ
    rw [dist_comm, dist_eq_norm, norm_eq_abs]
    refine ((abs_inv_card_mul_sub_le (V := 0) (hE0 n (η i)) le_rfl ?_ hκ).trans_eq
      (add_zero _)).trans hi
    rw [mul_zero, add_zero]
    exact (abs_glmFreeEntropy_nonlinearKernel_sub_le (hη i) hφ (hθm n) (hφ2 _ (hw i))
      (he n _ (hw i)).1).trans (mul_le_mul_of_nonneg_left (he n _ (hw i)).2 (Nat.cast_nonneg _))
  · have h3 := hE₀.const_mul α
    rw [mul_zero] at h3
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h3)
    rw [dist_comm, dist_eq_norm, norm_eq_abs]
    simp only [← glmSideRSFreeEntropy_zero]
    refine abs_glmSideRSFreeEntropy_sub_le μ hα 0 fun t ht' => ?_
    have h4 := abs_outputFreeEntropy_nonlinearKernel_sub_le ht' hη₀ hφ (hθm n) (hφ2 _ hw₀)
      (he n _ hw₀).1
    rw [sq_sqrt hρ] at h4
    exact h4.trans (he n _ hw₀).2

/-- The main theorem for the growth function `w s = K * (1 + s ^ m)`, if the moments of order `m` of
the input converge. -/
private theorem tendsto_glmFreeEntropy_nonlinearKernel_of_moment {K : ℝ} {m : ℕ}
    (hφ : Measurable (Function.uncurry φ)) (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P)
    (hφK : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ K * (1 + s ^ m)) {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (h2 : Integrable (fun x => x ^ 2) μ) {M : T → ℝ}
    (hM : ∀ i, ∀ η : Measure ℝ,
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).map
        (fun p : (ι i → ℝ) × (ι i → ℝ) => (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) = η →
      Integrable (fun s => s ^ m) η ∧ ∫ s, s ^ m ∂η = M i)
    (hMlim : Tendsto M l (𝓝 (√(∫ x, x ^ 2 ∂μ) ^ m * ∫ z, z ^ m ∂gaussianReal 0 1))) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  have hP (i : T) : IsProbabilityMeasure (((Measure.pi fun _ => gaussianReal 0 1).prod
      (Measure.pi fun _ => μ)).map fun p : (ι i → ℝ) × (ι i → ℝ) =>
        (√(Fintype.card (ι i)))⁻¹ * ∑ j, p.1 j * p.2 j) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hP₀ : IsProbabilityMeasure ((gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h3 : Integrable (fun s => s ^ m) ((gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·)) ∧
      ∫ s, s ^ m ∂(gaussianReal 0 1).map (√(∫ x, x ^ 2 ∂μ) * ·) =
        √(∫ x, x ^ 2 ∂μ) ^ m * ∫ z, z ^ m ∂gaussianReal 0 1 := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop)
      (by fun_prop)]
    simp only [Function.comp_def, mul_pow]
    exact ⟨(TauCeti.integrable_pow_gaussianReal 0 1 m).const_mul _, integral_const_mul _ _⟩
  have h4 {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
      (hν : Integrable (fun s => s ^ m) ν ∧ ∫ s, s ^ m ∂ν = c) :
      Integrable (fun s => K * (1 + s ^ m)) ν ∧ ∫ s, K * (1 + s ^ m) ∂ν = K * (1 + c) := by
    refine ⟨((integrable_const 1).add hν.1).const_mul K, ?_⟩
    rw [integral_const_mul, integral_add (integrable_const 1) hν.1, hν.2]
    simp
  have h5 (i : T) := h4 (hM i _ rfl)
  refine tendsto_glmFreeEntropy_nonlinearKernel_of_le hφ hφi hφK (by fun_prop) (fun _ => rfl) rfl
    (fun i => (h5 i).1) (h4 h3).1 ?_ h2 hlim hcard
  simp only [(h5 _).2, (h4 h3).2]
  exact (hMlim.const_add 1).const_mul K

/-- **The replica-symmetric formula for outputs of at most linear growth.** The observations are
`φ (s, a) + z` with standard Gaussian noise `z`, the second moment of `φ (s, a)` given `s` is at
most `K * (1 + s ^ 2)`, and the prior has a finite second moment. This contains linear regression
with a random design, where `φ` is the product of `s` with a constant, and the rectified linear
function `φ = max s 0`. -/
theorem tendsto_glmFreeEntropy_nonlinearKernel_of_linear_growth {K : ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P)
    (hφK : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ K * (1 + s ^ 2)) {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (h2 : Integrable (fun x => x ^ 2) μ) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  refine tendsto_glmFreeEntropy_nonlinearKernel_of_moment hφ hφi hφK h2
    (M := fun _ => ∫ x, x ^ 2 ∂μ) (fun i η hη => integrable_and_integral_sum_mul_sq hη h2) ?_ hlim
    hcard
  rw [integral_sq_gaussianReal_zero_one, mul_one, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact tendsto_const_nhds

/-- **The replica-symmetric formula for outputs of at most quadratic growth.** The second moment of
`φ (s, a)` given `s` is at most `K * (1 + s ^ 4)`, and the prior has a finite fourth moment. This
contains phase retrieval with real signals, where `φ` is the square of `s`. -/
theorem tendsto_glmFreeEntropy_nonlinearKernel_of_quadratic_growth {K : ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hφi : ∀ s, Integrable (fun a => φ s a ^ 2) P)
    (hφK : ∀ s, ∫ a, φ s a ^ 2 ∂P ≤ K * (1 + s ^ 4)) {T : Type*} {l : Filter T} {κ ι : T → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (h4 : Integrable (fun x => x ^ 4) μ) {α : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ (gaussianReal 0 1) (nonlinearKernel P φ)) l
        (𝓝 (glmRSFreeEntropy μ (gaussianReal 0 1) (nonlinearKernel P φ) α)) := by
  have hsq : MemLp (fun x : ℝ => x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa only [← pow_mul] using h4)
  refine tendsto_glmFreeEntropy_nonlinearKernel_of_moment hφ hφi hφK (hsq.integrable one_le_two)
    (fun i η hη => integrable_and_integral_sum_mul_pow_four hη h4) ?_ hlim hcard
  have h5 := (((tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).comp hcard).mul_const
      Var[fun x => x ^ 2; μ]).const_add ((∫ x, x ^ 2 ∂μ) ^ 2) |>.const_mul 3
  rw [zero_mul, add_zero] at h5
  have h6 : √(∫ x, x ^ 2 ∂μ) ^ 4 = (∫ x, x ^ 2 ∂μ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [h6, integral_pow_four_gaussianReal_zero_one, mul_comm]
  exact h5

end Limit

end ProbabilityTheory

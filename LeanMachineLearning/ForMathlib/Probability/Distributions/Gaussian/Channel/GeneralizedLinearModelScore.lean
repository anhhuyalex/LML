/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.Probability.Moments.ProductScore
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The second-order scores of a generalized linear model

The remainder in the derivative of the free entropy along the adaptive interpolation contains the
sum over the observations `k` of the second derivatives of the likelihood in the input `u k`. For
independent observations with the density `f (y k) (u k)`, this sum is the likelihood times the sum
of the scores `f'' (y k) (u k) / f (y k) (u k)`. For fixed inputs the scores are independent and
have the mean zero under the law of the observations. So the sum of the scores has the mean zero,
and its second moment is at most the number of observations times a constant.

## Main results

* `ProbabilityTheory.fderiv_glmProductLikelihood_single`: a first derivative is the likelihood times
  a score.
* `ProbabilityTheory.abs_sum_fderiv_glmProductLikelihood_mul_le`: products of first derivatives.
* `ProbabilityTheory.fderiv_fderiv_glmProductLikelihood_single`: a second derivative is the
  likelihood times a score.
* `ProbabilityTheory.integral_sum_score_mul_prod_eq_zero`: the mean of the sum of the scores.
* `ProbabilityTheory.integral_sq_sum_score_mul_prod_le`: the bound of its second moment.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix A.5.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- The directional derivative of a function that is a multiple of `a` on a line. -/
private theorem fderiv_apply_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {u v : E} {a : ℝ → ℝ} {a' c : ℝ} (hd : DifferentiableAt ℝ h u)
    (ha : HasDerivAt a a' 0) (hl : ∀ s : ℝ, h (u + s • v) = a s * c) :
    fderiv ℝ h u v = a' * c := by
  have h1 := hd.hasFDerivAt.hasLineDerivAt v
  refine HasDerivAt.unique h1 ?_
  simpa only [hl] using ha.mul_const c

variable {κ Y : Type*} [Fintype κ] [DecidableEq κ] {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

/-- The likelihood on a line in the direction of one input. -/
private theorem prod_add_smul_single_eq (g : κ → ℝ → ℝ) (u : (κ → ℝ) × ℝ) (k : κ) (s : ℝ) :
    ∏ j, g j ((u + s • ((Pi.single k 1 : κ → ℝ), (0 : ℝ))).1 j) =
      g k (u.1 k + s) * ∏ j ∈ Finset.univ.erase k, g j (u.1 j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- The first derivative in one input, with the densities of the other observations. -/
private theorem fderiv_glmProductLikelihood_single_eq_prod_erase {y : κ → Y}
    (hf : ∀ k, Differentiable ℝ (f (y k))) (u : (κ → ℝ) × ℝ) (k : κ) :
    fderiv ℝ (glmProductLikelihood f y) u (Pi.single k 1, 0) =
      deriv (f (y k)) (u.1 k) * ((∏ j ∈ Finset.univ.erase k, f (y j) (u.1 j)) * exp u.2) := by
  refine fderiv_apply_eq_of_line (a := fun s => f (y k) (u.1 k + s)) ?_ ?_ fun s => ?_
  · simp only [funext (glmProductLikelihood_def f y)]
    fun_prop
  · simpa using ((hf k (u.1 k + 0)).hasDerivAt).comp_const_add (u.1 k) 0
  · rw [glmProductLikelihood_def, prod_add_smul_single_eq fun j => f (y j)]
    simp [mul_assoc]

/-- **The first derivative in one input** is the likelihood times the score. -/
theorem fderiv_glmProductLikelihood_single {y : κ → Y} (hf : ∀ k, Differentiable ℝ (f (y k)))
    (u : (κ → ℝ) × ℝ) (k : κ) (h0 : f (y k) (u.1 k) ≠ 0) :
    fderiv ℝ (glmProductLikelihood f y) u (Pi.single k 1, 0) =
      deriv (f (y k)) (u.1 k) / f (y k) (u.1 k) * glmProductLikelihood f y u := by
  rw [fderiv_glmProductLikelihood_single_eq_prod_erase hf, glmProductLikelihood_def,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  field_simp

/-- **The scores at two inputs.** If the derivatives of `f y` are at most `C y * f y`, then the sum
over the observations of the products of the derivatives of the likelihood at two inputs is at most
`∑ k, C (y k) ^ 2` times the product of the likelihoods. -/
theorem abs_sum_fderiv_glmProductLikelihood_mul_le (H : ∀ y, HasLogBoundedDerivs (f y) (C y))
    (y : κ → Y) (u u' : (κ → ℝ) × ℝ) :
    |∑ k, fderiv ℝ (glmProductLikelihood f y) u (Pi.single k 1, 0) *
      fderiv ℝ (glmProductLikelihood f y) u' (Pi.single k 1, 0)| ≤
        (∑ k, C (y k) ^ 2) * (glmProductLikelihood f y u * glmProductLikelihood f y u') := by
  have h0 (u : (κ → ℝ) × ℝ) : 0 ≤ glmProductLikelihood f y u :=
    mul_nonneg (Finset.prod_nonneg fun k _ => ((H (y k)).pos _).le) (exp_pos _).le
  have h1 (u : (κ → ℝ) × ℝ) (k : κ) :
      |fderiv ℝ (glmProductLikelihood f y) u (Pi.single k 1, 0)| ≤
        C (y k) * glmProductLikelihood f y u := by
    have hp := (H (y k)).pos (u.1 k)
    rw [fderiv_glmProductLikelihood_single (fun k => (H (y k)).contDiff.differentiable two_ne_zero)
      u k hp.ne']
    simp only [abs_mul, abs_div, abs_of_nonneg (h0 u), abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 ((H (y k)).abs_deriv_le _)) (h0 u)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul (h1 u k) (h1 u' k) (abs_nonneg _)
    (mul_nonneg (H (y k)).nonneg (h0 u))).trans_eq ?_
  ring

/-- **The second derivative in one input** is the likelihood times the second-order score. -/
theorem fderiv_fderiv_glmProductLikelihood_single (H : ∀ y, HasLogBoundedDerivs (f y) (C y))
    (y : κ → Y) (u : (κ → ℝ) × ℝ) (k : κ) :
    fderiv ℝ (fderiv ℝ (glmProductLikelihood f y)) u (Pi.single k 1, 0) (Pi.single k 1, 0) =
      deriv (deriv (f (y k))) (u.1 k) / f (y k) (u.1 k) * glmProductLikelihood f y u := by
  have hf (j : κ) := (H (y j)).contDiff
  have hC : ContDiff ℝ 2 (glmProductLikelihood f y) := by
    simp only [funext (glmProductLikelihood_def f y)]
    fun_prop
  have hD := (hC.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h1 := fun u => fderiv_glmProductLikelihood_single_eq_prod_erase (y := y)
    (fun j => (hf j).differentiable two_ne_zero) u k
  have h2 : fderiv ℝ (fun u => fderiv ℝ (glmProductLikelihood f y) u (Pi.single k 1, 0)) u
      (Pi.single k 1, 0) = deriv (deriv (f (y k))) (u.1 k) *
        ((∏ j ∈ Finset.univ.erase k, f (y j) (u.1 j)) * exp u.2) := by
    refine fderiv_apply_eq_of_line (a := fun s => deriv (f (y k)) (u.1 k + s))
      ((hD u).clm_apply (differentiableAt_const _)) ?_ fun s => ?_
    · simpa using (((hf k).differentiable_deriv_two (u.1 k + 0)).hasDerivAt).comp_const_add
        (u.1 k) 0
    · rw [h1]
      congr 1
      · simp
      · congr 1
        · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        · simp
  have h3 : fderiv ℝ (fderiv ℝ (glmProductLikelihood f y)) u (Pi.single k 1, 0)
      (Pi.single k 1, 0) = fderiv ℝ (fun u => fderiv ℝ (glmProductLikelihood f y) u
        (Pi.single k 1, 0)) u (Pi.single k 1, 0) := by
    simp [fderiv_clm_apply (hD u) (differentiableAt_const _)]
  rw [h3, h2, glmProductLikelihood_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have := ((H (y k)).pos (u.1 k)).ne'
  field_simp

omit [DecidableEq κ]
variable [MeasurableSpace Y] {ν : Measure Y}

/-- The second-order score of one observation: the second derivative of the density is measurable
and has the integral zero, and its square divided by the density has an integral of at most
`∫ (1 + C) ^ 2 * M`. -/
private theorem second_deriv_facts (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν) (s : ℝ) :
    AEStronglyMeasurable (fun y => deriv (deriv (f y)) s) ν ∧
      ∫ y, deriv (deriv (f y)) s ∂ν = 0 ∧
      Integrable (fun y => deriv (deriv (f y)) s ^ 2 / f y s) ν ∧
      ∫ y, deriv (deriv (f y)) s ^ 2 / f y s ∂ν ≤ ∫ y, (1 + C y) ^ 2 * M y ∂ν := by
  have hC (y : Y) : 0 ≤ C y := (H y).nonneg
  have hd (y : Y) := (H y).contDiff.differentiable two_ne_zero
  have hd' (y : Y) := (H y).contDiff.differentiable_deriv_two
  have hf (y : Y) (s : ℝ) : 0 ≤ f y s := ((H y).pos s).le
  -- the bounds `f, C * f, C ^ 2 * f ≤ (1 + C) ^ 2 * M`
  have hb (y : Y) (s : ℝ) {c : ℝ} (hc : c ≤ (1 + C y) ^ 2) : c * f y s ≤ (1 + C y) ^ 2 * M y :=
    (mul_le_mul_of_nonneg_right hc (hf y s)).trans
      (mul_le_mul_of_nonneg_left (hM y s) (sq_nonneg _))
  have i0 (s : ℝ) : Integrable (fun y => f y s) ν :=
    hi.mono' hfm.of_uncurry_right.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hf y s)]
      simpa using hb y s (c := 1) (by nlinarith [hC y]))
  have b1 (y : Y) (s : ℝ) : ‖deriv (f y) s‖ ≤ (1 + C y) ^ 2 * M y :=
    ((H y).abs_deriv_le s).trans (hb y s (by nlinarith [hC y]))
  have b2 (y : Y) (s : ℝ) : ‖deriv (deriv (f y)) s‖ ≤ (1 + C y) ^ 2 * M y :=
    ((H y).abs_deriv_deriv_le s).trans (hb y s (by nlinarith [hC y]))
  have i1 (s : ℝ) : Integrable (fun y => deriv (f y) s) ν :=
    hi.mono' (aestronglyMeasurable_of_hasDerivAt_param (.of_forall fun y => (hd y s).hasDerivAt)
      fun s => (i0 s).aestronglyMeasurable) (.of_forall fun y => b1 y s)
  have m2 : AEStronglyMeasurable (fun y => deriv (deriv (f y)) s) ν :=
    aestronglyMeasurable_of_hasDerivAt_param (.of_forall fun y => (hd' y s).hasDerivAt)
      fun s => (i1 s).aestronglyMeasurable
  have z1 := integral_deriv_eq_zero_of_integral_eq_const i0 h1 hd b1 hi
  have hsq (y : Y) : deriv (deriv (f y)) s ^ 2 / f y s ≤ (1 + C y) ^ 2 * M y := by
    refine (div_le_iff₀ ((H y).pos s)).2 ((sq_le_sq' (neg_le_of_abs_le ((H y).abs_deriv_deriv_le s))
      (le_of_abs_le ((H y).abs_deriv_deriv_le s))).trans ?_)
    calc (C y * f y s) ^ 2 = C y ^ 2 * f y s * f y s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb y s (by nlinarith [hC y])) (hf y s)
  have i2 : Integrable (fun y => deriv (deriv (f y)) s ^ 2 / f y s) ν :=
    hi.mono' ((m2.pow 2).aemeasurable.div hfm.of_uncurry_right.aemeasurable).aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hf y s))]
        exact hsq y)
  exact ⟨m2, integral_deriv_eq_zero_of_integral_eq_const i1 z1 hd' b2 hi s, i2,
    integral_mono i2 hi hsq⟩

/-- **The sum of the second-order scores has the mean zero** under the law of the observations for
the fixed inputs `s k`. -/
theorem integral_sum_score_mul_prod_eq_zero [SigmaFinite ν] (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν) (s : κ → ℝ) :
    ∫ y : κ → Y, (∑ k, deriv (deriv (f (y k))) (s k) / f (y k) (s k)) * ∏ k, f (y k) (s k)
      ∂Measure.pi (fun _ => ν) = 0 := by
  have h (k : κ) := second_deriv_facts hfm H hM h1 hi (s k)
  exact integral_sum_div_mul_prod_eq_zero (f := fun k y => f y (s k))
    (g := fun k y => deriv (deriv (f y)) (s k)) (fun k y => (H y).pos _)
    (fun k => hfm.of_uncurry_right) (fun k => h1 _) (fun k => (h k).1.aemeasurable)
    (fun k => (h k).2.1) fun k => (h k).2.2.1

/-- **The second moment of the sum of the second-order scores** under the law of the observations
for the fixed inputs `s k` is at most the number of observations times `∫ (1 + C) ^ 2 * M`. -/
theorem integral_sq_sum_score_mul_prod_le [SigmaFinite ν] (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν) (s : κ → ℝ) :
    ∫ y : κ → Y, (∑ k, deriv (deriv (f (y k))) (s k) / f (y k) (s k)) ^ 2 * ∏ k, f (y k) (s k)
      ∂Measure.pi (fun _ => ν) ≤ Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν := by
  have h (k : κ) := second_deriv_facts hfm H hM h1 hi (s k)
  refine (integral_sq_sum_div_mul_prod_eq (f := fun k y => f y (s k))
    (g := fun k y => deriv (deriv (f y)) (s k)) (fun k y => (H y).pos _)
    (fun k => hfm.of_uncurry_right) (fun k => h1 _) (fun k => (h k).1.aemeasurable)
    (fun k => (h k).2.1) fun k => (h k).2.2.1).trans_le ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => (h k).2.2.2).trans_eq (by simp)

/-- The square of the sum of the second-order scores is integrable under the law of the observations
for the fixed inputs `s k`. -/
theorem integrable_sq_sum_score_mul_prod [SigmaFinite ν] (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hi : Integrable (fun y => (1 + C y) ^ 2 * M y) ν) (s : κ → ℝ) :
    Integrable (fun y : κ → Y => (∑ k, deriv (deriv (f (y k))) (s k) / f (y k) (s k)) ^ 2 *
      ∏ k, f (y k) (s k)) (Measure.pi fun _ => ν) := by
  have h (k : κ) := second_deriv_facts hfm H hM h1 hi (s k)
  exact integrable_sq_sum_div_mul_prod (f := fun k y => f y (s k))
    (g := fun k y => deriv (deriv (f y)) (s k)) (fun k y => (H y).pos _)
    (fun k => hfm.of_uncurry_right) (fun k => h1 _) (fun k => (h k).1.aemeasurable)
    (fun k => (h k).2.1) fun k => (h k).2.2.1

end ProbabilityTheory

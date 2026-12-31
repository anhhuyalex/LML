/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# The Parisi recursion of an integrable function

Let `S ^ 2` be the sum of the variances of the recursion, and let `x + S y` be the point after all
steps, with a standard Gaussian `y`. For weights in `[0, 1]` the recursion of `f` is meaningful at
`x` as soon as `f(x + S y)` and `exp f(x + S y)` are integrable. No bound for the growth of `f` is
needed. The values at the intermediate levels are then finite for almost every point.

## Main results

* `SpinGlasses.parisiRecursion_mem_Icc_of_integrable`: the value is between `𝔼 f(x + S y)` and
  `log 𝔼 exp f(x + S y)`.
* `SpinGlasses.parisiRecursion_le_parisiRecursion_of_integrable`: monotonicity in `f`.
* `SpinGlasses.parisiRecursion_add_const_of_integrable`: an additive constant in `f`.
* `SpinGlasses.exp_parisiRecursion_sub_le_of_integrable`: the error of an upper truncation, for
  nondecreasing weights. The bound does not depend on the number of levels.
* `SpinGlasses.parisiRecursion_sub_le_of_integrable`: the error of a lower truncation.

The paper derives the last two bounds from a representation of the recursion by random cascades. The
proof here is an induction over the levels.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

variable {f g : ℝ → ℝ} {r : ℕ} {ζ δ : ℕ → ℝ} {x J : ℝ}

/-- The standard deviation of the sum of the steps of the recursion, split at the first level. -/
theorem sq_sqrt_sum_range_succ (r : ℕ) (δ : ℕ → ℝ) :
    √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) ^ 2 =
      δ 0 ^ 2 + √(∑ p ∈ Finset.range r, δ (p + 1) ^ 2) ^ 2 := by
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_range_succ', add_comm]

/-- **The bounds of the recursion for an integrable function.** Let `S ^ 2` be the sum of the
variances, and let `f(x + S y)` and `exp f(x + S y)` be integrable for a standard Gaussian `y`. For
weights in `[0, 1]` the value of the recursion at `x` is between `𝔼 f(x + S y)` and
`log 𝔼 exp f(x + S y)`. -/
theorem parisiRecursion_mem_Icc_of_integrable (hf : Measurable f) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x : ℝ}, (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      parisiRecursion f r ζ δ x ∈
        Set.Icc (∫ y, f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y) ∂gaussianReal 0 1)
          (Real.log (∫ y, Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y))
            ∂gaussianReal 0 1)) ∧
      (∀ s, r = s + 1 →
        Integrable (fun y => parisiRecursion f s (fun p => ζ (p + 1)) (fun p => δ (p + 1))
          (x + δ 0 * y)) (gaussianReal 0 1) ∧
        Integrable (fun y => Real.exp (parisiRecursion f s (fun p => ζ (p + 1))
          (fun p => δ (p + 1)) (x + δ 0 * y))) (gaussianReal 0 1))
  | 0, _, _, x, _, _, _ => ⟨by simp [parisiRecursion_zero], fun _ h => by simp at h⟩
  | r + 1, ζ, δ, x, hζ, hi, he => by
    obtain ⟨hi1, hi2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal hf
      (sq_sqrt_sum_range_succ r δ) hi
    obtain ⟨he1, he2⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp
      (sq_sqrt_sum_range_succ r δ) he
    set S := √(∑ p ∈ Finset.range r, δ (p + 1) ^ 2) with hS
    have hU : ∀ᵐ y ∂gaussianReal 0 1, parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y) ∈
          Set.Icc (∫ z, f (x + δ 0 * y + S * z) ∂gaussianReal 0 1)
            (Real.log (∫ z, Real.exp (f (x + δ 0 * y + S * z)) ∂gaussianReal 0 1)) := by
      filter_upwards [hi1.prod_right_ae, he1.prod_right_ae] with y h1 h2
      exact (parisiRecursion_mem_Icc_of_integrable hf _ (fun p hp => hζ _ (Nat.succ_lt_succ hp))
        h1 h2).1
    have hm : AEStronglyMeasurable (fun y => parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) (gaussianReal 0 1) :=
      ((measurable_parisiRecursion hf r _ _).comp (by fun_prop)).aestronglyMeasurable
    have hexp : ∀ᵐ y ∂gaussianReal 0 1, Real.exp (parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) ≤
          ∫ z, Real.exp (f (x + δ 0 * y + S * z)) ∂gaussianReal 0 1 := by
      filter_upwards [hU, he1.prod_right_ae] with y h1 h2
      exact (Real.exp_le_exp.2 h1.2).trans_eq (Real.exp_log (integral_exp_pos h2))
    have hUi : Integrable (fun y => parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) (gaussianReal 0 1) := by
      refine (hi1.integral_prod_left.abs.add he1.integral_prod_left).mono' hm ?_
      filter_upwards [hU, hexp] with y h1 h2
      have h3 := Real.add_one_le_exp (parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y))
      have h4 := neg_abs_le (∫ z, f (x + δ 0 * y + S * z) ∂gaussianReal 0 1)
      have h5 : 0 ≤ ∫ z, Real.exp (f (x + δ 0 * y + S * z)) ∂gaussianReal 0 1 :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have h6 := abs_nonneg (∫ z, f (x + δ 0 * y + S * z) ∂gaussianReal 0 1)
      rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
      constructor <;> linarith [h1.1]
    have hUe : Integrable (fun y => Real.exp (parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y))) (gaussianReal 0 1) :=
      he1.integral_prod_left.mono' (Real.continuous_exp.comp_aestronglyMeasurable hm)
        (hexp.mono fun y hy => by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
    refine ⟨?_, fun s hs => by obtain rfl := Nat.succ.inj hs; exact ⟨hUi, hUe⟩⟩
    rw [parisiRecursion_succ, ← hi2, ← he2]
    exact ⟨(integral_mono_ae hi1.integral_prod_left hUi (hU.mono fun y hy => hy.1)).trans
        (integral_le_logMeanExp hUi hUe (hζ 0 r.succ_pos)),
      (logMeanExp_le_log_integral_exp hUi hUe (hζ 0 r.succ_pos)).trans
        (Real.log_le_log (integral_exp_pos hUe)
          (integral_mono_ae hUe he1.integral_prod_left hexp))⟩

/-- **The recursion is nondecreasing in the function,** for integrable functions. -/
theorem parisiRecursion_le_parisiRecursion_of_integrable (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x, f x ≤ g x) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x : ℝ},
      (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      parisiRecursion f r ζ δ x ≤ parisiRecursion g r ζ δ x
  | 0, _, _, x, _, _, _, _ => hfg x
  | r + 1, ζ, δ, x, hζ, hfi, hgi, hge => by
    have hfe : Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)))
        (gaussianReal 0 1) :=
      hge.mono' (hf.comp (by fun_prop)).exp.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hfg _))
    obtain ⟨h1, h2⟩ := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hfi hfe).2 r rfl
    obtain ⟨h3, h4⟩ := (parisiRecursion_mem_Icc_of_integrable hg δ hζ hgi hge).2 r rfl
    have hsq := sq_sqrt_sum_range_succ r δ
    refine logMeanExp_le_logMeanExp (fun _ => h1)
      (integrable_exp_mul_of_integrable_exp h2 (hζ 0 r.succ_pos)) (fun _ => h3)
      (integrable_exp_mul_of_integrable_exp h4 (hζ 0 r.succ_pos)) ?_
    filter_upwards [(integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq
        hfi).1.prod_right_ae, (integrable_and_integral_comp_add_mul_prod_gaussianReal hg hsq
        hgi).1.prod_right_ae, (integrable_and_integral_comp_add_mul_prod_gaussianReal hg.exp hsq
        hge).1.prod_right_ae] with y h5 h6 h7
    exact parisiRecursion_le_parisiRecursion_of_integrable hf hg hfg _
      (fun p hp => hζ _ (Nat.succ_lt_succ hp)) h5 h6 h7

/-- **An additive constant in the recursion of an integrable function.** For weights in `[0, 1]`,
the constant `c` is added to the value at `x` if `f(x + S y)` and `exp f(x + S y)` are integrable,
where `S ^ 2` is the sum of the variances. -/
theorem parisiRecursion_add_const_of_integrable (hf : Measurable f) (c : ℝ) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x : ℝ}, (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      parisiRecursion (fun x => f x + c) r ζ δ x = parisiRecursion f r ζ δ x + c
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, ζ, δ, x, hζ, hi, he => by
    have hsq := sq_sqrt_sum_range_succ r δ
    have h0 := hζ 0 r.succ_pos
    obtain ⟨h1, h2⟩ := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hi he).2 r rfl
    simp only [parisiRecursion_succ]
    rw [← logMeanExp_add_const (fun _ => h1) (integrable_exp_mul_of_integrable_exp h2 h0) c]
    refine logMeanExp_congr_ae ?_ _
    filter_upwards [(integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq
      hi).1.prod_right_ae, (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq
        he).1.prod_right_ae] with y h3 h4
    exact parisiRecursion_add_const_of_integrable hf c _ (fun p hp => hζ _ (Nat.succ_lt_succ hp))
      h3 h4

/-- **The error of an upper truncation in the recursion.** Let `-J ≤ g ≤ f`, and let the weights in
`[0, 1]` be nondecreasing. Then
`exp (U_f(x) - U_g(x)) ≤ 1 + exp ((1 - t) J - t U_g(x)) 𝔼 (exp f - exp g)` for the values
`U_f` and `U_g` of the recursion and every `t ∈ [0, 1]` below all the weights. -/
theorem exp_parisiRecursion_sub_le_of_integrable (hf : Measurable f) (hg : Measurable g)
    (hgJ : ∀ x, -J ≤ g x) (hgf : ∀ x, g x ≤ f x) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x t : ℝ},
      (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) → MonotoneOn ζ (Set.Iio r) → t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ p < r, t ≤ ζ p) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Real.exp (parisiRecursion f r ζ δ x - parisiRecursion g r ζ δ x) ≤
        1 + Real.exp ((1 - t) * J - t * parisiRecursion g r ζ δ x) *
          ∫ y, (Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) -
            Real.exp (g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y))) ∂gaussianReal 0 1
  | 0, _, _, x, t, _, _, ht, _, _, _ => by
    simp only [parisiRecursion_zero, Finset.range_zero, Finset.sum_empty, Real.sqrt_zero, zero_mul,
      add_zero, integral_const, probReal_univ, one_smul]
    have h1 : Real.exp (f x - g x) = 1 + Real.exp (-g x) * (Real.exp (f x) - Real.exp (g x)) := by
      simp only [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      ring_nf
    rw [h1]
    have h2 := sub_nonneg.2 (Real.exp_le_exp.2 (hgf x))
    gcongr
    nlinarith [hgJ x, ht.2]
  | r + 1, ζ, δ, x, t, hζ, hmono, ht, htζ, hfi, hfe => by
    have hsq := sq_sqrt_sum_range_succ r δ
    have hgi : Integrable (fun y => g (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y))
        (gaussianReal 0 1) :=
      integrable_of_le_of_le (hg.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ => hgJ _) (ae_of_all _ fun _ => hgf _) (integrable_const _) hfi
    have hge : Integrable (fun y => Real.exp (g (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)))
        (gaussianReal 0 1) :=
      hfe.mono' (hg.comp (by fun_prop)).exp.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hgf _))
    obtain ⟨h1, h2⟩ := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hfi hfe).2 r rfl
    obtain ⟨hgv, hg2⟩ := parisiRecursion_mem_Icc_of_integrable hg δ hζ hgi hge
    obtain ⟨h3, h4⟩ := hg2 r rfl
    obtain ⟨h5, h6⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal
      (F := fun y => Real.exp (f y) - Real.exp (g y)) (hf.exp.sub hg.exp) hsq (hfe.sub hge)
    have h0 := hζ 0 r.succ_pos
    have hstep := exp_logMeanExp_sub_le (b := (1 - ζ 0) * J) h0 h1
      (integrable_exp_mul_of_integrable_exp h2 h0) h3 (integrable_exp_mul_of_integrable_exp h4 h0)
      h5.integral_prod_left (ae_of_all _ fun y => integral_nonneg fun z =>
        sub_nonneg.2 (Real.exp_le_exp.2 (hgf _))) (by
          filter_upwards [(integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq
            hfi).1.prod_right_ae, (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp
              hsq hfe).1.prod_right_ae] with y h7 h8
          exact exp_parisiRecursion_sub_le_of_integrable hf hg hgJ hgf _
            (fun p hp => hζ _ (Nat.succ_lt_succ hp))
            (fun p hp q hq hpq => hmono (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq)
              (Nat.succ_le_succ hpq)) h0
            (fun p hp => hmono r.succ_pos (Nat.succ_lt_succ hp) (Nat.zero_le _)) h7 h8)
    rw [h6] at hstep
    simp only [parisiRecursion_succ] at hgv ⊢
    refine hstep.trans ?_
    have hJ : -J ≤ logMeanExp (fun y => parisiRecursion g r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) (gaussianReal 0 1) (ζ 0) := by
      refine le_trans ?_ hgv.1
      simpa using integral_mono (μ := gaussianReal 0 1) (integrable_const (-J)) hgi fun _ => hgJ _
    have hI : 0 ≤ ∫ y, (Real.exp (f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)) -
        Real.exp (g (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y))) ∂gaussianReal 0 1 :=
      integral_nonneg fun y => sub_nonneg.2 (Real.exp_le_exp.2 (hgf _))
    gcongr 1 + Real.exp ?_ * _
    nlinarith [htζ 0 r.succ_pos]

/-- **The error of a lower truncation in the recursion.** Let `-J ≤ f`, let
`f - g ≤ exp (-(f + J)) R` with `R ≥ 0`, and let the weights in `[0, 1]` be nondecreasing. Then
`U_f(x) - U_g(x) ≤ exp (-t (U_f(x) + J)) 𝔼 R` for the values `U_f` and `U_g` of the recursion and
every `t ∈ [0, 1]` below all the weights. The hypothesis holds for `f = max g (-J)` and
`R = (-J - g)⁺`, because `R = 0` where `f > -J`. -/
theorem parisiRecursion_sub_le_of_integrable (hf : Measurable f) (hg : Measurable g)
    {R : ℝ → ℝ} (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) (hfJ : ∀ x, -J ≤ f x)
    (hfg : ∀ x, f x - g x ≤ Real.exp (-(f x + J)) * R x) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x t : ℝ},
      (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) → MonotoneOn ζ (Set.Iio r) → t ∈ Set.Icc (0 : ℝ) 1 →
      (∀ p < r, t ≤ ζ p) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Integrable (fun y => g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Integrable (fun y => R (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      parisiRecursion f r ζ δ x - parisiRecursion g r ζ δ x ≤
        Real.exp (-(t * J) - t * parisiRecursion f r ζ δ x) *
          ∫ y, R (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y) ∂gaussianReal 0 1
  | 0, _, _, x, t, _, _, ht, _, _, _, _, _, _ => by
    simp only [parisiRecursion_zero, Finset.range_zero, Finset.sum_empty, Real.sqrt_zero, zero_mul,
      add_zero, integral_const, probReal_univ, one_smul]
    refine (hfg x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hR0 x))
    nlinarith [hfJ x, ht.2]
  | r + 1, ζ, δ, x, t, hζ, hmono, ht, htζ, hfi, hfe, hgi, hge, hRi => by
    have hsq := sq_sqrt_sum_range_succ r δ
    obtain ⟨hfv, hf2⟩ := parisiRecursion_mem_Icc_of_integrable hf δ hζ hfi hfe
    obtain ⟨h1, h2⟩ := hf2 r rfl
    obtain ⟨h3, h4⟩ := (parisiRecursion_mem_Icc_of_integrable hg δ hζ hgi hge).2 r rfl
    obtain ⟨h5, h6⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal hR hsq hRi
    have h0 := hζ 0 r.succ_pos
    have hstep := logMeanExp_sub_le_exp_mul_integral (b := -(ζ 0 * J)) h0.1 (fun _ => h1)
      (integrable_exp_mul_of_integrable_exp h2 h0) (fun _ => h3)
      (integrable_exp_mul_of_integrable_exp h4 h0) h5.integral_prod_left (by
        filter_upwards [
          (integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq hfi).1.prod_right_ae,
          (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq hfe).1.prod_right_ae,
          (integrable_and_integral_comp_add_mul_prod_gaussianReal hg hsq hgi).1.prod_right_ae,
          (integrable_and_integral_comp_add_mul_prod_gaussianReal hg.exp hsq hge).1.prod_right_ae,
          h5.prod_right_ae] with y h7 h8 h9 h10 h11
        exact parisiRecursion_sub_le_of_integrable hf hg hR hR0 hfJ hfg _
          (fun p hp => hζ _ (Nat.succ_lt_succ hp))
          (fun p hp q hq hpq => hmono (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq)
            (Nat.succ_le_succ hpq)) h0
          (fun p hp => hmono r.succ_pos (Nat.succ_lt_succ hp) (Nat.zero_le _)) h7 h8 h9 h10 h11)
    rw [h6] at hstep
    simp only [parisiRecursion_succ] at hfv ⊢
    refine hstep.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (integral_nonneg fun y => hR0 _))
    have hJ : -J ≤ logMeanExp (fun y => parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y)) (gaussianReal 0 1) (ζ 0) := by
      refine le_trans ?_ hfv.1
      simpa using integral_mono (μ := gaussianReal 0 1) (integrable_const (-J)) hfi fun _ => hfJ _
    nlinarith [htζ 0 r.succ_pos]

end SpinGlasses

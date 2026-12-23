/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLogVariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExp
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The mean logarithm of a partial Gaussian average

Let `z` and `ξ` be independent standard Gaussian variables, let `a ^ 2 + b ^ 2 = 1`, and let `g` be
a function with values in `(0, K]`. The partial average `G(z) = 𝔼_ξ g(a z + b ξ)` has the mean
`m = 𝔼 g(z)`, and its covariance with `z` is `a 𝔼 z g(z)`. So its variance is at least
`a ^ 2 (𝔼 z g(z)) ^ 2`, and Jensen's inequality for the logarithm improves to

`𝔼 log G(z) ≤ log m - (a 𝔼 z g(z)) ^ 2 / (2 K ^ 2)`.

No derivative of `g` is needed, so `g` may be the indicator function of a set, plus a constant.

## Main results

* `ProbabilityTheory.integral_mul_integral_comp_add`: `𝔼 z G(z) = a 𝔼 z g(z)`.
* `ProbabilityTheory.integral_log_integral_comp_add_le`: the bound of the mean logarithm.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {g : ℝ → ℝ} {a b K : ℝ}

/-- **The covariance of a partial Gaussian average with the variable that is kept.** If
`a ^ 2 + b ^ 2 = 1`, then `𝔼 z g(a z + b ξ) = a 𝔼 z g(z)`. This is integration by parts without a
derivative of `g`. -/
theorem integral_mul_integral_comp_add (hab : a ^ 2 + b ^ 2 = 1) (hg : Measurable g)
    (hK : ∀ x, |g x| ≤ K) :
    ∫ z, z * ∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      a * ∫ x, x * g x ∂gaussianReal 0 1 := by
  obtain ⟨θ, rfl, rfl⟩ : ∃ θ, a = Real.cos θ ∧ b = Real.sin θ := by
    refine ⟨(⟨a, b⟩ : ℂ).arg, ?_, ?_⟩
    · have h : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hab, Real.sqrt_one]
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (h ▸ one_ne_zero)), h, div_one]
    · have h : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hab, Real.sqrt_one]
      rw [Complex.sin_arg, h, div_one]
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hrot := IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (μ := gaussianReal 0 1)
    (fun L => by
      have h (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x 1
      rw [integral_congr_ae (ae_of_all _ h), integral_mul_const]
      simp) θ
  have hF : Integrable (fun p : ℝ × ℝ => p.1 * g (Real.cos θ * p.1 + Real.sin θ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hid.comp_fst _).mul_bdd (c := K) (hg.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => hK _)
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 * g p.1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hid.comp_fst _).mul_bdd (c := K) (hg.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => hK _)
  have h2 : Integrable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hid.comp_snd _).bdd_mul (c := K) (hg.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => hK _)
  calc ∫ z, z * ∫ ξ, g (Real.cos θ * z + Real.sin θ * ξ) ∂gaussianReal 0 1 ∂gaussianReal 0 1
      = ∫ p : ℝ × ℝ, p.1 * g (Real.cos θ * p.1 + Real.sin θ * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [integral_prod _ hF]
        simp only [integral_const_mul]
    _ = ∫ p : ℝ × ℝ, (Real.cos θ * (p.1 * g p.1) - Real.sin θ * (g p.1 * p.2))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        nth_rewrite 2 [← hrot]
        rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [ContinuousLinearMap.rotation_apply, smul_eq_mul]
        linear_combination (-(p.1 * g (Real.cos θ * p.1 + Real.sin θ * p.2))) *
          Real.sin_sq_add_cos_sq θ
    _ = Real.cos θ * ∫ x, x * g x ∂gaussianReal 0 1 := by
        rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) g
            fun x => x, integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
            fun x => x * g x]
        simp

/-- The logarithm of a partial Gaussian average is integrable if `log g` is. -/
theorem integrable_log_integral_comp_add (hab : a ^ 2 + b ^ 2 = 1) (hg : Measurable g)
    (hg0 : ∀ x, 0 < g x) (hK : ∀ x, g x ≤ K)
    (hlog : Integrable (fun x => Real.log (g x)) (gaussianReal 0 1)) :
    Integrable (fun z => Real.log (∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1))
      (gaussianReal 0 1) := by
  have hi (z : ℝ) : Integrable (fun ξ => g (a * z + b * ξ)) (gaussianReal 0 1) :=
    .of_bound (hg.comp (by fun_prop)).aestronglyMeasurable K
      (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (hg0 _).le]; exact hK _)
  have hm : Measurable fun z => ∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1 :=
    (StronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)
      (f := fun p : ℝ × ℝ => g (a * p.1 + b * p.2))
        (Measurable.stronglyMeasurable (by fun_prop))).measurable
  have h2 := (integrable_and_integral_comp_add_mul_prod_gaussianReal
    (F := fun x => Real.log (g x)) (x := 0) (a := a) (b := b) (c := 1)
    (Real.measurable_log.comp hg) (by rw [hab, one_pow])
      (by simpa using hlog)).1
  simp only [zero_add] at h2
  refine ((integrable_const |Real.log K|).add h2.integral_prod_left.abs).mono'
    (Real.measurable_log.comp hm).aestronglyMeasurable (h2.prod_right_ae.mono fun z hz => ?_)
  have h0 : 0 < ∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1 :=
    (integral_pos_iff_support_of_nonneg (fun _ => (hg0 _).le) (hi z)).2
      (by simp [Function.support_eq_univ fun ξ => (hg0 (a * z + b * ξ)).ne'])
  have h3 : ∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1 ≤ K := by
    simpa using integral_mono (hi z) (integrable_const K) fun ξ => hK _
  have h4 := integral_log_le_log_integral (fun ξ => hg0 (a * z + b * ξ)) (hi z) hz
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · refine le_trans ?_ h4
    have := neg_abs_le (∫ ξ, Real.log (g (a * z + b * ξ)) ∂gaussianReal 0 1)
    have := abs_nonneg (Real.log K)
    simp only [Pi.add_apply]
    linarith
  · refine (Real.log_le_log h0 h3).trans ((le_abs_self _).trans ?_)
    exact le_add_of_nonneg_right (abs_nonneg _)

/-- **The mean logarithm of a partial Gaussian average.** For a measurable function `g` with values
in `(0, K]` and `a ^ 2 + b ^ 2 = 1`, the mean of `log 𝔼_ξ g(a z + b ξ)` is smaller than `log 𝔼 g`
by at least `(a 𝔼 z g(z)) ^ 2 / (2 K ^ 2)`. -/
theorem integral_log_integral_comp_add_le (hab : a ^ 2 + b ^ 2 = 1) (hg : Measurable g)
    (hg0 : ∀ x, 0 < g x) (hK : ∀ x, g x ≤ K)
    (hlog : Integrable (fun x => Real.log (g x)) (gaussianReal 0 1)) :
    ∫ z, Real.log (∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      Real.log (∫ x, g x ∂gaussianReal 0 1) -
        (a * ∫ x, x * g x ∂gaussianReal 0 1) ^ 2 / (2 * K ^ 2) := by
  have hK0 : 0 < K := (hg0 0).trans_le (hK 0)
  have hgK (x : ℝ) : |g x| ≤ K := by rw [abs_of_pos (hg0 x)]; exact hK x
  have hi (z : ℝ) : Integrable (fun ξ => g (a * z + b * ξ)) (gaussianReal 0 1) :=
    .of_bound (hg.comp (by fun_prop)).aestronglyMeasurable K
      (ae_of_all _ fun ξ => hgK _)
  set G : ℝ → ℝ := fun z => ∫ ξ, g (a * z + b * ξ) ∂gaussianReal 0 1 with hG
  have hGm : Measurable G :=
    (StronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)
      (f := fun p : ℝ × ℝ => g (a * p.1 + b * p.2))
        (Measurable.stronglyMeasurable (by fun_prop))).measurable
  have hG0 (z : ℝ) : 0 < G z := (integral_pos_iff_support_of_nonneg (fun _ => (hg0 _).le) (hi z)).2
    (by simp [Function.support_eq_univ fun ξ => (hg0 (a * z + b * ξ)).ne'])
  have hGK (z : ℝ) : G z ≤ K := by
    simpa using integral_mono (hi z) (integrable_const K) fun ξ => hK _
  have hmean : ∫ z, G z ∂gaussianReal 0 1 = ∫ x, g x ∂gaussianReal 0 1 := by
    have h := (integrable_and_integral_comp_add_mul_prod_gaussianReal hg (x := 0) (a := a) (b := b)
      (c := 1) (by rw [hab, one_pow]) (.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable K
      (ae_of_all _ fun ξ => hgK _))).2
    simpa using h
  have hz : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have hG2 : MemLp G 2 (gaussianReal 0 1) := .of_bound hGm.aestronglyMeasurable K
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hG0 z).le]; exact hGK z)
  have hcs := sq_integral_mul_le_integral_sq_mul_variance hz hG2 (by simp)
  rw [integral_sq_gaussianReal_zero_one, one_mul, integral_mul_integral_comp_add hab hg hgK] at hcs
  refine (integral_log_le_log_integral_sub_variance hGm.aemeasurable hG0 hGK
    (integrable_log_integral_comp_add hab hg hg0 hK hlog)).trans ?_
  rw [hmean]
  gcongr

end ProbabilityTheory

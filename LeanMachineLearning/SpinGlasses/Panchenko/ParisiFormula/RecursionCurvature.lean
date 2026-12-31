/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import Mathlib.Analysis.Convex.Deriv

/-!
# Bounds for the second derivative in the Parisi recursion

The recursion `parisiRecursion f r ζ δ` applies `r` steps `V ↦ t⁻¹ log 𝔼 exp (t V(x + s ξ))` to `f`,
with the weights `t = ζ p` and the standard deviations `s = δ p`. This file shows that some bounds
of the second derivative pass from `f` to all functions of the recursion, for any number of levels
and any standard deviations.

One step gives `U'' + t (U')² = ⟨V'' + t (V')²⟩` and `U' = ⟨V'⟩`, where `⟨·⟩` is the mean for the
tilted Gaussian measure. Since `(U')² ≤ ⟨(V')²⟩`, a lower bound of `V''` passes to `U''` if `t ≥ 0`,
and an upper bound of `V'' + (V' - a)²` passes to `U'' + (U' - a)²` if `t ≤ 1`, for every number
`a`.

## Main results

* `SpinGlasses.parisiRecursionMean_deriv_deriv_le`: the second derivative is at least the mean of
  `f''` along the chain of the recursion.
* `SpinGlasses.le_deriv_deriv_parisiRecursion`: the lower bound of the second derivative.
* `SpinGlasses.deriv_deriv_parisiRecursion_pos`: a positive second derivative stays positive.
* `SpinGlasses.deriv_deriv_add_sq_deriv_sub_parisiRecursion_le`: the upper bound of
  `U'' + (U' - a)²`.
* `SpinGlasses.concaveOn_parisiRecursion`: the recursion preserves concavity.
* `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_sq_sub`,
  `SpinGlasses.abs_deriv_deriv_parisiRecursion_le`,
  `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_concaveOn`,
  `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_add_sq`: two-sided bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ K M a : ℝ}

/-- **The second derivative after one more level** with a nonnegative weight is at least the tilted
mean of the second derivative. The difference is the weight times the variance of the first
derivative. -/
theorem integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (r : ℕ) {ζ : ℕ → ℝ} (h0 : 0 ≤ ζ 0) (δ : ℕ → ℝ) (x : ℝ) :
    ∫ z, deriv (deriv (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1))) (x + δ 0 * z)
        ∂(gaussianReal 0 1).tilted (fun z =>
          ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * z)) ≤
      deriv (deriv (parisiRecursion f (r + 1) ζ δ)) x := by
  obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
    (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have hm := e1.continuous.measurable
  have hO := (e1.lipschitzWith_of_abs_deriv_le e2).isBigO_one_add_abs
  have h1 := parisiRecursionMean_add_const_mul hm hO (measurable_deriv _) e4
    ((measurable_deriv _).pow_const 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (e2 x) 2) (ζ 0) 1 ζ δ x
  have h2 := sq_parisiRecursionMean_le hm hO (measurable_deriv _) e2 1 ζ δ x
  rw [← (deriv_parisiRecursion e1 e2 1 ζ δ).2.2] at h2
  have h3 := parisiRecursion_succ_heat hf hD hf' hD₂ r ζ δ x
  have h4 : parisiRecursion (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1)) 1 ζ δ =
      parisiRecursion f (r + 1) ζ δ := rfl
  rw [h4] at h2
  simp only [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero] at h1 h2 h3
  linarith [mul_le_mul_of_nonneg_left h2 h0]

/-- One step of the recursion: the inequality behind the upper bound of the second derivative. -/
private theorem deriv_deriv_add_sq_deriv_sub_parisiRecursion_one_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (ζ δ : ℕ → ℝ) (h0 : ζ 0 ≤ 1)
    (hM : ∀ x, deriv (deriv f) x + (deriv f x - a) ^ 2 ≤ M) (x : ℝ) :
    deriv (deriv (parisiRecursion f 1 ζ δ)) x + (deriv (parisiRecursion f 1 ζ δ) x - a) ^ 2 ≤
      M := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hsq (x : ℝ) : |deriv f x ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  have hheat (x : ℝ) := parisiRecursion_succ_heat hf hD hf' hD₂ 0 ζ δ x
  simp only [parisiRecursion_zero, zero_add] at hheat
  have h1 (x : ℝ) := parisiRecursionMean_add_const_mul hm hO (measurable_deriv (deriv f)) hD₂
    ((measurable_deriv f).pow_const 2) hsq (ζ 0) 1 ζ δ x
  have h2 (x : ℝ) : deriv (parisiRecursion f 1 ζ δ) x ^ 2 ≤
      parisiRecursionMean f (fun x => deriv f x ^ 2) 1 ζ δ x := by
    rw [(deriv_parisiRecursion hf hD 1 ζ δ).2.2]
    exact sq_parisiRecursionMean_le hm hO (measurable_deriv f) hD 1 ζ δ x
  have hc (c x : ℝ) : parisiRecursionMean f (fun _ => c) 1 ζ δ x = c := by
    have := isProbabilityMeasure_tilted_parisiRecursion hm hO 0 (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    simp [parisiRecursionMean_succ, parisiRecursionMean_zero]
  -- the sum `f'' + (f' - a)² - a²` is linear in `f''`, `(f')²` and `f'`
  have hA : Measurable fun x => deriv (deriv f) x + 1 * deriv f x ^ 2 :=
    (measurable_deriv (deriv f)).add (((measurable_deriv f).pow_const 2).const_mul 1)
  have hAb (x : ℝ) : |deriv (deriv f) x + 1 * deriv f x ^ 2| ≤ D₂ + D ^ 2 := by
    rw [one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hD₂ x) (hsq x))
  have h3 := parisiRecursionMean_mono
    (A := fun x => deriv (deriv f) x + 1 * deriv f x ^ 2 + -2 * a * deriv f x)
    (B := fun _ => M - a ^ 2) hm hO (hA.add ((measurable_deriv f).const_mul _))
    (C := D₂ + D ^ 2 + |-2 * a| * D) (fun x => (abs_add_le _ _).trans (add_le_add (hAb x) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD x) (abs_nonneg _))))
    measurable_const (fun _ => le_rfl) (fun x => by linarith [hM x]) 1 ζ δ x
  rw [hc, parisiRecursionMean_add_const_mul hm hO hA hAb (measurable_deriv f) hD,
    parisiRecursionMean_add_const_mul hm hO (measurable_deriv (deriv f)) hD₂
      ((measurable_deriv f).pow_const 2) hsq, ← (deriv_parisiRecursion hf hD 1 ζ δ).2.2] at h3
  linarith [hheat x, h1 x, mul_le_mul_of_nonneg_left (h2 x) (sub_nonneg.2 h0)]

/-- **The second derivative of the recursion is at least the mean of `f''` along the chain,** for
nonnegative weights. So every lower bound of `f''` whose mean along the chain is known gives a lower
bound of the second derivative of the recursion. -/
theorem parisiRecursionMean_deriv_deriv_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) → ∀ x,
      parisiRecursionMean f (deriv (deriv f)) r ζ δ x ≤ deriv (deriv (parisiRecursion f r ζ δ)) x
  | 0, _, _, _, x => by rw [parisiRecursionMean_zero, parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨e1, e2, -, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hm := hf.continuous.measurable
    have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    have := isProbabilityMeasure_tilted_parisiRecursion hm hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    rw [parisiRecursionMean_succ]
    exact (integral_mono (integrable_parisiRecursionMean hm hO (measurable_deriv _) hD₂ r _ _ _ _ _)
      (.of_bound ((measurable_deriv _).comp (by fun_prop)).aestronglyMeasurable _
        (ae_of_all _ fun z => e4 _)) fun z =>
        parisiRecursionMean_deriv_deriv_le hf hD hf' hD₂ (fun p => δ (p + 1))
          (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _).trans
      (integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ hf hD hf' hD₂ r (hζ 0 r.succ_pos) δ
        x)

/-- **A lower bound of the second derivative passes through the recursion,** for nonnegative
weights. -/
theorem le_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hK : ∀ x, K ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, 0 ≤ ζ p)
    (x : ℝ) : K ≤ deriv (deriv (parisiRecursion f r ζ δ)) x :=
  (le_parisiRecursionMean hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs (measurable_deriv _) hD₂ hK r ζ δ
      x).trans (parisiRecursionMean_deriv_deriv_le hf hD hf' hD₂ δ hζ x)

/-- **An upper bound of `f'' + (f' - a)²` passes through the recursion,** for weights at most `1`
and every number `a`. -/
theorem deriv_deriv_add_sq_deriv_sub_parisiRecursion_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hM : ∀ x, deriv (deriv f) x + (deriv f x - a) ^ 2 ≤ M) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ≤ 1) → ∀ x,
      deriv (deriv (parisiRecursion f r ζ δ)) x + (deriv (parisiRecursion f r ζ δ) x - a) ^ 2 ≤ M
  | 0, _, _, _, x => hM x
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact deriv_deriv_add_sq_deriv_sub_parisiRecursion_one_le h1 h2 h3 h4 ζ δ (hζ 0 r.succ_pos)
      (deriv_deriv_add_sq_deriv_sub_parisiRecursion_le hf hD hf' hD₂ hM _
        fun p hp => hζ _ (Nat.succ_lt_succ hp)) x

/-- **The recursion preserves concavity,** for nonnegative weights. -/
theorem concaveOn_parisiRecursion (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hc : ConcaveOn ℝ univ f) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) →
      ConcaveOn ℝ univ (parisiRecursion f r ζ δ)
  | 0, _, _, _ => hc
  | r + 1, ζ, δ, hζ => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact concaveOn_logMeanExp_comp_add_gaussianReal (hζ 0 r.succ_pos)
      (concaveOn_parisiRecursion hf hO hc _ fun p hp => hζ _ (Nat.succ_lt_succ hp)) (δ 0)
      (fun x => integrable_comp_gaussianReal_of_isBigO hm hO' x _)
      fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _

/-- **A positive second derivative stays positive through the recursion,** for nonnegative
weights. No uniform lower bound is needed. -/
theorem deriv_deriv_parisiRecursion_pos (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h0 : ∀ x, 0 < deriv (deriv f) x) :
    ∀ (r : ℕ) {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) → ∀ x,
      0 < deriv (deriv (parisiRecursion f r ζ δ)) x
  | 0, _, _, _, x => by simpa only [parisiRecursion_zero] using h0 x
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have ih := deriv_deriv_parisiRecursion_pos hf hD hf' hD₂ h0 r (ζ := fun p => ζ (p + 1))
      (fun p => δ (p + 1)) fun p hp => hζ (p + 1) (by omega)
    have hL := e1.lipschitzWith_of_abs_deriv_le e2
    have hexp := hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0)
    have := isProbabilityMeasure_tilted hexp
    refine lt_of_lt_of_le ?_ (integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ hf hD hf' hD₂
      r (hζ 0 r.succ_pos) δ x)
    rw [integral_pos_iff_support_of_nonneg (fun z => (ih _).le) (Integrable.of_bound
      ((measurable_deriv _).comp (by fun_prop)).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact e4 _)),
      Function.support_eq_univ fun z => (ih _).ne', measure_univ]
    exact one_pos

/-- **A two-sided bound of the second derivative** for all functions of the recursion with weights
in `[0, 1]`: if `-K ≤ f''` and `f'' + (f' - a)² ≤ K` for a number `a`, then `|U''| ≤ K`. -/
theorem abs_deriv_deriv_parisiRecursion_le_of_sq_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hK : ∀ x, -K ≤ deriv (deriv f) x)
    (hK' : ∀ x, deriv (deriv f) x + (deriv f x - a) ^ 2 ≤ K)
    {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ K :=
  abs_le.2 ⟨le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hK δ (fun p hp => (hζ p hp).1) x,
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (deriv_deriv_add_sq_deriv_sub_parisiRecursion_le hf hD hf' hD₂ hK' δ
        (fun p hp => (hζ p hp).2) x)⟩

/-- **A two-sided bound of the second derivative** for all functions of the recursion with weights
in `[0, 1]`: if `-K ≤ f''` and `f'' + (f')² ≤ K`, then `|U''| ≤ K`. -/
theorem abs_deriv_deriv_parisiRecursion_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hK : ∀ x, -K ≤ deriv (deriv f) x) (hK' : ∀ x, deriv (deriv f) x + deriv f x ^ 2 ≤ K)
    {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ K :=
  abs_deriv_deriv_parisiRecursion_le_of_sq_sub (a := 0) hf hD hf' hD₂ hK (by simpa using hK') δ hζ x

/-- **The second derivatives in the recursion** of a function with `|f'| ≤ D` and `|f''| ≤ D₂` are
at most `D₂ + D²`, for all weights in `[0, 1]`. -/
theorem abs_deriv_deriv_parisiRecursion_le_add_sq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (r : ℕ) (ζ δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ D₂ + D ^ 2 :=
  abs_deriv_deriv_parisiRecursion_le hf hD hf' hD₂
    (fun x => by linarith [(abs_le.1 (hD₂ x)).1, sq_nonneg D])
    (fun x => (le_abs_self _).trans (abs_deriv_deriv_add_sq_deriv_le hD hD₂ x)) δ hζ x

/-- **A two-sided bound of the second derivative for a concave terminal function:** if `f` is
concave and `-K ≤ f''`, then `|U''| ≤ K` for all nonnegative weights. -/
theorem abs_deriv_deriv_parisiRecursion_le_of_concaveOn (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConcaveOn ℝ univ f)
    (hK : ∀ x, -K ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, 0 ≤ ζ p)
    (x : ℝ) : |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ K := by
  have h1 := le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hK δ hζ x
  have h2 : deriv (deriv (parisiRecursion f r ζ δ)) x ≤ 0 := by
    have hU := concaveOn_parisiRecursion hf.continuous.measurable
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs hc δ hζ
    have h := hU.antitoneOn_deriv (fun y _ => ((deriv_parisiRecursion hf hD r ζ δ).1 y))
    exact (antitoneOn_univ.1 h).deriv_nonpos
  have h3 : 0 ≤ K := by linarith
  exact abs_le.2 ⟨h1, h2.trans h3⟩

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedCramerRao
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The second moments of the derivative in the Parisi recursion grow strictly

Let `f` be a terminal function with bounded first and second derivatives and with
`f''(x) ≥ max (0, A - B cosh (k x))`. This file shows that all functions of the Parisi recursion
with weights in `[0, 1]` have the same property, with the same `A` and with a constant `B` that
increases exponentially in the total variance. As a consequence, the second moments `Φ p` of the
derivative at the level `p` grow: `Φ (p + 1) - Φ p` is at least a constant times the variance
`δ p ^ 2` of the level.

If `f''` is bounded below by a positive number on every bounded interval, then it has such a lower
bound with `A - B E > 0` for every number `E` (`SpinGlasses.exists_max_sub_mul_cosh_le`). So the
constant for the start in `0` is positive, whatever the total variance is.

For one level the difference is the variance of the derivative for a tilted Gaussian measure. The
inequality of Cramér and Rao bounds it from below by the square of the mean of the second
derivative.

## Main results

* `SpinGlasses.exists_max_sub_mul_cosh_le`: the lower bound for a function that is locally bounded
  below by positive numbers.
* `SpinGlasses.max_sub_mul_cosh_le_parisiRecursionMean`: the lower bound passes through the chain.
* `SpinGlasses.max_sub_mul_cosh_le_deriv_deriv_parisiRecursion`: the lower bound of the second
  derivative.
* `SpinGlasses.mul_sq_le_parisiDerivSecondMoment_succ_sub`: the growth of the second moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ A B k : ℝ}

/-- **A lower bound with the function `cosh`.** Let `g` be bounded below by a positive number on
every bounded interval. Then for every number `E` there are `A` and `B ≥ 0` with `B E < A` and
`max (0, A - B cosh x) ≤ g x` for all `x`. -/
theorem exists_max_sub_mul_cosh_le {g : ℝ → ℝ} (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ g x) (E : ℝ) :
    ∃ A B, 0 ≤ B ∧ B * E < A ∧ ∀ x, max 0 (A - B * Real.cosh x) ≤ g x := by
  obtain ⟨R, hR, hR0⟩ := ((Real.tendsto_cosh_atTop.eventually_gt_atTop E).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨κ, hκ, hg⟩ := h R
  have hc := Real.cosh_pos R
  refine ⟨κ, κ / Real.cosh R, by positivity, ?_, fun x => max_le ?_ ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
    exact mul_lt_mul_of_pos_left hR hκ
  · obtain ⟨κ', hκ', hx⟩ := h |x|
    exact hκ'.le.trans (hx x le_rfl)
  · rcases le_total |x| R with hx | hx
    · exact (sub_le_self _ (mul_nonneg (by positivity) (Real.cosh_pos x).le)).trans (hg x hx)
    · obtain ⟨κ', hκ', hx'⟩ := h |x|
      refine le_trans (sub_nonpos.2 ?_) (hκ'.le.trans (hx' x le_rfl))
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hR0])) hκ.le

/-- The constant for one more level. -/
private theorem exp_mul_sum_range_succ (a : ℝ) (r : ℕ) (δ : ℕ → ℝ) :
    Real.exp (a * ∑ p ∈ Finset.range (r + 1), δ p ^ 2) =
      Real.exp (a * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2) * Real.exp (a * δ 0 ^ 2) := by
  rw [← Real.exp_add, Finset.sum_range_succ']
  ring_nf

/-- The functions `max (0, A - B cosh (k ·))` are bounded, so they are square integrable for finite
measures. -/
private theorem memLp_max_sub_mul_cosh (μ : Measure ℝ) [IsFiniteMeasure μ] (hB : 0 ≤ B)
    (x s : ℝ) : MemLp (fun z => max 0 (A - B * Real.cosh (k * (x + s * z)))) 2 μ := by
  have := Real.measurable_cosh
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) |A| (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg A) ((sub_le_self _ (mul_nonneg hB (Real.cosh_pos _).le)).trans
    (le_abs_self A))

/-- The tilted mean of `max (0, A - B cosh (k ·))` for one level of the recursion. -/
private theorem max_sub_mul_cosh_le_integral_tilted_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hB : 0 ≤ B) (r : ℕ) (ζ δ : ℕ → ℝ) (h0 : ζ 0 ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range (r + 1), δ p ^ 2) *
        Real.cosh (k * x)) ≤
      ∫ z, max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) *
        ∑ p ∈ Finset.range r, δ (p + 1) ^ 2) * Real.cosh (k * (x + δ 0 * z)))
          ∂(gaussianReal 0 1).tilted fun z =>
            ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * z) := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have := isProbabilityMeasure_tilted_parisiRecursion hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
    (fun p => δ (p + 1)) (ζ 0) x (δ 0)
  obtain ⟨h3, h4⟩ := integral_cosh_comp_affine_tilted_gaussianReal_le h1 h2
    (by rw [abs_of_nonneg h0.1]; exact h0.2) x (δ 0) k
  have hB' : 0 ≤ B * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ (p + 1) ^ 2) := by
    positivity
  refine max_le (integral_nonneg fun z => le_max_left _ _) (le_trans ?_ (integral_mono
    ((integrable_const A).sub (h3.const_mul _))
    ((memLp_max_sub_mul_cosh _ hB' x (δ 0)).integrable one_le_two) fun z => le_max_right _ _))
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const A) (h3.const_mul _), integral_const_mul,
    exp_mul_sum_range_succ]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← mul_assoc, mul_assoc (B * _)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h4 hB') A

/-- **The lower bound `max (0, A - B cosh (k x))` passes through the chain of the recursion,** for
weights in `[0, 1]`. The constant `B` increases exponentially in the total variance. -/
theorem max_sub_mul_cosh_le_parisiRecursionMean {g : ℝ → ℝ} {C : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) (hB : 0 ≤ B)
    (h : ∀ x, max 0 (A - B * Real.cosh (k * x)) ≤ g x) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x,
      max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
        Real.cosh (k * x)) ≤ parisiRecursionMean f g r ζ δ x
  | 0, _, _, _, x => by simpa [parisiRecursionMean_zero] using h x
  | r + 1, ζ, δ, hζ, x => by
    have hm := hf.continuous.measurable
    have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    have := isProbabilityMeasure_tilted_parisiRecursion hm hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    rw [parisiRecursionMean_succ]
    exact (max_sub_mul_cosh_le_integral_tilted_parisiRecursion hf hD hB r ζ δ (hζ 0 r.succ_pos)
      x).trans (integral_mono ((memLp_max_sub_mul_cosh _ (by positivity) _ _).integrable
        one_le_two) (integrable_parisiRecursionMean hm hO hg hC r _ _ _ _ _) fun z =>
          max_sub_mul_cosh_le_parisiRecursionMean hf hD hg hC hB h (fun p => δ (p + 1))
            (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _)

/-- **The lower bound `max (0, A - B cosh (k x))` of the second derivative passes through the
recursion,** for weights in `[0, 1]`. -/
theorem max_sub_mul_cosh_le_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hB : 0 ≤ B)
    (h : ∀ x, max 0 (A - B * Real.cosh (k * x)) ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ}
    (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
      Real.cosh (k * x)) ≤ deriv (deriv (parisiRecursion f r ζ δ)) x :=
  (max_sub_mul_cosh_le_parisiRecursionMean hf hD (measurable_deriv _) hD₂ hB h δ hζ x).trans
    (parisiRecursionMean_deriv_deriv_le hf hD hf' hD₂ δ (fun p hp => (hζ p hp).1) x)

/-- The variance of `V'` for the tilted measure of one step with a weight in `[0, 1]` is at least
the square of the tilted mean of `V''`, times the variance of the step, if `V` is convex. -/
private theorem sq_mul_sq_integral_deriv_deriv_le {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hD₂ : ∀ x, |deriv (deriv V) x| ≤ D₂) (h0 : ∀ x, 0 ≤ deriv (deriv V) x) {t : ℝ} (ht : 0 ≤ t)
    (x s : ℝ) :
    s ^ 2 * (∫ z, deriv (deriv V) (x + s * z)
        ∂(gaussianReal 0 1).tilted fun z => t * V (x + s * z)) ^ 2 ≤
      ∫ z, deriv V (x + s * z) ^ 2 ∂(gaussianReal 0 1).tilted (fun z => t * V (x + s * z)) -
        (∫ z, deriv V (x + s * z) ∂(gaussianReal 0 1).tilted fun z => t * V (x + s * z)) ^ 2 := by
  obtain ⟨h1, h2⟩ := differentiable_and_deriv_const_mul_comp_affine hV t x s
  obtain ⟨h3, h4⟩ := differentiable_and_deriv_const_mul_comp_affine hV' (t * s) x s
  obtain ⟨h5, h6⟩ := differentiable_and_deriv_const_mul_comp_affine hV' 1 x s
  have hb (a : ℝ) {g : ℝ → ℝ} {c : ℝ} (hg : ∀ x, |g x| ≤ c) (z : ℝ) :
      |a * g (x + s * z)| ≤ |a| * c := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  have hF (z : ℝ) : |deriv (fun z => t * V (x + s * z)) z| ≤ |t * s| * D := by
    rw [h2]; exact hb _ hD z
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le h1 hF)
  have h := sq_integral_deriv_tilted_gaussianReal_le_mul_variance h1 hF (by rw [h2]; exact h3)
    (D₂ := |t * s * s| * D₂) (by rw [h2, h4]; exact hb _ hD₂) h5
    (C := |1 * s| * D₂) (by rw [h6]; exact hb _ hD₂)
  rw [h2, h4, h6, variance_eq_sub (memLp_two_tilted_gaussianReal_of_isBigO h1 hF
    h5.continuous.measurable (isBigO_one_add_abs_of_forall_abs_le (hb 1 hD)))] at h
  simp only [one_mul, integral_const_mul, mul_pow, Pi.pow_apply] at h
  refine h.trans (mul_le_of_le_one_left ?_ (sub_le_self _ (mul_nonneg ?_ (integral_nonneg fun z =>
    h0 _))))
  · have h7 := variance_nonneg (fun z => deriv V (x + s * z))
      ((gaussianReal 0 1).tilted fun z => t * V (x + s * z))
    rwa [variance_eq_sub (memLp_two_tilted_gaussianReal_of_isBigO h1 hF (by
      have := measurable_deriv V; fun_prop) (isBigO_one_add_abs_of_forall_abs_le fun z => hD _))]
      at h7
  · rw [mul_assoc]
    exact mul_nonneg ht (mul_self_nonneg s)

/-- The growth of the second moments of the derivative at the first level. -/
private theorem mul_sq_le_parisiDerivSecondMoment_one_sub_zero (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hB : 0 ≤ B)
    (h : ∀ x, max 0 (A - B * Real.cosh (k * x)) ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ q < r + 1, ζ q ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    δ 0 ^ 2 * max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) *
      ∑ q ∈ Finset.range (r + 1), δ q ^ 2) * Real.cosh (k * x)) ^ 2 ≤
        parisiDerivSecondMoment f (r + 1) ζ δ 1 x - parisiDerivSecondMoment f (r + 1) ζ δ 0 x := by
  have hlow := max_sub_mul_cosh_le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hB h
    (fun p => δ (p + 1)) fun p (hp : p < r) => hζ _ (Nat.succ_lt_succ hp)
  obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
    (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have := isProbabilityMeasure_tilted_parisiRecursion hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
    (fun p => δ (p + 1)) (ζ 0) x (δ 0)
  have h1 := sq_mul_sq_integral_deriv_deriv_le e1 e2 e3 e4 (fun x =>
    (le_max_left _ _).trans (hlow x)) (hζ 0 r.succ_pos).1 x (δ 0)
  have hderiv := congrFun (deriv_parisiRecursion hf hD (r + 1) ζ δ).2.2 x
  rw [parisiRecursionMean_succ, ← (deriv_parisiRecursion hf hD _ _ _).2.2] at hderiv
  rw [parisiDerivSecondMoment_succ_eq_integral f r.zero_le, parisiDerivSecondMoment_zero, hderiv]
  simp only [parisiDerivSecondMoment_zero]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) ?_ 2)
    (sq_nonneg _)).trans h1
  refine (max_sub_mul_cosh_le_integral_tilted_parisiRecursion hf hD hB r ζ δ (hζ 0 r.succ_pos)
    x).trans (integral_mono ((memLp_max_sub_mul_cosh _ (by positivity) _ _).integrable one_le_two)
      (.of_bound
        (Measurable.aestronglyMeasurable (by have := measurable_deriv (deriv (parisiRecursion f r
          (fun p => ζ (p + 1)) fun p => δ (p + 1))); fun_prop)) _ (ae_of_all _ fun z => e4 _))
        fun z => hlow _)

/-- **The growth of the second moments of the derivative.** If `f''(x) ≥ max (0, A - B cosh (k x))`,
then the difference of the second moments of the derivative at two consecutive levels is at least a
constant times the variance of the level. The constant depends only on the starting point, on the
total variance, and on the bounds of `f`. It is positive if `B` is small. -/
theorem mul_sq_le_parisiDerivSecondMoment_succ_sub (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hB : 0 ≤ B)
    (h : ∀ x, max 0 (A - B * Real.cosh (k * x)) ≤ deriv (deriv f) x) :
    ∀ {p r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), p < r → (∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) → ∀ x,
      δ p ^ 2 * max 0 (A - B * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ q ∈ Finset.range r, δ q ^ 2) *
        Real.cosh (k * x)) ^ 2 ≤
          parisiDerivSecondMoment f r ζ δ (p + 1) x - parisiDerivSecondMoment f r ζ δ p x
  | _, 0, _, _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | 0, _ + 1, _, δ, _, hζ, x =>
    mul_sq_le_parisiDerivSecondMoment_one_sub_zero hf hD hf' hD₂ hB h δ hζ x
  | p + 1, r + 1, ζ, δ, hp, hζ, x => by
    have hp' := Nat.lt_of_succ_lt_succ hp
    have hm := hf.continuous.measurable
    have := isProbabilityMeasure_tilted_parisiRecursion hm
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    set ν := (gaussianReal 0 1).tilted fun z => ζ 0 * parisiRecursion f r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (x + δ 0 * z) with hν
    have hi (q : ℕ) : Integrable (fun z => parisiDerivSecondMoment f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) q (x + δ 0 * z)) ν := by
      refine .of_bound (Measurable.aestronglyMeasurable (by
        have := measurable_parisiDerivSecondMoment hm r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) q
        fun_prop)) (D ^ 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg ..)]
      exact parisiDerivSecondMoment_le hf hD ..
    have hle (z : ℝ) := mul_sq_le_parisiDerivSecondMoment_succ_sub hf hD hf' hD₂ hB h
      (fun p => δ (p + 1)) hp' (fun q hq => hζ _ (Nat.succ_lt_succ hq)) (x + δ 0 * z)
    have hsq := (memLp_max_sub_mul_cosh (A := A) (k := k) ν (by positivity : 0 ≤ B *
      Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ q ∈ Finset.range r, δ (q + 1) ^ 2)) x (δ 0)).integrable_sq
    rw [parisiDerivSecondMoment_succ_eq_integral f (Nat.succ_le_of_lt hp'),
      parisiDerivSecondMoment_succ_eq_integral f hp'.le, ← hν, ← integral_sub (hi _) (hi _)]
    refine le_trans ?_ (integral_mono (hsq.const_mul _) ((hi _).sub (hi _)) hle)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (le_max_left _ _)
      (max_sub_mul_cosh_le_integral_tilted_parisiRecursion hf hD hB r ζ δ (hζ 0 r.succ_pos) x) 2)
      (sq_integral_le_integral_sq hsq)) (sq_nonneg _)

end SpinGlasses

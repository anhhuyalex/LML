/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExpTangent
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement

/-!
# The tangent of the Parisi recursion in the weights

For a convex terminal function `f` the Parisi recursion is a convex function of the starting point
and of the weights together. This file proves the inequality of the tangent, with an explicit
derivative in the weights: if `Φ p` is the second moment of the derivative at the level `p` for the
weights `ζ₀`, then
`U_ζ(x) ≥ U_ζ₀(y) + U_ζ₀'(y) (x - y) + ∑ p, (ζ p - ζ₀ p) / 2 * δ p ^ 2 * Φ p`
up to an error of the order `∑ p, δ p ^ 4`. The error vanishes if the levels are subdivided. It is
present because `Φ` changes inside of a level.

For the Sherrington-Kirkpatrick model the convexity of the Parisi functional is due to Auffinger and
Chen. Their proof uses a variational formula in continuous time. Here one level is one application
of the Gibbs variational principle.

## Main results

* `SpinGlasses.parisiDerivSecondMoment_succ_eq_integral`: the second moments for one more level.
* `SpinGlasses.tangent_sub_le_parisiRecursion`: the inequality of the tangent.

## References

* A. Auffinger, W.-K. Chen, *The Parisi formula has a unique minimizer*, 2015.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L : ℝ}

/-- The second moments of the derivative are measurable in the starting point. -/
theorem measurable_parisiDerivSecondMoment (hf : Measurable f) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) :
    Measurable (parisiDerivSecondMoment f r ζ δ p) :=
  measurable_parisiRecursionMean (measurable_parisiRecursion hf _ _ _)
    ((measurable_deriv _).pow_const 2) _ _ _

/-- The second moment at the level `0` is the square of the derivative of the recursion. -/
theorem parisiDerivSecondMoment_zero (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ 0 x = deriv (parisiRecursion f r ζ δ) x ^ 2 := by
  simp only [parisiDerivSecondMoment_def, parisiRecursionMean_zero, Nat.sub_zero, zero_add]

/-- **The second moments for one more level** are the tilted means of the second moments. -/
theorem parisiDerivSecondMoment_succ_eq_integral (f : ℝ → ℝ) {r p : ℕ} (hp : p ≤ r)
    (ζ δ : ℕ → ℝ) (x : ℝ) : parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) x =
      ∫ z, parisiDerivSecondMoment f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p (x + δ 0 * z)
        ∂(gaussianReal 0 1).tilted fun z =>
          ζ 0 * parisiRecursion f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) (x + δ 0 * z) := by
  have h := parisiRecursion_add_levels f (r - p) p (fun q => ζ (q + 1)) fun q => δ (q + 1)
  rw [Nat.add_sub_cancel' hp] at h
  simp only [parisiDerivSecondMoment_def, parisiRecursionMean_succ, Nat.add_sub_add_right,
    add_right_comm p 1, h]

/-- A finite linear combination of the second moments minus a constant is bounded, and its tilted
mean is computed term by term. -/
private theorem abs_le_and_integral_sum_mul_parisiDerivSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (r : ℕ) (ζ δ a : ℕ → ℝ) (c y : ℝ) :
    (∀ z, |∑ p ∈ Finset.range r,
        a p * parisiDerivSecondMoment f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p z - c| ≤
      ∑ p ∈ Finset.range r, |a p| * D ^ 2 + |c|) ∧
    ∫ z, (∑ p ∈ Finset.range r, a p * parisiDerivSecondMoment f r (fun q => ζ (q + 1))
        (fun q => δ (q + 1)) p (y + δ 0 * z) - c) ∂(gaussianReal 0 1).tilted (fun z =>
          ζ 0 * parisiRecursion f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) (y + δ 0 * z)) =
      ∑ p ∈ Finset.range r, a p * parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) y - c := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have := isProbabilityMeasure_tilted_parisiRecursion hm hO r (fun q => ζ (q + 1))
    (fun q => δ (q + 1)) (ζ 0) y (δ 0)
  have hb (p : ℕ) (z : ℝ) : |parisiDerivSecondMoment f r (fun q => ζ (q + 1))
      (fun q => δ (q + 1)) p z| ≤ D ^ 2 := by
    rw [abs_of_nonneg (by apply parisiDerivSecondMoment_nonneg)]
    apply parisiDerivSecondMoment_le hf hD
  have hi (p : ℕ) := (Integrable.of_bound (((measurable_parisiDerivSecondMoment hm r
    (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p).comp (by fun_prop :
      Measurable fun z => y + δ 0 * z)).aestronglyMeasurable (μ := (gaussianReal 0 1).tilted
        fun z => ζ 0 * parisiRecursion f r (fun q => ζ (q + 1)) (fun q => δ (q + 1))
          (y + δ 0 * z))) (D ^ 2) (ae_of_all _ fun z => hb p _)).const_mul (a p)
  refine ⟨fun z => (abs_sub _ _).trans (add_le_add_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)) _), ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb p z) (abs_nonneg _)
  · refine (integral_sub (integrable_finsetSum _ fun p _ => hi p) (integrable_const c)).trans ?_
    rw [integral_finsetSum _ fun p _ => hi p, integral_const, probReal_univ, one_smul]
    refine congrArg (· - c) (Finset.sum_congr rfl fun p hp => ?_)
    rw [parisiDerivSecondMoment_succ_eq_integral f (Finset.mem_range.1 hp).le,
      ← integral_const_mul]
    rfl

/-- **The tangent of the Parisi recursion in the weights and in the starting point.** Let `f` be
convex, let `ζ₀` be weights in `[0, 1]` and let `ζ` be positive weights. Let `L` bound the second
derivatives of the functions of the recursion for weights in `[0, 1]`. Then the tangent at the
weights `ζ₀` and at the starting point `y` is below the recursion, up to the error
`∑ p, ζ₀ p ^ 2 / (2 ζ p) * (δ p ^ 4 * L ^ 2)`. -/
theorem tangent_sub_le_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) :
    ∀ {r : ℕ} {ζ ζ₀ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 < ζ p) →
      (∀ p < r, ζ₀ p ∈ Icc (0 : ℝ) 1) → ∀ x y,
        parisiRecursion f r ζ₀ δ y + deriv (parisiRecursion f r ζ₀ δ) y * (x - y) +
            (∑ p ∈ Finset.range r,
              (ζ p - ζ₀ p) / 2 * δ p ^ 2 * parisiDerivSecondMoment f r ζ₀ δ p y -
              ∑ p ∈ Finset.range r, ζ₀ p ^ 2 / (2 * ζ p) * (δ p ^ 4 * L ^ 2)) ≤
          parisiRecursion f r ζ δ x
  | 0, _, _, _, _, _, x, y => by
    simp only [parisiRecursion_zero, Finset.range_zero, Finset.sum_empty, sub_zero, add_zero]
    rcases lt_trichotomy x y with h | rfl | h
    · have := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hf y).hasDerivAt
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
      linarith
    · simp
    · have := hc.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hf y).hasDerivAt
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
      linarith
  | r + 1, ζ, ζ₀, δ, hζ, hζ₀, x, y => by
    have hm := hf.continuous.measurable
    have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ₀ (p + 1)) fun p => δ (p + 1)
    have hΦm := measurable_parisiDerivSecondMoment hm r (fun p => ζ₀ (p + 1)) fun p => δ (p + 1)
    obtain ⟨hR1, hR2⟩ := abs_le_and_integral_sum_mul_parisiDerivSecondMoment hf hD r ζ₀ δ
      (fun p => (ζ (p + 1) - ζ₀ (p + 1)) / 2 * δ (p + 1) ^ 2) (∑ p ∈ Finset.range r,
        ζ₀ (p + 1) ^ 2 / (2 * ζ (p + 1)) * (δ (p + 1) ^ 4 * L ^ 2)) y
    have hstep := tangent_le_logMeanExp_gaussianReal
      (contDiff_one_iff_deriv.2 ⟨h1, h3.continuous⟩) h2
      (measurable_parisiRecursion hm r (fun p => ζ (p + 1)) fun p => δ (p + 1))
      (isBigO_parisiRecursion hm hO r _ _) (by fun_prop) hR1
      (tangent_sub_le_parisiRecursion hf hD hf' hD₂ hc hL (fun p => δ (p + 1))
        (fun p hp => hζ _ (Nat.succ_lt_succ hp)) fun p hp => hζ₀ _ (Nat.succ_lt_succ hp))
      (hζ₀ 0 r.succ_pos).1 (hζ 0 r.succ_pos) (δ 0) x y
    have hu : ∫ z, deriv (parisiRecursion f r (fun p => ζ₀ (p + 1)) fun p => δ (p + 1))
        (y + δ 0 * z) ∂(gaussianReal 0 1).tilted (fun z => ζ₀ 0 * parisiRecursion f r
          (fun p => ζ₀ (p + 1)) (fun p => δ (p + 1)) (y + δ 0 * z)) =
        deriv (parisiRecursion f (r + 1) ζ₀ δ) y := by
      rw [(deriv_parisiRecursion hf hD _ _ _).2.2, (deriv_parisiRecursion hf hD _ _ _).2.2,
        parisiRecursionMean_succ]
    have hw := parisiDerivSecondMoment_succ_eq_integral f r.zero_le ζ₀ δ y
    simp only [parisiDerivSecondMoment_zero] at hw
    have hinc := parisiDerivSecondMoment_succ_sub_le hf hD hf' hD₂ hL r.succ_pos hζ₀ δ y
    rw [hR2, hu, ← hw, ← parisiRecursion_succ, ← parisiRecursion_succ] at hstep
    rw [zero_add, parisiDerivSecondMoment_zero] at hinc
    rw [Finset.sum_range_succ', Finset.sum_range_succ', parisiDerivSecondMoment_zero]
    have h5 : 0 ≤ ζ₀ 0 ^ 2 / (2 * ζ 0) := div_nonneg (sq_nonneg _)
      (mul_nonneg zero_le_two (hζ 0 r.succ_pos).le)
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc (sq_nonneg (δ 0))) h5]

end SpinGlasses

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
* `SpinGlasses.affine_sub_cosh_le_parisiRecursion_succ`: one more level in an affine lower bound.
* `SpinGlasses.affine_sub_le_parisiRecursion`: an affine lower bound with a changed slope.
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

/-- The recursion after the first level. -/
local notation "𝓤[" f ", " r ", " ζ ", " δ "]" =>
  parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1))

/-- The second moment at the level `p` for the recursion after the first level. -/
local notation "𝓢[" f ", " r ", " ζ ", " δ "; " p "]" =>
  parisiDerivSecondMoment f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) p

/-- The tilted mean over the first level of a linear combination of the second moments, of the
first derivative, of a constant and of the function `cosh (k ·)`. -/
private theorem integrable_and_le_integral_sum_mul_parisiDerivSecondMoment
    (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) {r n : ℕ} (hn : n ≤ r + 1)
    {ζ : ℕ → ℝ} (h0 : ζ 0 ∈ Icc (0 : ℝ) 1) (δ a : ℕ → ℝ) (e c k y : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    Integrable (fun z => ∑ p ∈ Finset.range n, a p * 𝓢[f, r, ζ, δ; p] (y + δ 0 * z) +
        e * deriv 𝓤[f, r, ζ, δ] (y + δ 0 * z) - c - Q * Real.cosh (k * (y + δ 0 * z)))
      ((gaussianReal 0 1).tilted fun z => ζ 0 * 𝓤[f, r, ζ, δ] (y + δ 0 * z)) ∧
    ∑ p ∈ Finset.range n, a p * parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) y +
        e * deriv (parisiRecursion f (r + 1) ζ δ) y - c -
        Q * (Real.exp ((k ^ 2 / 2 + |k| * D) * δ 0 ^ 2) * Real.cosh (k * y)) ≤
      ∫ z, (∑ p ∈ Finset.range n, a p * 𝓢[f, r, ζ, δ; p] (y + δ 0 * z) +
        e * deriv 𝓤[f, r, ζ, δ] (y + δ 0 * z) - c - Q * Real.cosh (k * (y + δ 0 * z)))
        ∂(gaussianReal 0 1).tilted fun z => ζ 0 * 𝓤[f, r, ζ, δ] (y + δ 0 * z) := by
  have hm := hf.continuous.measurable
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have := isProbabilityMeasure_tilted_parisiRecursion hm
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs r (fun q => ζ (q + 1))
    (fun q => δ (q + 1)) (ζ 0) y (δ 0)
  obtain ⟨hc, hc'⟩ := integral_cosh_comp_affine_tilted_gaussianReal_le h1 h2
    (abs_le.2 ⟨by linarith [h0.1], h0.2⟩) y (δ 0) k
  have hu : ∫ z, deriv 𝓤[f, r, ζ, δ] (y + δ 0 * z)
      ∂(gaussianReal 0 1).tilted (fun z => ζ 0 * 𝓤[f, r, ζ, δ] (y + δ 0 * z)) =
        deriv (parisiRecursion f (r + 1) ζ δ) y := by
    rw [(deriv_parisiRecursion hf hD _ _ _).2.2, (deriv_parisiRecursion hf hD _ _ _).2.2,
      parisiRecursionMean_succ]
  set ν := (gaussianReal 0 1).tilted fun z => ζ 0 * 𝓤[f, r, ζ, δ] (y + δ 0 * z) with hν
  have hi (p : ℕ) : Integrable (fun z => a p * 𝓢[f, r, ζ, δ; p] (y + δ 0 * z)) ν := by
    refine (Integrable.of_bound (Measurable.aestronglyMeasurable (by
      have := measurable_parisiDerivSecondMoment hm r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p
      fun_prop)) (D ^ 2) (ae_of_all _ fun z => ?_)).const_mul (a p)
    rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg ..)]
    exact parisiDerivSecondMoment_le hf hD ..
  have hs := integrable_finsetSum (Finset.range n) fun p _ => hi p
  have hd : Integrable (fun z => e * deriv 𝓤[f, r, ζ, δ] (y + δ 0 * z)) ν :=
    (Integrable.of_bound (Measurable.aestronglyMeasurable (by
      have := measurable_deriv 𝓤[f, r, ζ, δ]; fun_prop)) D (ae_of_all _ fun z => h2 _)).const_mul e
  refine ⟨((hs.add hd).sub (integrable_const c)).sub (hc.const_mul Q), ?_⟩
  have he := (integral_sub ((hs.add hd).sub (integrable_const c)) (hc.const_mul Q)).trans
    (congrArg (· - _) ((integral_sub (hs.add hd) (integrable_const c)).trans
      (congrArg (· - _) (integral_add hs hd))))
  simp only [Pi.add_apply, Pi.sub_apply] at he
  rw [he, integral_finsetSum _ fun p _ => hi p, integral_const_mul, integral_const_mul, hu,
    integral_const, probReal_univ, one_smul]
  refine sub_le_sub (le_of_eq (congrArg (· + _ - _) (Finset.sum_congr rfl fun p hp => ?_)))
    (mul_le_mul_of_nonneg_left hc' hQ)
  rw [parisiDerivSecondMoment_succ_eq_integral f (by have := Finset.mem_range.1 hp; omega),
    ← integral_const_mul]

/-- **One more level in an affine lower bound of the recursion.** Let `ζ` and `ζ₀` be two sequences
of weights. Suppose that the recursion for `ζ` after the first level is at least an affine function
at the points that occur in the step. The slope of the affine function is a combination of the
derivative for `ζ₀` and of a constant, and its value is the recursion for `ζ₀` plus a combination
of the second moments, of the derivative, of a constant and of `cosh`. Then the whole recursion
satisfies an inequality of the same form. The new term is
`(ζ 0 - ζ₀ 0) δ 0 ^ 2 u (s u + c - u / 2)`, where `u` is the derivative and `s u + c` the slope. -/
theorem affine_sub_cosh_le_parisiRecursion_succ (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {r n : ℕ} (hn : n ≤ r + 1)
    {ζ ζ₀ : ℕ → ℝ} (hζ : 0 < ζ 0) (hζ₀ : ∀ p < r + 1, ζ₀ p ∈ Icc (0 : ℝ) 1) (δ a : ℕ → ℝ)
    {s c e c₀ k Q x y : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ z, 𝓤[f, r, ζ₀, δ] (y + δ 0 * z) + (s * deriv 𝓤[f, r, ζ₀, δ] (y + δ 0 * z) + c) *
          (x - y + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y) +
        (∑ p ∈ Finset.range n, a p * 𝓢[f, r, ζ₀, δ; p] (y + δ 0 * z) +
          e * deriv 𝓤[f, r, ζ₀, δ] (y + δ 0 * z) - c₀ - Q * Real.cosh (k * (y + δ 0 * z))) ≤
      𝓤[f, r, ζ, δ] (x + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y +
        δ 0 * z)) :
    parisiRecursion f (r + 1) ζ₀ δ y +
        (s * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + c) * (x - y) +
        (∑ p ∈ Finset.range n, a p * parisiDerivSecondMoment f (r + 1) ζ₀ δ (p + 1) y +
          e * deriv (parisiRecursion f (r + 1) ζ₀ δ) y - c₀ -
          Q * (Real.exp ((k ^ 2 / 2 + |k| * D) * δ 0 ^ 2) * Real.cosh (k * y))) +
        (ζ 0 - ζ₀ 0) * (δ 0 ^ 2 * (deriv (parisiRecursion f (r + 1) ζ₀ δ) y *
          (s * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + c -
            deriv (parisiRecursion f (r + 1) ζ₀ δ) y / 2))) ≤
      parisiRecursion f (r + 1) ζ δ x + ζ₀ 0 ^ 2 / (2 * ζ 0) * (δ 0 ^ 4 * L ^ 2) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  obtain ⟨h1, h2, h3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
    (fun p => ζ₀ (p + 1)) fun p => δ (p + 1)
  have := isProbabilityMeasure_tilted_parisiRecursion hm hO r (fun q => ζ₀ (q + 1))
    (fun q => δ (q + 1)) (ζ₀ 0) y (δ 0)
  obtain ⟨hR, hR'⟩ := integrable_and_le_integral_sum_mul_parisiDerivSecondMoment hf hD hn
    (hζ₀ 0 r.succ_pos) δ a e c₀ k y hQ
  have hu : ∫ z, deriv 𝓤[f, r, ζ₀, δ] (y + δ 0 * z)
      ∂(gaussianReal 0 1).tilted (fun z => ζ₀ 0 * 𝓤[f, r, ζ₀, δ] (y + δ 0 * z)) =
        deriv (parisiRecursion f (r + 1) ζ₀ δ) y := by
    rw [(deriv_parisiRecursion hf hD _ _ _).2.2, (deriv_parisiRecursion hf hD _ _ _).2.2,
      parisiRecursionMean_succ]
  have hd : Integrable (fun z => deriv 𝓤[f, r, ζ₀, δ] (y + δ 0 * z)) ((gaussianReal 0 1).tilted
      fun z => ζ₀ 0 * 𝓤[f, r, ζ₀, δ] (y + δ 0 * z)) :=
    .of_bound (Measurable.aestronglyMeasurable (by
      have := measurable_deriv 𝓤[f, r, ζ₀, δ]; fun_prop)) D (ae_of_all _ fun z => h2 _)
  have hstep := affine_le_logMeanExp_gaussianReal (S := fun v => s * deriv 𝓤[f, r, ζ₀, δ] v + c)
    (R := fun v => ∑ p ∈ Finset.range n, a p * 𝓢[f, r, ζ₀, δ; p] v +
      e * deriv 𝓤[f, r, ζ₀, δ] v - c₀ - Q * Real.cosh (k * v)) (x := x)
    (contDiff_one_iff_deriv.2 ⟨h1, h3.continuous⟩) h2 (measurable_parisiRecursion hm r _ _)
    (isBigO_parisiRecursion hm hO r _ _) (hζ₀ 0 r.succ_pos).1 hζ hu
    ((hd.const_mul s).add (integrable_const c)) hR h
  have hw := parisiDerivSecondMoment_succ_eq_integral f r.zero_le ζ₀ δ y
  simp only [parisiDerivSecondMoment_zero] at hw
  have hinc := parisiDerivSecondMoment_succ_sub_le hf hD hf' hD₂ hL r.succ_pos hζ₀ δ y
  rw [integral_add (hd.const_mul s) (integrable_const c), integral_const_mul, hu, integral_const,
    probReal_univ, one_smul, ← hw, ← parisiRecursion_succ, ← parisiRecursion_succ] at hstep
  rw [zero_add, parisiDerivSecondMoment_zero] at hinc
  have h5 : 0 ≤ ζ₀ 0 ^ 2 / (2 * ζ 0) := by positivity
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc (sq_nonneg (δ 0))) h5]

/-- **An affine lower bound of the Parisi recursion, with a slope that differs from the derivative
by a constant.** Suppose that the terminal function satisfies
`f y + (f' y + c) (x - y) - Q cosh (k y) ≤ f x` for `|x - y| ≤ M`. Then the recursion for the
weights `ζ` satisfies an inequality of the same form with the recursion for the weights `ζ₀`. Its
value has two more terms: the derivative in the direction `ζ - ζ₀`, and `c` times the derivative in
the starting point times the total variance with the weights `ζ - ζ₀`. The number `Q` is multiplied
by an exponential function of the total variance, and there is the error
`∑ p, ζ₀ p ^ 2 / (2 ζ p) * (δ p ^ 4 * L ^ 2)`. -/
theorem affine_sub_le_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {c k M Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ x y, |x - y| ≤ M → f y + (deriv f y + c) * (x - y) - Q * Real.cosh (k * y) ≤ f x) :
    ∀ {r : ℕ} {ζ ζ₀ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 < ζ p) →
      (∀ p < r, ζ₀ p ∈ Icc (0 : ℝ) 1) → ∀ x y,
      |x - y| + D * ∑ p ∈ Finset.range r, δ p ^ 2 * |ζ p - ζ₀ p| ≤ M →
        parisiRecursion f r ζ₀ δ y + (deriv (parisiRecursion f r ζ₀ δ) y + c) * (x - y) +
            (∑ p ∈ Finset.range r,
              (ζ p - ζ₀ p) / 2 * δ p ^ 2 * parisiDerivSecondMoment f r ζ₀ δ p y +
              c * (∑ p ∈ Finset.range r, (ζ p - ζ₀ p) * δ p ^ 2) *
                deriv (parisiRecursion f r ζ₀ δ) y -
              ∑ p ∈ Finset.range r, ζ₀ p ^ 2 / (2 * ζ p) * (δ p ^ 4 * L ^ 2) -
              Q * Real.exp ((k ^ 2 / 2 + |k| * D) * ∑ p ∈ Finset.range r, δ p ^ 2) *
                Real.cosh (k * y)) ≤
          parisiRecursion f r ζ δ x
  | 0, _, _, _, _, _, x, y, hxy => by
    have h1 := h x y (by simpa using hxy)
    simp only [parisiRecursion_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul,
      Real.exp_zero, mul_one, add_zero, sub_zero]
    linarith
  | r + 1, ζ, ζ₀, δ, hζ, hζ₀, x, y, hxy => by
    have hu := (parisiRecursion_derivative_bounds hf hD hf' hD₂ (r + 1) ζ₀ δ).2.1 y
    have hshift : |(ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y| ≤
        D * (δ 0 ^ 2 * |ζ 0 - ζ₀ 0|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (δ 0)), mul_comm D, mul_comm (δ 0 ^ 2)]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    rw [Finset.sum_range_succ', mul_add] at hxy
    have hstep := affine_sub_cosh_le_parisiRecursion_succ hf hD hf' hD₂ hL (n := r) r.le_succ
      (hζ 0 r.succ_pos) hζ₀ δ (fun p => (ζ (p + 1) - ζ₀ (p + 1)) / 2 * δ (p + 1) ^ 2) (s := 1)
      (c := c) (e := c * ∑ p ∈ Finset.range r, (ζ (p + 1) - ζ₀ (p + 1)) * δ (p + 1) ^ 2)
      (c₀ := ∑ p ∈ Finset.range r, ζ₀ (p + 1) ^ 2 / (2 * ζ (p + 1)) * (δ (p + 1) ^ 4 * L ^ 2))
      (k := k) (x := x) (y := y) (mul_nonneg hQ (Real.exp_pos ((k ^ 2 / 2 + |k| * D) *
        ∑ p ∈ Finset.range r, δ (p + 1) ^ 2)).le) fun z => by
      have hx : x + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + δ 0 * z -
          (y + δ 0 * z) =
            x - y + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y := by ring
      have ih := affine_sub_le_parisiRecursion hf hD hf' hD₂ hL hQ h (fun p => δ (p + 1))
        (fun p hp => hζ _ (Nat.succ_lt_succ hp)) (fun p hp => hζ₀ _ (Nat.succ_lt_succ hp))
        (x + (ζ 0 - ζ₀ 0) * δ 0 ^ 2 * deriv (parisiRecursion f (r + 1) ζ₀ δ) y + δ 0 * z)
        (y + δ 0 * z) (by rw [hx]; linarith [abs_add_le (x - y) ((ζ 0 - ζ₀ 0) * δ 0 ^ 2 *
          deriv (parisiRecursion f (r + 1) ζ₀ δ) y)])
      rw [hx] at ih
      rwa [one_mul]
    simp only [Finset.sum_range_succ', parisiDerivSecondMoment_zero, mul_add, Real.exp_add]
    linarith

/-- **The tangent of the Parisi recursion in the weights and in the starting point.** Let `f` be
convex, let `ζ₀` be weights in `[0, 1]` and let `ζ` be positive weights. Let `L` bound the second
derivatives of the functions of the recursion for weights in `[0, 1]`. Then the tangent at the
weights `ζ₀` and at the starting point `y` is below the recursion, up to the error
`∑ p, ζ₀ p ^ 2 / (2 ζ p) * (δ p ^ 4 * L ^ 2)`. -/
theorem tangent_sub_le_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {r : ℕ} {ζ ζ₀ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, 0 < ζ p) (hζ₀ : ∀ p < r, ζ₀ p ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    parisiRecursion f r ζ₀ δ y + deriv (parisiRecursion f r ζ₀ δ) y * (x - y) +
        (∑ p ∈ Finset.range r,
          (ζ p - ζ₀ p) / 2 * δ p ^ 2 * parisiDerivSecondMoment f r ζ₀ δ p y -
          ∑ p ∈ Finset.range r, ζ₀ p ^ 2 / (2 * ζ p) * (δ p ^ 4 * L ^ 2)) ≤
      parisiRecursion f r ζ δ x := by
  have h := affine_sub_le_parisiRecursion hf hD hf' hD₂ hL (c := 0) (k := 0) le_rfl
    (fun x y (_ : |x - y| ≤ _) => by
      rw [zero_mul, sub_zero, add_zero]
      rcases lt_trichotomy x y with h | rfl | h
      · have := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) h (hf y).hasDerivAt
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
        linarith
      · simp
      · have := hc.le_slope_of_hasDerivAt (mem_univ y) (mem_univ x) h (hf y).hasDerivAt
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
        linarith) δ hζ hζ₀ x y le_rfl
  simpa only [zero_mul, add_zero, sub_zero] using h

end SpinGlasses

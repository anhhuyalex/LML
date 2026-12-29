/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison

/-!
# The increase of the second moments of the Parisi recursion in the starting point

Let the terminal function `f` of the recursion be even, with `|f'| ≤ L`, and suppose that
`f'' x ≥ a exp (-b x²)` with `b > 0`. The second moments of the derivatives along the chain are
nondecreasing in the absolute value `|x|` of the starting point
(`SpinGlasses.parisiDerivSecondMoment_le_of_abs_le`). This file proves a quantitative version. For
`|x| ≤ |x'|` the increase is at least a constant times `exp (-β x²) - exp (-β x'²)`, where `β` and
the constant depend only on `a`, `b`, `L` and the variances of the levels. They do not depend on the
number of levels or on the weights in `[0, 1]`. So the bound can be used for paths that are limits
of step paths.

The lower bound `a exp (-b x²)` of a second derivative passes through a step of the recursion, with
a larger `b` and a smaller `a`. A function with this lower bound has a derivative whose square grows
at least like `exp (-2 b x²) - exp (-2 b x'²)`, and this growth passes through the chain.

## Main results

* `SpinGlasses.mul_exp_sub_exp_le_parisiRecursionMean_sub`: growth in `|x|` passes through the
  chain.
* `SpinGlasses.mul_exp_neg_mul_sq_le_deriv_deriv_parisiRecursion`: the second derivative of the
  recursion has a Gaussian lower bound.
* `SpinGlasses.mul_exp_sub_exp_le_parisiDerivSecondMoment_sub`: the increase of the second moments.
* `SpinGlasses.exists_pos_parisiDerivSecondMoment_add_mul_le`: the second moments grow at least
  linearly in the variance of the first level, if this level has the weight `0`.
-/

public section

open MeasureTheory Set Asymptotics Filter ProbabilityTheory

namespace SpinGlasses

variable {f A : ℝ → ℝ} {L C D₂ a b c B x x' : ℝ}

/-- **Growth in `|x|` passes through the chain of the recursion.** Let `f` be even and convex with
`|f'| ≤ L`, and suppose that `A x' - A x ≥ c (exp (-b x²) - exp (-b x'²))` for `|x| ≤ |x'|`. Then
the mean of `A` along the chain has the same property, with `b ∏ (1 + δ p ^ 2) ≤ B` in place of `b`
and `c exp (-κ ∑ δ p ^ 2)` in place of `c`, where `κ = 1 + 4 B + B L²`. The weights are in
`[0, 1]`. -/
theorem mul_exp_sub_exp_le_parisiRecursionMean_sub (hf : Differentiable ℝ f)
    (hL : ∀ y, |deriv f y| ≤ L) (hfe : f.Even) (hfc : ConvexOn ℝ univ f) (hA : Measurable A)
    (hC : ∀ y, |A y| ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ x x', |x| ≤ |x'| →
      c * (Real.exp (-(b * x ^ 2)) - Real.exp (-(b * x' ^ 2))) ≤ A x' - A x) :
    ∀ {r : ℕ} {ζ δ : ℕ → ℝ}, (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      b * ∏ p ∈ Finset.range r, (1 + δ p ^ 2) ≤ B →
      ∀ x x', |x| ≤ |x'| →
        c * Real.exp (-((1 + 4 * B + B * L ^ 2) * ∑ p ∈ Finset.range r, δ p ^ 2)) *
          (Real.exp (-(b * (∏ p ∈ Finset.range r, (1 + δ p ^ 2)) * x ^ 2)) -
            Real.exp (-(b * (∏ p ∈ Finset.range r, (1 + δ p ^ 2)) * x' ^ 2))) ≤
          parisiRecursionMean f A r ζ δ x' - parisiRecursionMean f A r ζ δ x
  | 0, ζ, δ, _, _, x, x', hx => by
    simpa [parisiRecursionMean_zero] using h x x' hx
  | r + 1, ζ, δ, hζ, hB, x, x', hx => by
    obtain ⟨e1, e2, -⟩ := deriv_parisiRecursion hf hL r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hm := hf.continuous.measurable
    have hO := (hf.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs
    have hζ' : ∀ p < r, ζ (p + 1) ∈ Icc (0 : ℝ) 1 := fun p hp => hζ _ (Nat.succ_lt_succ hp)
    rw [Finset.prod_range_succ', ← mul_assoc] at hB ⊢
    simp only [parisiRecursionMean_succ]
    rw [Finset.sum_range_succ', mul_add, neg_add, Real.exp_add]
    rw [← mul_assoc c]
    have hb' : 0 ≤ b * ∏ p ∈ Finset.range r, (1 + δ (p + 1) ^ 2) :=
      mul_nonneg hb (Finset.prod_nonneg fun p _ => by positivity)
    exact mul_exp_sub_exp_le_integral_tilted_gaussianReal_sub_of_growth e1 e2
      (parisiRecursion_neg hfe r (fun p => ζ (p + 1)) fun p => δ (p + 1))
      (convexOn_parisiRecursion hm hO hfc (fun p => δ (p + 1)) fun p hp => (hζ' p hp).1)
      (hζ 0 r.succ_pos) (measurable_parisiRecursionMean hm hA r (fun p => ζ (p + 1)) fun p =>
        δ (p + 1)) (abs_parisiRecursionMean_le (r := r) f hC (fun p => ζ (p + 1)) fun p =>
        δ (p + 1)) (by positivity) hb' hB
      (mul_exp_sub_exp_le_parisiRecursionMean_sub hf hL hfe hfc hA hC hb hc h hζ'
        ((le_mul_of_one_le_right hb' (by linarith [sq_nonneg (δ 0)])).trans hB)) hx

/-- **The second derivative of the recursion has a Gaussian lower bound.** If `|f'| ≤ L`, if `f''`
is bounded and `f'' x ≥ a exp (-b x²)`, then the second derivative of the recursion is at least
`a exp (-κ ∑ δ p ^ 2) exp (-b ∏ (1 + δ p ^ 2) x²)`, where `κ = 1 + 4 B + B L²` and
`b ∏ (1 + δ p ^ 2) ≤ B`. The weights are in `[0, 1]`. -/
theorem mul_exp_neg_mul_sq_le_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f)
    (hL : ∀ y, |deriv f y| ≤ L) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ y, |deriv (deriv f) y| ≤ D₂) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : ∀ x, a * Real.exp (-(b * x ^ 2)) ≤ deriv (deriv f) x) :
    ∀ {r : ℕ} {ζ δ : ℕ → ℝ}, (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      b * ∏ p ∈ Finset.range r, (1 + δ p ^ 2) ≤ B → ∀ x,
        a * Real.exp (-((1 + 4 * B + B * L ^ 2) * ∑ p ∈ Finset.range r, δ p ^ 2)) *
          Real.exp (-(b * (∏ p ∈ Finset.range r, (1 + δ p ^ 2)) * x ^ 2)) ≤
            deriv (deriv (parisiRecursion f r ζ δ)) x
  | 0, ζ, δ, _, _, x => by simpa [parisiRecursion_zero] using h x
  | r + 1, ζ, δ, hζ, hB, x => by
    obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hL hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hζ0 := hζ 0 r.succ_pos
    rw [Finset.prod_range_succ', ← mul_assoc] at hB ⊢
    rw [Finset.sum_range_succ', mul_add, neg_add, Real.exp_add]
    rw [← mul_assoc a]
    have hb' : 0 ≤ b * ∏ p ∈ Finset.range r, (1 + δ (p + 1) ^ 2) :=
      mul_nonneg hb (Finset.prod_nonneg fun p _ => by positivity)
    exact (mul_exp_neg_mul_sq_le_integral_tilted_gaussianReal e1 e2 hζ0 (measurable_deriv _) e4
      (by positivity) hb' hB (mul_exp_neg_mul_sq_le_deriv_deriv_parisiRecursion hf hL hf' hD₂ hb ha
        h (fun p hp => hζ _ (Nat.succ_lt_succ hp))
        ((le_mul_of_one_le_right hb' (by linarith [sq_nonneg (δ 0)])).trans hB)) x).trans
      (integral_deriv_deriv_le_deriv_deriv_parisiRecursion_succ hf hL hf' hD₂ r hζ0.1 δ x)

/-- **The growth of the square of a derivative.** If `U` is even and `U'' x ≥ a exp (-b x²)` with
`a ≥ 0` and `b > 0`, then `U' x' ^ 2 - U' x ^ 2` is at least
`a² / (2 b) (exp (-2 b x²) - exp (-2 b x'²))` for `|x| ≤ |x'|`. -/
theorem mul_exp_sub_exp_le_sq_deriv_sub {U : ℝ → ℝ} (hU : U.Even)
    (hU' : Differentiable ℝ (deriv U)) (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ x, a * Real.exp (-(b * x ^ 2)) ≤ deriv (deriv U) x) (hx : |x| ≤ |x'|) :
    a ^ 2 / (2 * b) * (Real.exp (-(2 * b * x ^ 2)) - Real.exp (-(2 * b * x' ^ 2))) ≤
      deriv U x' ^ 2 - deriv U x ^ 2 := by
  have hodd := hU.deriv
  have h0 : deriv U 0 = 0 := hodd.map_zero
  -- the first derivative
  have h1 (y : ℝ) (hy : 0 ≤ y) : a * Real.exp (-(b * y ^ 2)) * y ≤ deriv U y := by
    have := (convex_Icc 0 y).mul_sub_le_image_sub_of_le_deriv hU'.continuous.continuousOn
      hU'.differentiableOn (C := a * Real.exp (-(b * y ^ 2))) (fun z hz => by
        rw [interior_Icc] at hz
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le 2) hb.le))) ha) (h z))
      0 (left_mem_Icc.2 hy) y (right_mem_Icc.2 hy) hy
    simpa [h0] using this
  have hd (y : ℝ) : HasDerivAt (fun x => deriv U x ^ 2 +
      a ^ 2 / (2 * b) * Real.exp (-(2 * b * x ^ 2)))
        (2 * deriv U y * deriv (deriv U) y - 2 * a ^ 2 * y * Real.exp (-(2 * b * y ^ 2))) y :=
    (((hU' y).hasDerivAt.fun_pow 2).add (((((hasDerivAt_pow 2 y).const_mul (2 * b)).fun_neg).exp
      ).const_mul (a ^ 2 / (2 * b)))).congr_deriv (by field_simp; ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt)
    fun y hy => by
      have hy' : 0 ≤ y := interior_subset hy
      have h2 := mul_le_mul (h1 y hy') (h y) (by positivity)
        ((by positivity : 0 ≤ a * Real.exp (-(b * y ^ 2)) * y).trans (h1 y hy'))
      have e : Real.exp (-(2 * b * y ^ 2)) =
          Real.exp (-(b * y ^ 2)) * Real.exp (-(b * y ^ 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      linarith
  have key := hmono (abs_nonneg x) (abs_nonneg x') hx
  have habs (y : ℝ) : deriv U |y| ^ 2 = deriv U y ^ 2 := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [hodd, neg_sq]
  simp only [habs, sq_abs] at key
  linarith

/-- The constant of the second derivative and the constant of the chain, for the levels before and
after the level `p`. Here `S` and `S'` are the sums of the variances, and `G` and `G'` are the
products of the numbers `1 + δ q ^ 2`. -/
private theorem sq_div_mul_exp_le {κ S S' G G' : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hS : 0 ≤ S)
    (hG : 1 ≤ G) (hG' : 1 ≤ G') (hB : 2 * b * (G * G') ≤ B) :
    a ^ 2 / B * Real.exp (-(2 * κ * (S + S'))) ≤
      (a * Real.exp (-(κ * S'))) ^ 2 / (2 * (b * G')) * Real.exp (-(κ * S)) := by
  have hB' : 2 * (b * G') ≤ B := by
    refine le_trans ?_ hB
    linarith [mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2 * b * G')]
  calc a ^ 2 / B * Real.exp (-(2 * κ * (S + S')))
      ≤ a ^ 2 / (2 * (b * G')) * Real.exp (-(2 * κ * S') + -(κ * S)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hB')
          (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        linarith [mul_nonneg hκ hS]
    _ = _ := by
        have e : Real.exp (-(2 * κ * S')) = Real.exp (-(κ * S')) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          push_cast
          ring_nf
        rw [Real.exp_add, e]
        ring

/-- **The increase of the second moments in the starting point.** Let `f` be even with `|f'| ≤ L`,
with bounded `f''` and `f'' x ≥ a exp (-b x²)`, where `a ≥ 0` and `b > 0`. Let
`β = 2 b ∏ (1 + δ q ^ 2)`, `β ≤ B` and `κ = 1 + 4 B + B L²`. For `|x| ≤ |x'|` every second moment of
the derivatives along the chain increases by at least
`a² / B exp (-2 κ ∑ δ q ^ 2) (exp (-β x²) - exp (-β x'²))` if the starting point changes from `x` to
`x'`. The bound does not depend on the number of levels or on the weights in `[0, 1]`. -/
theorem mul_exp_sub_exp_le_parisiDerivSecondMoment_sub (hf : Differentiable ℝ f)
    (hL : ∀ y, |deriv f y| ≤ L) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ y, |deriv (deriv f) y| ≤ D₂) (hfe : f.Even) (hb : 0 < b) (ha : 0 ≤ a)
    (h : ∀ x, a * Real.exp (-(b * x ^ 2)) ≤ deriv (deriv f) x) {r p : ℕ} {ζ δ : ℕ → ℝ}
    (hζ : ∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) (hp : p ≤ r)
    (hB : 2 * b * ∏ q ∈ Finset.range r, (1 + δ q ^ 2) ≤ B) (hx : |x| ≤ |x'|) :
    a ^ 2 / B * Real.exp (-(2 * (1 + 4 * B + B * L ^ 2) * ∑ q ∈ Finset.range r, δ q ^ 2)) *
        (Real.exp (-(2 * b * (∏ q ∈ Finset.range r, (1 + δ q ^ 2)) * x ^ 2)) -
          Real.exp (-(2 * b * (∏ q ∈ Finset.range r, (1 + δ q ^ 2)) * x' ^ 2))) ≤
      parisiDerivSecondMoment f r ζ δ p x' - parisiDerivSecondMoment f r ζ δ p x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Finset.prod_range_add] at hB ⊢
  rw [Finset.sum_range_add]
  have hfc : ConvexOn ℝ univ f := by
    refine MonotoneOn.convexOn_of_deriv convex_univ hf.continuous.continuousOn
      hf.differentiableOn ((monotone_of_deriv_nonneg hf' fun x => ?_).monotoneOn _)
    exact (by positivity : 0 ≤ a * Real.exp (-(b * x ^ 2))).trans (h x)
  obtain ⟨e1, e2, e3, -⟩ := parisiRecursion_derivative_bounds hf hL hf' hD₂ n
    (fun q => ζ (p + q)) fun q => δ (p + q)
  have hζn : ∀ q < n, ζ (p + q) ∈ Icc (0 : ℝ) 1 := fun q hq => hζ _ (by omega)
  have hcv := convexOn_parisiRecursion hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hL).isBigO_one_add_abs hfc (fun q => δ (p + q))
    fun q hq => (hζn q hq).1
  have he := parisiRecursion_neg hfe n (fun q => ζ (p + q)) fun q => δ (p + q)
  have hone (n : ℕ) (g : ℕ → ℕ) : 1 ≤ ∏ q ∈ Finset.range n, (1 + δ (g q) ^ 2) :=
    Finset.one_le_prod₀ fun q _ => by linarith [sq_nonneg (δ (g q))]
  have hG₁ := hone p id
  have hG₂ := hone n (p + ·)
  simp only [id] at hG₁
  set G₁ := ∏ q ∈ Finset.range p, (1 + δ q ^ 2)
  set G₂ := ∏ q ∈ Finset.range n, (1 + δ (p + q) ^ 2)
  have hbG : 0 < b * G₂ := by positivity
  have hbB : b * G₂ ≤ B := by
    linarith [mul_le_mul_of_nonneg_left hG₁ (by positivity : 0 ≤ 2 * b * G₂)]
  have h3 := mul_exp_sub_exp_le_parisiRecursionMean_sub (B := B) (C := L ^ 2) e1 e2 he hcv
    ((measurable_deriv _).pow_const 2) (fun y => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (e2 y) 2) (by positivity)
    (by positivity) (fun _ _ => mul_exp_sub_exp_le_sq_deriv_sub he e3 (by positivity) hbG
      (mul_exp_neg_mul_sq_le_deriv_deriv_parisiRecursion (B := B) hf hL hf' hD₂ hb.le ha h
        (δ := fun q => δ (p + q)) hζn hbB))
    (r := p) (ζ := ζ) (δ := δ) (fun q hq => hζ q (by omega)) (by linarith) x x' hx
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def, Nat.add_sub_cancel_left]
  refine le_trans ?_ h3
  rw [show 2 * b * (G₁ * G₂) = 2 * (b * G₂) * G₁ by ring]
  have hB0 : 0 ≤ B := hbG.le.trans hbB
  exact mul_le_mul_of_nonneg_right (sq_div_mul_exp_le hb (by positivity)
    (Finset.sum_nonneg fun q _ => sq_nonneg _) hG₁ hG₂ hB)
    (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (sq_le_sq.2 hx) (by positivity)))))

/-- A lower bound of a Gaussian increase that is linear in the change `t` of the variance. -/
private theorem two_mul_sq_mul_exp_le {β s t K z : ℝ} (hβ : β ∈ Icc (2 * b) B) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hK : s + t ≤ K) :
    2 * b * t * (z ^ 2 * Real.exp (-(B * K * z ^ 2))) ≤
      Real.exp (-(β * (√s * z) ^ 2)) - Real.exp (-(β * (√(s + t) * z) ^ 2)) := by
  have hβ0 : 0 ≤ β := (by positivity : 0 ≤ 2 * b).trans hβ.1
  rw [mul_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (add_nonneg hs ht)]
  have h1 : Real.exp (-(B * K * z ^ 2)) ≤ Real.exp (-(β * ((s + t) * z ^ 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hβ.2 hK (add_nonneg hs ht) (hβ0.trans hβ.2))
      (sq_nonneg z)
  have h2 : Real.exp (-(β * (s * z ^ 2))) =
      Real.exp (β * t * z ^ 2) * Real.exp (-(β * ((s + t) * z ^ 2))) := by
    rw [← Real.exp_add]
    ring_nf
  calc 2 * b * t * (z ^ 2 * Real.exp (-(B * K * z ^ 2)))
      ≤ β * t * (z ^ 2 * Real.exp (-(β * ((s + t) * z ^ 2)))) := by
        gcongr
        exact hβ.1
    _ = (β * t * z ^ 2) * Real.exp (-(β * ((s + t) * z ^ 2))) := by ring
    _ ≤ (Real.exp (β * t * z ^ 2) - 1) * Real.exp (-(β * ((s + t) * z ^ 2))) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (β * t * z ^ 2)])
          (Real.exp_pos _).le
    _ = _ := by rw [h2]; ring

/-- The mean of `z² exp (-c z²)` for a standard Gaussian variable is positive. -/
private theorem integral_sq_mul_exp_pos {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z => z ^ 2 * Real.exp (-(c * z ^ 2))) (gaussianReal 0 1) ∧
      0 < ∫ z, z ^ 2 * Real.exp (-(c * z ^ 2)) ∂gaussianReal 0 1 := by
  have hi : Integrable (fun z => z ^ 2 * Real.exp (-(c * z ^ 2))) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable_sq).mul_bdd (c := 1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun z => by positivity) hi).2 ?_⟩
  have hs : Function.support (fun z : ℝ => z ^ 2 * Real.exp (-(c * z ^ 2))) = {0}ᶜ := by
    ext z
    simp [(Real.exp_pos _).ne']
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton]
  simp

/-- The number `2 b ∏ (1 + δ q ^ 2)` is at least `2 b`, and at most `2 b exp K` if the sum of the
variances is at most `K`. -/
private theorem two_mul_prod_mem_Icc {n : ℕ} {δ : ℕ → ℝ} {K : ℝ} (hb : 0 ≤ b)
    (h : ∑ q ∈ Finset.range n, δ q ^ 2 ≤ K) :
    2 * b * ∏ q ∈ Finset.range n, (1 + δ q ^ 2) ∈ Icc (2 * b) (2 * b * Real.exp K) :=
  ⟨le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ fun q _ => by linarith [sq_nonneg (δ q)]),
  mul_le_mul_of_nonneg_left ((Real.prod_one_add_le_exp_sum _ fun q => sq_nonneg _).trans
    (Real.exp_le_exp.2 h)) (by positivity)⟩

/-- The second moments are bounded by `L²`, so they are integrable functions of a Gaussian starting
point. -/
private theorem integrable_parisiDerivSecondMoment_mul (hf : Differentiable ℝ f)
    (hL : ∀ y, |deriv f y| ≤ L) (n p : ℕ) (ζ δ : ℕ → ℝ) (s : ℝ) :
    Integrable (fun y => parisiDerivSecondMoment f n ζ δ p (s * y)) (gaussianReal 0 1) :=
  .of_bound ((measurable_parisiDerivSecondMoment hf.continuous.measurable _ _ _ _).comp
    (measurable_const_mul _)).aestronglyMeasurable (L ^ 2) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (parisiDerivSecondMoment_nonneg _ _ _ _ _ _)]
      exact parisiDerivSecondMoment_le hf hL _ _ _ _ _)

/-- **The second moments grow at least linearly in the variance of the first level.** Let `f` be
even with bounded `f'` and `f''`, and `f'' x ≥ a exp (-b x²)` with `a > 0` and `b > 0`. For every
`K` there is a number `κ > 0` as follows. The first level has the weight `0`, all weights are in
`[0, 1]`, and the sum of the variances is at most `K`. If the variance of the first level increases
by `t`, then every later second moment for the starting point `0` increases by at least `κ t`. The
number `κ` does not depend on the number of levels or on the weights. The version without a rate is
`SpinGlasses.parisiDerivSecondMoment_le_of_first_variance`. -/
theorem exists_pos_parisiDerivSecondMoment_add_mul_le (hf : Differentiable ℝ f)
    (hL : ∀ y, |deriv f y| ≤ L) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ y, |deriv (deriv f) y| ≤ D₂) (hfe : f.Even) (hb : 0 < b) (ha : 0 < a)
    (h : ∀ x, a * Real.exp (-(b * x ^ 2)) ≤ deriv (deriv f) x) {K : ℝ} (hK : 0 ≤ K) :
    ∃ κ > 0, ∀ {r p : ℕ} {ζ δ δ' : ℕ → ℝ} {t : ℝ}, ζ 0 = 0 → (∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) →
      p + 1 ≤ r → 0 ≤ t → 0 ≤ δ 0 → δ' 0 = √(δ 0 ^ 2 + t) →
      (∀ q, q + 1 < r → δ (q + 1) = δ' (q + 1)) → ∑ q ∈ Finset.range r, δ' q ^ 2 ≤ K →
        parisiDerivSecondMoment f r ζ δ (p + 1) 0 + κ * t ≤
          parisiDerivSecondMoment f r ζ δ' (p + 1) 0 := by
  set B := 2 * b * Real.exp K with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨hmi, hm⟩ := integral_sq_mul_exp_pos (c := B * K) (by positivity)
  set m := ∫ z, z ^ 2 * Real.exp (-(B * K * z ^ 2)) ∂gaussianReal 0 1
  set c := a ^ 2 / B * Real.exp (-(2 * (1 + 4 * B + B * L ^ 2) * K)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * (2 * b * m), by positivity, fun {r p ζ δ δ' t} h0 hζ hp ht hδ hδ0 hδδ hsum => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hp)
  rw [show p + r + 1 = (p + r) + 1 from rfl] at *
  generalize hn : p + r = n at *
  have hpn : p ≤ n := by omega
  have e (δ : ℕ → ℝ) : parisiDerivSecondMoment f (n + 1) ζ δ (p + 1) 0 =
      ∫ y, parisiDerivSecondMoment f n (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p (δ 0 * y)
        ∂gaussianReal 0 1 := by
    simp only [parisiDerivSecondMoment_succ_eq_integral f hpn, h0, zero_mul, tilted_const, zero_add]
  have hM := integrable_parisiDerivSecondMoment_mul hf hL n p (fun q => ζ (q + 1))
    fun q => δ' (q + 1)
  rw [e, e, parisiDerivSecondMoment_congr (δ' := fun q => δ' (q + 1)) f (by omega)
    (fun _ _ => rfl) fun q hq => hδδ q (by omega)]
  rw [Finset.sum_range_succ', hδ0, Real.sq_sqrt (by positivity)] at hsum
  set V := ∑ q ∈ Finset.range n, δ' (q + 1) ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun q _ => sq_nonneg _
  have hβ := two_mul_prod_mem_Icc (δ := fun q => δ' (q + 1)) (K := K) hb.le
    (show V ≤ K by linarith [sq_nonneg (δ 0)])
  have key (z : ℝ) : parisiDerivSecondMoment f n (fun q => ζ (q + 1)) (fun q => δ' (q + 1)) p
      (δ 0 * z) + c * (2 * b * t * (z ^ 2 * Real.exp (-(B * K * z ^ 2)))) ≤
        parisiDerivSecondMoment f n (fun q => ζ (q + 1)) (fun q => δ' (q + 1)) p (δ' 0 * z) := by
    have h1 := mul_exp_sub_exp_le_parisiDerivSecondMoment_sub (x := δ 0 * z) (x' := δ' 0 * z)
      (δ := fun q => δ' (q + 1)) (ζ := fun q => ζ (q + 1)) hf hL hf' hD₂ hfe hb ha.le h
      (fun q hq => hζ _ (Nat.succ_lt_succ hq)) hpn hβ.2 (by
        simp only [abs_mul, hδ0, abs_of_nonneg hδ, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by linarith)) (abs_nonneg z))
    have h2 := two_mul_sq_mul_exp_le (z := z) hβ hb.le (sq_nonneg (δ 0)) ht
      (show δ 0 ^ 2 + t ≤ K by linarith)
    rw [Real.sqrt_sq hδ, ← hδ0] at h2
    have h4 : c ≤ a ^ 2 / B * Real.exp (-(2 * (1 + 4 * B + B * L ^ 2) * V)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ (by positivity)))) (by positivity)
      linarith [sq_nonneg (δ 0)]
    linarith [(mul_le_mul h4 h2 (by positivity) (hc0.le.trans h4)).trans h1]
  have := integral_mono ((hM (δ 0)).add ((hmi.const_mul (2 * b * t)).const_mul c)) (hM (δ' 0)) key
  simp only [Pi.add_apply] at this
  rw [integral_add (hM _) ((hmi.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul] at this
  linarith

end SpinGlasses

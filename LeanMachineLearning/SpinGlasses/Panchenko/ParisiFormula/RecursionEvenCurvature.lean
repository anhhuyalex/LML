/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
public import Mathlib.Algebra.Group.EvenFunction
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.EvenSmoothing
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Convex.Monotone
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import Mathlib.Analysis.Convex.Deriv
import LeanMachineLearning.ForMathlib.Analysis.Convex.CompSqrt
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The curvature of the Parisi recursion for an even function

Let `f` be an even function with a bounded derivative, and let `f''` be bounded and decrease on
`[0, ∞)`. Then `f` is convex, and every function `U` of the recursion that starts from `f` with
weights in `[0, 1]` has the same properties. In particular `U''` is largest at `0`. Among all
weights in `[0, 1]`, the weight `1` at all levels gives the largest derivative on `[0, ∞)`. For the
weight `1` the levels add up to one level, so `U''` is at most `F''(0)`, where
`F x = log 𝔼 exp f(x + √v G)` and `v` is the total variance of the levels.

## Main results

* `SpinGlasses.antitoneOn_deriv_deriv_parisiRecursion`: the recursion keeps the monotonicity of the
  second derivative.
* `SpinGlasses.deriv_parisiRecursion_le_weight_one`: the weight `1` gives the largest derivative.
* `SpinGlasses.deriv_deriv_parisiRecursion_mem_Icc_of_even`,
  `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_even`: the bounds of the second derivative.
* `SpinGlasses.concaveOn_parisiRecursion_sqrt`, `SpinGlasses.integral_parisiRecursion_le_of_even`:
  the recursion is concave in the square of the field, and Jensen's inequality for a random field.

## References

* R. S. Ellis, J. L. Monroe, C. M. Newman, *The GHS and other correlation inequalities for a class
  of even ferromagnets*, Communications in Mathematical Physics 46 (1976), for one step.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Lemma 2.4: the concavity in the square of the field for
  `f = log cosh`, with a proof by the Parisi equation. Here it follows from the monotonicity of the
  second derivative.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ : ℝ} {r : ℕ} {ζ : ℕ → ℝ}

/-- **The recursion keeps the monotonicity of the second derivative:** if `f` is even and `f''`
decreases on `[0, ∞)`, then the second derivative of the recursion decreases on `[0, ∞)`, for
nonnegative weights. -/
theorem antitoneOn_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0)) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ),
      (∀ p < r, 0 ≤ ζ p) → AntitoneOn (deriv (deriv (parisiRecursion f r ζ δ))) (Ici 0)
  | 0, _, _, _ => hanti
  | r + 1, ζ, δ, hζ => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact antitoneOn_deriv_deriv_logMeanExp_comp_add_mul_gaussianReal h1 h2 h3 h4
      (parisiRecursion_neg heven _ _ _) (antitoneOn_deriv_deriv_parisiRecursion hf hD hf' hD₂ heven
        hanti _ fun p hp => hζ _ (Nat.succ_lt_succ hp)) (hζ 0 r.succ_pos) (δ 0)

/-- A bounded function whose derivative decreases on `[0, ∞)` increases on `[0, ∞)`. -/
private theorem monotoneOn_of_antitoneOn_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hD : ∀ x, |g x| ≤ D) (hanti : AntitoneOn (deriv g) (Ici 0)) : MonotoneOn g (Ici 0) := by
  refine ConcaveOn.monotoneOn_of_bddBelow (AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    hg.continuous.continuousOn hg.differentiableOn (hanti.mono interior_subset))
    (not_bddAbove_Ici 0) ⟨-D, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact (abs_le.1 (hD x)).1

/-- **The weight `1` gives the largest derivative.** Let `f` be even with a bounded derivative, and
let `f''` be bounded and decrease on `[0, ∞)`. On `[0, ∞)` the derivative of the recursion with
weights in `[0, 1]` is at most the derivative of the recursion with the same standard deviations and
the weight `1` at all levels. -/
theorem deriv_parisiRecursion_le_weight_one (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0)) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ),
      (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ {x : ℝ}, 0 ≤ x →
        deriv (parisiRecursion f r ζ δ) x ≤ deriv (parisiRecursion f r (fun _ => 1) δ) x
  | 0, _, _, _, _, _ => le_rfl
  | r + 1, ζ, δ, hζ, x, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    obtain ⟨g1, g2, -, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun _ => 1) fun p => δ (p + 1)
    have hζ' : ∀ p < r, ζ (p + 1) ∈ Icc (0 : ℝ) 1 := fun p hp => hζ _ (Nat.succ_lt_succ hp)
    exact deriv_logMeanExp_comp_add_mul_gaussianReal_le h1 h2 g1 g2
      (parisiRecursion_neg heven _ _ _) (parisiRecursion_neg heven _ _ _)
      (monotoneOn_of_antitoneOn_deriv h3 h2 (antitoneOn_deriv_deriv_parisiRecursion
        hf hD hf' hD₂ heven hanti _ fun p hp =>
          (hζ' p hp).1))
      (fun y hy => deriv_parisiRecursion_le_weight_one hf hD hf' hD₂ heven hanti _ hζ' hy)
      (hζ 0 r.succ_pos) (δ 0) hx

/-- If `u 0 = w 0` and `u ≤ w` on `[0, ∞)`, then `u' 0 ≤ w' 0`. -/
private theorem deriv_zero_le_of_le {u w : ℝ → ℝ} (hu : DifferentiableAt ℝ u 0)
    (hw : DifferentiableAt ℝ w 0) (h0 : u 0 = w 0) (h : ∀ x, 0 ≤ x → u x ≤ w x) :
    deriv u 0 ≤ deriv w 0 := by
  refine le_of_tendsto_of_tendsto hu.hasDerivAt.tendsto_slope_zero_right
    hw.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, h0]
  exact smul_le_smul_of_nonneg_left (sub_le_sub_right (h t ht.le) _) (inv_nonneg.2 ht.le)

/-- **The curvature of the recursion for an even function.** Let `f` be even with a bounded
derivative, and let `f''` be bounded and decrease on `[0, ∞)`. Every function `U` of the recursion
with weights in `[0, 1]` has `0 ≤ U'' ≤ F''(0)`, where `F x = log 𝔼 exp f(x + √v G)` for a standard
Gaussian variable `G` and the total variance `v` of the levels. For the weight `1` at all levels
the bound is attained at `0`. -/
theorem deriv_deriv_parisiRecursion_mem_Icc_of_even (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0)) (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    deriv (deriv (parisiRecursion f r ζ δ)) x ∈ Icc 0 (deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) ∂gaussianReal 0 1))
        0) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hodd {u : ℝ → ℝ} (hu : u.Even) (y : ℝ) : deriv u (-y) = -deriv u y :=
    TauCeti.deriv_neg_eq_neg_of_eventually_even (.of_forall hu)
  have hzero {u : ℝ → ℝ} (hu : u.Even) : deriv u 0 = 0 := by
    linarith [hodd hu 0, congrArg (deriv u) (neg_zero (G := ℝ))]
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ δ
  obtain ⟨-, -, g3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r (fun _ => 1) δ
  have hU := parisiRecursion_neg heven r ζ δ
  have ha := antitoneOn_deriv_deriv_parisiRecursion hf hD hf' hD₂ heven hanti δ
    fun p hp => (hζ p hp).1
  have e : parisiRecursion f r (fun _ => 1) δ = fun x => Real.log (∫ y, Real.exp
      (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) ∂gaussianReal 0 1) := funext fun x => by
    rw [parisiRecursion_of_forall_weight_eq hm hO δ (fun _ _ => rfl), logMeanExp_one]
  rw [← e]
  wlog hx : 0 ≤ x generalizing x
  · rw [← TauCeti.deriv_neg_eq_of_eventually_odd (f := deriv (parisiRecursion f r ζ δ))
      (.of_forall (hodd hU))]
    exact this _ (by linarith)
  refine ⟨?_, (ha self_mem_Ici hx hx).trans (deriv_zero_le_of_le (h3 0) (g3 0) ?_ fun y hy =>
    deriv_parisiRecursion_le_weight_one hf hD hf' hD₂ heven hanti δ hζ hy)⟩
  · rw [← (h3 x).derivWithin (uniqueDiffOn_Ici 0 x hx)]
    exact (monotoneOn_of_antitoneOn_deriv h3 h2 ha).derivWithin_nonneg
  · rw [hzero hU, hzero (parisiRecursion_neg heven r _ δ)]

/-- **A two-sided bound of the second derivative for an even function.** Let `f` be even with a
bounded derivative, and let `f''` be bounded and decrease on `[0, ∞)`. Let `L` be an upper bound of
the second derivative at `0` of `x ↦ log 𝔼 exp f(x + √v G)`, for all `v ∈ [0, T]`. Then `|U''| ≤ L`
for every function `U` of the recursion with weights in `[0, 1]` and a total variance of at most
`T`. -/
theorem abs_deriv_deriv_parisiRecursion_le_of_even {T L : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0))
    (hL : ∀ v ∈ Icc 0 T, deriv (deriv fun x =>
      Real.log (∫ y, Real.exp (f (x + √v * y)) ∂gaussianReal 0 1)) 0 ≤ L) (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hT : ∑ p ∈ Finset.range r, δ p ^ 2 ≤ T) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L := by
  have h := deriv_deriv_parisiRecursion_mem_Icc_of_even hf hD hf' hD₂ heven hanti δ hζ x
  rw [abs_of_nonneg h.1]
  exact h.2.trans (hL _ ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, hT⟩)

/-- **The recursion is concave in the square of the field.** Let `f` be even with a bounded
derivative, and let `f''` be bounded and decrease on `[0, ∞)`. For nonnegative weights and every
function `U` of the recursion, `z ↦ U √z` is concave on `[0, ∞)`. -/
theorem concaveOn_parisiRecursion_sqrt (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0)) (δ : ℕ → ℝ) (hζ : ∀ p < r, 0 ≤ ζ p) :
    ConcaveOn ℝ (Ici 0) fun z => parisiRecursion f r ζ δ √z := by
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ δ
  refine concaveOn_comp_sqrt_of_concaveOn_deriv h1 ?_
    (AntitoneOn.concaveOn_of_deriv (convex_Ici 0) h3.continuous.continuousOn h3.differentiableOn
      ((antitoneOn_deriv_deriv_parisiRecursion hf hD hf' hD₂ heven hanti δ hζ).mono
        interior_subset))
  have h := TauCeti.deriv_neg_eq_neg_of_eventually_even (x := 0)
    (.of_forall (parisiRecursion_neg heven r ζ δ))
  rw [neg_zero] at h
  linarith

/-- **A random field is at most as good as a deterministic one** (Ali, Boursier, Chen, Ho, Issa and
Mourrat, Eq. (2.34)). Let `f` be even with a bounded derivative, and let `f''` be bounded and
decrease on `[0, ∞)`. For nonnegative weights, every function `U` of the recursion and every square
integrable random variable `H`, `𝔼 U(H) ≤ U (√(𝔼 H²))`. -/
theorem integral_parisiRecursion_le_of_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (heven : f.Even)
    (hanti : AntitoneOn (deriv (deriv f)) (Ici 0)) (δ : ℕ → ℝ) (hζ : ∀ p < r, 0 ≤ ζ p)
    {H : Ω → ℝ} (hH : MemLp H 2 P) :
    ∫ ω, parisiRecursion f r ζ δ (H ω) ∂P ≤ parisiRecursion f r ζ δ √(∫ ω, H ω ^ 2 ∂P) := by
  obtain ⟨h1, h2, -, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ δ
  exact (concaveOn_parisiRecursion_sqrt hf hD hf' hD₂ heven hanti δ hζ).integral_comp_le_of_even
    h1.continuous (parisiRecursion_neg heven r ζ δ) hH.integrable_sq
    (((h1.lipschitzWith_of_abs_deriv_le h2).comp_memLp_of_isFiniteMeasure hH).integrable
      one_le_two)

end SpinGlasses

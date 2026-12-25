/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianStepConvexity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
public import Mathlib.Analysis.Convex.Continuous

/-!
# Second moments along the Parisi recursion are convex functions of the slope

Let `U p` be the function at level `p` of the Parisi recursion and let `Z 0 = x, Z 1, …, Z r` be its
tilted Markov chain. The derivatives `U p'(Z p)` are a martingale, so their mean is the slope
`U 0'(x)`. If `f'` is strictly increasing, then the slope is strictly increasing in `x`, so every
function of `x` is a function of the slope. This file proves that the mean of `φ (U p'(Z p))` is a
convex function of the slope if `φ` is convex. For `φ y = y ^ 2` this is a statement about the
second moments, which are the derivatives of the recursion in the weights.

"`F` is a convex function of the slope `m`" is stated without the inverse function of `m`, by
`(m c - m b) * (F b - F a) ≤ (m b - m a) * (F c - F b)` for `a < b < c`.

The terminal function need not be even, and the weights may be negative and need not be monotone.

## Main results

* `SpinGlasses.strictMono_parisiRecursionMean`: the mean of a strictly increasing function is
  strictly increasing in the starting point.
* `SpinGlasses.parisiRecursionMean_slope_le`: if `B` is a convex function of `A`, then the mean of
  `B` is a convex function of the mean of `A`.
* `SpinGlasses.parisiRecursionMean_comp_deriv_slope_le`: the mean of a convex function of the
  derivative is a convex function of the slope.
* `SpinGlasses.parisiDerivSecondMoment_slope_le`: the case of the second moments.

## References

* S. Karlin, *Total Positivity*, Stanford University Press, 1968, for variation-diminishing kernels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f A B φ : ℝ → ℝ} {C C' D a b c : ℝ}

/-- The function at level `p` of the recursion with `r` levels. -/
local notation "U(" f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursion f (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q))

/-- The mean of `φ (U p'(Z p))` over the first `p` levels, as a function of the starting point. -/
local notation "M(" φ ", " f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursionMean U(f, r, ζ, δ; p) (fun z => φ (deriv U(f, r, ζ, δ; p) z)) p ζ δ

/-- **The mean of a strictly increasing function** along the recursion is strictly increasing in the
starting point. -/
theorem strictMono_parisiRecursionMean (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : StrictMono A) (hC : ∀ x, |A x| ≤ C) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), StrictMono (parisiRecursionMean f A r ζ δ)
  | 0, _, _ => hA
  | r + 1, ζ, δ => by
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hU
      (isBigO_parisiRecursion hf hO r _ _) (ζ 0) x (δ 0)
    have h := strictMono_integral_tilted_comp_add_mul_gaussianReal (hU.const_mul (ζ 0))
      (strictMono_parisiRecursionMean hf hO hA hC r _ _) hi fun x =>
        integrable_parisiRecursionMean hf hO hA.monotone.measurable hC r _ _ (ζ 0) x (δ 0)
    simpa only [← parisiRecursionMean_succ] using h

/-- **The recursion preserves convexity in terms of another function.** If `B` is a convex function
of `A`, in the form of the inequality of the slopes, then the mean of `B` is a convex function of
the mean of `A`, as the starting point varies. -/
theorem parisiRecursionMean_slope_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : StrictMono A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hC' : ∀ x, |B x| ≤ C')
    (hAB : ∀ a b c, a < b → b < c → (A c - A b) * (B b - B a) ≤ (A b - A a) * (B c - B b)) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (a b c : ℝ), a < b → b < c →
      (parisiRecursionMean f A r ζ δ c - parisiRecursionMean f A r ζ δ b) *
          (parisiRecursionMean f B r ζ δ b - parisiRecursionMean f B r ζ δ a) ≤
        (parisiRecursionMean f A r ζ δ b - parisiRecursionMean f A r ζ δ a) *
          (parisiRecursionMean f B r ζ δ c - parisiRecursionMean f B r ζ δ b)
  | 0, _, _, _, _, _, hab, hbc => hAB _ _ _ hab hbc
  | r + 1, ζ, δ, a, b, c, hab, hbc => by
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hU
      (isBigO_parisiRecursion hf hO r _ _) (ζ 0) x (δ 0)
    have h := integral_tilted_comp_add_mul_gaussianReal_slope_le (hU.const_mul (ζ 0))
      (strictMono_parisiRecursionMean hf hO hA hC r _ _)
      (parisiRecursionMean_slope_le hf hO hA hC hB hC' hAB r _ _) hi
      (fun x => integrable_parisiRecursionMean hf hO hB hC' r _ _ (ζ 0) x (δ 0))
      (fun x => integrable_parisiRecursionMean hf hO hA.monotone.measurable hC r _ _ (ζ 0) x (δ 0))
      hab hbc
    simpa only [← parisiRecursionMean_succ] using h

/-- **The slope of the recursion is strictly increasing** if the slope of the terminal function
is. -/
theorem strictMono_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : StrictMono (deriv f)) (r : ℕ) (ζ δ : ℕ → ℝ) :
    StrictMono (deriv (parisiRecursion f r ζ δ)) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  rw [(deriv_parisiRecursion hf hD r ζ δ).2.2]
  exact strictMono_parisiRecursionMean hL.continuous.measurable hL.isBigO_one_add_abs hf' hD r ζ δ

/-- **The mean of a convex function of the derivative at level `p` is a convex function of the
slope** at the starting point. -/
theorem parisiRecursionMean_comp_deriv_slope_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : StrictMono (deriv f)) (hφ : ConvexOn ℝ univ φ) {r p : ℕ}
    (hp : p ≤ r) (ζ δ : ℕ → ℝ) (hab : a < b) (hbc : b < c) :
    (deriv (parisiRecursion f r ζ δ) c - deriv (parisiRecursion f r ζ δ) b) *
        (M(φ, f, r, ζ, δ; p) b - M(φ, f, r, ζ, δ; p) a) ≤
      (deriv (parisiRecursion f r ζ δ) b - deriv (parisiRecursion f r ζ δ) a) *
        (M(φ, f, r, ζ, δ; p) c - M(φ, f, r, ζ, δ; p) b) := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  have h3 := strictMono_deriv_parisiRecursion hf hD hf' (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  have hL := h1.lipschitzWith_of_abs_deriv_le h2
  have hφc : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D) hφc.continuousOn
  have e : deriv (parisiRecursion f r ζ δ) =
      parisiRecursionMean U(f, r, ζ, δ; p) (deriv U(f, r, ζ, δ; p)) p ζ δ := by
    rw [← (deriv_parisiRecursion h1 h2 p ζ δ).2.2, ← parisiRecursion_add_levels,
      Nat.add_sub_cancel' hp]
  rw [e]
  refine parisiRecursionMean_slope_le hL.continuous.measurable hL.isBigO_one_add_abs h3 h2
    (hφc.measurable.comp (measurable_deriv _)) (fun x => hC _ (abs_le.1 (h2 x)))
    (fun u v w huv hvw => ?_) p ζ δ a b c hab hbc
  have h4 := hφ.slope_mono_adjacent (mem_univ _) (mem_univ _) (h3 huv) (h3 hvw)
  rw [div_le_div_iff₀ (sub_pos.2 (h3 huv)) (sub_pos.2 (h3 hvw))] at h4
  simp only [Function.comp_apply]
  linarith only [h4]

/-- **The second moment of the derivative at level `p` is a convex function of the slope** at the
starting point. -/
theorem parisiDerivSecondMoment_slope_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : StrictMono (deriv f)) {r p : ℕ} (hp : p ≤ r) (ζ δ : ℕ → ℝ) (hab : a < b) (hbc : b < c) :
    (deriv (parisiRecursion f r ζ δ) c - deriv (parisiRecursion f r ζ δ) b) *
        (parisiDerivSecondMoment f r ζ δ p b - parisiDerivSecondMoment f r ζ δ p a) ≤
      (deriv (parisiRecursion f r ζ δ) b - deriv (parisiRecursion f r ζ δ) a) *
        (parisiDerivSecondMoment f r ζ δ p c - parisiDerivSecondMoment f r ζ δ p b) := by
  simpa only [parisiDerivSecondMoment_def] using
    parisiRecursionMean_comp_deriv_slope_le hf hD hf' even_two.convexOn_pow hp ζ δ hab hbc

end SpinGlasses

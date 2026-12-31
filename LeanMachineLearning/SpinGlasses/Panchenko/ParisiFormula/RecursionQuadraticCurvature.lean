/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The curvature in the Parisi recursion for a terminal function of quadratic growth

The recursion `parisiRecursion f r ζ δ` applies `r` steps `V ↦ t⁻¹ log 𝔼 exp (t V(x + s ξ))` to `f`,
with the weights `t = ζ p` in `[0, 1]` and the standard deviations `s = δ p`. The bounds of the
second derivative `U''` in `RecursionCurvature` use `f'` and `f''`. This file gives a bound that
uses `f''` only. So it does not depend on a Lipschitz constant of `f`, and it passes to limits of
quadratic growth.

One step increases the second derivative by at most the variance of `V'` for a tilted Gaussian
measure. By the Brascamp-Lieb inequality this variance is at most `s² L² / (1 - s² L)` if
`|V''| ≤ L`, and `L + s² L² / (1 - s² L) = L / (1 - s² L)`. These bounds compose: for `|f''| ≤ L`
and the total variance `S` with `S L < 1`, all functions of the recursion satisfy
`|U''| ≤ L / (1 - S L)`. There is equality for `f x = L x² / 2` and one step with the weight `1`.

## Main results

* `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_div`: the bound `L / (1 - S L)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D L : ℝ}

/-- One step of the recursion: the bound `L` of the second derivative becomes `L / (1 - s² L)`. -/
private theorem deriv_deriv_parisiRecursion_one_le_div (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ x, |deriv (deriv f) x| ≤ L) {ζ δ : ℕ → ℝ} (hζ : ζ 0 ∈ Icc (0 : ℝ) 1)
    (hδ : δ 0 ^ 2 * L < 1) (x : ℝ) :
    deriv (deriv (parisiRecursion f 1 ζ δ)) x ≤ L / (1 - δ 0 ^ 2 * L) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hheat := parisiRecursion_succ_heat hf hD hf' hL 0 ζ δ x
  simp only [parisiRecursion_zero, zero_add] at hheat
  have h1 := parisiRecursionMean_add_const_mul hm hO (measurable_deriv (deriv f)) hL
    ((measurable_deriv f).pow_const 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2) (ζ 0) 1 ζ δ x
  have h2 := (abs_le.1 (abs_parisiRecursionMean_le f hL 1 ζ δ x)).2
  have h3 := parisiRecursionMean_sq_deriv_sub_sq_mem_Icc hf hD hf' hL hζ hδ x
  rw [← (deriv_parisiRecursion hf hD 1 ζ δ).2.2] at h3
  have h4 := (mul_le_of_le_one_left h3.1 hζ.2).trans h3.2
  have h5 : L + δ 0 ^ 2 * L ^ 2 / (1 - δ 0 ^ 2 * L) = L / (1 - δ 0 ^ 2 * L) := by
    rw [add_div_eq_mul_add_div _ _ (sub_pos.2 hδ).ne']
    ring
  linarith

/-- **The curvature without a bound of the first derivative.** Let `|f''| ≤ L`, let the weights be
in `[0, 1]`, and let the total variance `S = ∑ p < r, δ p ^ 2` satisfy `S L < 1`. Then the second
derivative of the recursion is at most `L / (1 - S L)` in absolute value. The bound `D` of `f'` is
needed for the existence of the derivatives only, and it does not occur in the conclusion. -/
theorem abs_deriv_deriv_parisiRecursion_le_div (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ x, |deriv (deriv f) x| ≤ L) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ),
      (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → (∑ p ∈ Finset.range r, δ p ^ 2) * L < 1 → ∀ x,
        |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤
          L / (1 - (∑ p ∈ Finset.range r, δ p ^ 2) * L)
  | 0, _, _, _, _, x => by simpa [parisiRecursion_zero] using hL x
  | r + 1, ζ, δ, hζ, hS, x => by
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
    rw [Finset.sum_range_succ'] at hS ⊢
    set S := ∑ p ∈ Finset.range r, δ (p + 1) ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : 0 ≤ δ 0 ^ 2 * L := by positivity
    have hS' : 0 < 1 - S * L := by linarith
    obtain ⟨e1, e2, e3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hL r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have ih := abs_deriv_deriv_parisiRecursion_le_div hf hD hf' hL (ζ := fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (fun p hp => hζ _ (Nat.succ_lt_succ hp)) (by linarith)
    have h1 : δ 0 ^ 2 * (L / (1 - S * L)) < 1 := by
      rw [mul_div_assoc', div_lt_one hS']
      linarith
    have h2 := deriv_deriv_parisiRecursion_one_le_div e1 e2 e3 ih (hζ 0 r.succ_pos) h1 x
    have h3 : L / (1 - S * L) / (1 - δ 0 ^ 2 * (L / (1 - S * L))) =
        L / (1 - (S + δ 0 ^ 2) * L) := by
      rw [div_div]
      congr 1
      field_simp
      ring
    have h4 : L ≤ L / (1 - (S + δ 0 ^ 2) * L) :=
      le_div_self hL0 (by linarith) (by linarith [mul_nonneg hS0 hL0])
    exact abs_le.2 ⟨(neg_le_neg h4).trans (le_deriv_deriv_parisiRecursion hf hD hf' hL
      (fun y => (abs_le.1 (hL y)).1) δ (fun p hp => (hζ p hp).1) x), h2.trans_eq h3⟩

end SpinGlasses

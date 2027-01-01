/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.AssociatedVarianceProxy
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein

/-!
# The upper tail under a bound for the squared drops

Let `f` be a function of independent variables, and replace the variables one at a time, `x i` by an
independent copy `y i`. Let the means of the squares of the drops of `f`, given `x`, add up to at
most `v` for almost all `x`. Then the upper tail of `f` is sub-Gaussian with variance proxy `v`.
This holds in particular if the squares of the drops themselves add up to at most `v` for almost all
`x` and `y`.

`TauCeti.hasSubgammaMGF_of_sum_sq_le` has this conclusion if the drops are measured from measurable
functions `g i ≤ f` that do not depend on the coordinate `i`. This is a stronger assumption, since
the drop of `f` at `x` is at most `f x - g i x`.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_sum_lintegral_sq_max_le`: the exponential
  moments for a bound of the means.
* `ProbabilityTheory.measureReal_integral_add_le_of_sum_lintegral_sq_max_le`,
  `ProbabilityTheory.measureReal_le_integral_sub_of_sum_lintegral_sq_max_le`: the two tail bounds.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le`,
  `ProbabilityTheory.measureReal_integral_add_le_of_sum_sq_max_le`: for a bound that holds for
  almost every new point.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.7 and Exercise 6.1.
-/

open Function MeasureTheory Set
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} {v : ℝ≥0}

/-- **The upper tail under a bound for the mean squared drops** (Boucheron, Lugosi and Massart,
Exercise 6.1). For almost every `x`, let the means of the squared drops of `f`, when the coordinate
`x i` is replaced by an independent copy, add up to at most `v`. Then
`E exp (t (f - E f)) ≤ exp (v t² / 2)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sum_lintegral_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v 0 (Measure.pi P) := by
  have h' := hasSubgammaMGF_sub_integral_pi_of_drop_le_of_integral_mul_le (V := fun _ ↦ (v : ℝ)) hf
    (integrable_const _) (.of_forall fun _ ↦ v.coe_nonneg)
    (by simpa only [ENNReal.ofReal_coe_nnreal] using h) fun φ _ _ ↦ by
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
  simpa using h'

/-- **The upper tail under a bound for the mean squared drops** (Boucheron, Lugosi and Massart,
Exercise 6.1): `P (f ≥ E f + t) ≤ exp (-t² / (2 v))` for `t ≥ 0`. -/
theorem measureReal_integral_add_le_of_sum_lintegral_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  simpa [le_sub_iff_add_le', neg_div] using
    (hasSubgammaMGF_sub_integral_pi_of_sum_lintegral_sq_max_le hf h).measureReal_ge_le ht

/-- **The lower tail under a bound for the mean squared rises** (Boucheron, Lugosi and Massart,
Exercise 6.1): `P (f ≤ E f - t) ≤ exp (-t² / (2 v))` for `t ≥ 0`. -/
theorem measureReal_le_integral_sub_of_sum_lintegral_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - t} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  have h1 := measureReal_integral_add_le_of_sum_lintegral_sq_max_le (f := -f) hf.neg
    (by simpa only [Pi.neg_apply, neg_sub_neg] using h) ht
  refine (measureReal_mono fun x hx ↦ ?_).trans h1
  simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg] at hx ⊢
  linarith

/-- **The upper tail under a bound for the squared drops** (Boucheron, Lugosi and Massart, Theorem
6.7, where the drop is measured from the infimum over the coordinate). Let the squares of the drops
of `f`, when the coordinate `x i` is replaced by `y i`, add up to at most `v` for almost all `x` and
`y`. Then `E exp (t (f - E f)) ≤ exp (v t² / 2)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v 0 (Measure.pi P) :=
  hasSubgammaMGF_sub_integral_pi_of_sum_lintegral_sq_max_le hf (h.mono fun _ hx ↦
    (sum_lintegral_sq_max_le hf hx).trans_eq (ENNReal.ofReal_coe_nnreal))

/-- **The upper tail under a bound for the squared drops** (Boucheron, Lugosi and Massart, Theorem
6.7): `P (f ≥ E f + t) ≤ exp (-t² / (2 v))` for `t ≥ 0`. -/
theorem measureReal_integral_add_le_of_sum_sq_max_le (hf : Measurable f)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  simpa [le_sub_iff_add_le', neg_div] using
    (hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le hf h).measureReal_ge_le ht

end ProbabilityTheory

end

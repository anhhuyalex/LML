/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma

/-!
# The upper tail of the logarithm of a partition function

Let `x k` be independent random points and let `E x a` be the energy of the configuration `a` for
the points `x`. If only the point `x k` is changed, let the energy of `a` change by at most `c k a`.
The free energy is `log ∫ exp (E x a) dη(a)`. This file proves that its upper tail is sub-Gaussian
with a variance factor `v` that is an upper bound for `∑ k, c k a ^ 2` for every single
configuration `a`. The inequality of McDiarmid needs a bound for `∑ k, (sup_a c k a) ^ 2`, which can
be much larger.

The free energy for the points `y` is at least the free energy for the points `x` plus the average
of `E y - E x` under the Gibbs measure for `x`. So the decrease from `x` to `y` is at most the sum
of the Gibbs averages of `c k` over the coordinates with `x k ≠ y k`, and Talagrand's inequality for
one-sided Lipschitz functions applies. The lower tail has no such bound in general.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_log_integral_exp_sub_integral`: the upper tail bound.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Theorem 6.7 and Example 6.8:
  the same argument for the largest eigenvalue of a random matrix.
* R. van Handel, *Probability in High Dimension*, Theorem 4.20: the inequality of Talagrand.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {X : K → Type*}
  [∀ k, MeasurableSpace (X k)] [∀ k, StandardBorelSpace (X k)]
  {P : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (P k)]
  {η : Measure α} [NeZero η] {E : (∀ k, X k) → α → ℝ} {c : K → α → ℝ} {v : ℝ≥0}

/-- **The upper tail of the free energy.** Let the points `x k` be independent, and let the energies
`E x` have integrable exponentials for every `x`. Let `E x a - E y a` be at most the sum of `c k a`
over the coordinates `k` with `x k ≠ y k`, for all points `x`, `y`. If `∑ k, c k a ^ 2 ≤ v` for
every configuration `a`, then the exponential moments of `log ∫ exp (E x a) dη(a)` minus its mean
are at most `exp (v t² / 2)` for all `t ≥ 0`. -/
theorem hasSubgammaMGF_log_integral_exp_sub_integral [SFinite η]
    (hE : Measurable (Function.uncurry E))
    (hexp : ∀ x, Integrable (fun a => Real.exp (E x a)) η) (hc : ∀ k, Measurable (c k))
    (hEc : ∀ x y a, E x a - E y a ≤ ∑ k, {k | x k ≠ y k}.indicator (fun k => c k a) k)
    (hv : ∀ a, ∑ k, c k a ^ 2 ≤ v) :
    TauCeti.HasSubgammaMGF (fun x => Real.log (∫ a, Real.exp (E x a) ∂η) -
      ∫ y, Real.log (∫ a, Real.exp (E y a) ∂η) ∂Measure.pi P) v 0 (Measure.pi P) := by
  have hck (k : K) (a : α) : |c k a| ≤ √v := Real.abs_le_sqrt
    ((Finset.single_le_sum (fun j _ => sq_nonneg (c j a)) (Finset.mem_univ k)).trans (hv a))
  have hind (x y : ∀ k, X k) (a : α) :
      ∑ k, {k | x k ≠ y k}.indicator (fun k => c k a) k ≤ Fintype.card K * √v := by
    refine (Finset.sum_le_card_nsmul _ _ (√v) fun k _ => ?_).trans_eq (by simp)
    exact indicator_apply_le' (fun _ => (le_abs_self _).trans (hck k a)) fun _ => Real.sqrt_nonneg _
  have hEx (x : ∀ k, X k) : Measurable (E x) := hE.comp measurable_prodMk_left
  have hm : Measurable fun x => Real.log (∫ a, Real.exp (E x a) ∂η) :=
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log
  refine hasSubgammaMGF_sub_integral_pi (c := fun k x => ∫ a, c k a ∂η.tilted (E x))
    hm.aemeasurable (ae_of_all _ fun x y => ?_) (ae_of_all _ fun x => ?_)
  · have := isProbabilityMeasure_tilted (hexp x)
    have hci (k : K) : Integrable (c k) (η.tilted (E x)) :=
      .of_bound (hc k).aestronglyMeasurable (√v) (ae_of_all _ (hck k))
    have hdi : Integrable (fun a => E y a - E x a) (η.tilted (E x)) := by
      refine .of_bound ((hEx y).sub (hEx x)).aestronglyMeasurable (Fintype.card K * √v)
        (ae_of_all _ fun a => abs_sub_le_iff.2 ⟨(hEc y x a).trans (hind y x a),
          (hEc x y a).trans (hind x y a)⟩)
    have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (hexp x)
      (a := fun a => E y a - E x a) (by simpa only [add_sub_cancel] using hexp y) hdi
    simp only [add_sub_cancel] at h
    have hki (k : K) : Integrable (fun a => {k | x k ≠ y k}.indicator (fun k => c k a) k)
        (η.tilted (E x)) := by
      by_cases hk : x k = y k
      · simp [hk]
      · simpa [hk] using hci k
    have h2 : ∫ a, (E x a - E y a) ∂η.tilted (E x) ≤
        ∫ a, ∑ k, {k | x k ≠ y k}.indicator (fun k => c k a) k ∂η.tilted (E x) := by
      refine integral_mono (hdi.neg.congr (ae_of_all _ fun a => neg_sub _ _))
        (integrable_finsetSum _ fun k _ => hki k) (hEc x y)
    have h3 : ∫ a, (E x a - E y a) ∂η.tilted (E x) = -∫ a, (E y a - E x a) ∂η.tilted (E x) := by
      rw [← integral_neg]
      simp only [neg_sub]
    have h4 : ∫ a, ∑ k, {k | x k ≠ y k}.indicator (fun k => c k a) k ∂η.tilted (E x) =
        ∑ k, {k | x k ≠ y k}.indicator (fun k => ∫ a, c k a ∂η.tilted (E x)) k := by
      rw [integral_finsetSum _ fun k _ => hki k]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : x k = y k <;> simp [hk]
    linarith
  · have := isProbabilityMeasure_tilted (hexp x)
    exact sum_sq_integral_le_of_forall_sum_sq_le hc hv

end ProbabilityTheory

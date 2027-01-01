/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# A sum of entropy numbers must contain the radius

Generic chaining bounds the mean of `sup_{s ∈ S} (X s - X s₀)` by `∑ 2 ^ (n / 2) e_n`, where `e_n`
is the smallest radius with at most `2 ^ 2 ^ n` points in a packing of `S`. The sum needs a term for
the distance to `s₀`: for a set of two points all numbers `e_n` are zero, but the mean is
positive.

## Main results

* `ProbabilityTheory.pair_packingNumber_le_and_lintegral_iSup_pos`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.1. The bound there has the term `a δ` for the drift and no other term for the
  radius `δ`, so it is false for `a = 0`, and for all small `a > 0`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **Two points.** The process `X t x = t x` under the standard normal law has sub-Gaussian
increments for the usual distance. All packing numbers of `{0, 1}` are at most `2 ^ 2 ^ n`, for
every `n`, and the mean of `sup_{t ∈ {0, 1}} (X t - X 0)` is positive. -/
theorem pair_packingNumber_le_and_lintegral_iSup_pos :
    (∀ s t : ℝ, TauCeti.HasSubgammaMGF (fun x : ℝ ↦ s * x - t * x) (nnDist s t ^ 2) 0
      (gaussianReal 0 1)) ∧
    (∀ (n : ℕ) (ε : ℝ≥0), packingNumber ε ({0, 1} : Set ℝ) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)) ∧
    0 < ∫⁻ x, ⨆ t ∈ ({0, 1} : Set ℝ), ENNReal.ofReal (t * x - 0 * x) ∂gaussianReal 0 1 := by
  refine ⟨fun s t ↦ HasSubgaussianMGF.hasSubgammaMGF ?_, fun n ε ↦ ?_, ?_⟩
  · have h := ((hasSubgaussianMGF_sub_gaussianReal 0 1).const_mul (s - t)).congr
      (Y := fun x ↦ s * x - t * x) (.of_forall fun x ↦ by simp [sub_mul])
    refine (congrArg (HasSubgaussianMGF _ · _) (NNReal.eq ?_)).mp h
    simp only [NNReal.coe_pow, coe_nnDist, Real.dist_eq, sq_abs]
    exact mul_one _
  · refine (packingNumber_le_encard_self _).trans ((encard_insert_le _ _).trans ?_)
    rw [encard_singleton]
    exact_mod_cast (Nat.pow_le_pow_right two_pos Nat.one_le_two_pow : 2 ^ 1 ≤ 2 ^ 2 ^ n)
  · refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have h1 : ∫⁻ x, (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal x) x ∂gaussianReal 0 1 = 0 := by
      refine le_antisymm (le_trans (lintegral_mono fun x ↦ ?_) h0.le) zero_le
      refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ ({0, 1} : Set ℝ)) ↦
        ENNReal.ofReal (t * x - 0 * x)) 1 (by simp))
      exact (indicator_le_self _ _ x).trans (by simp)
    rw [lintegral_indicator measurableSet_Ioi, lintegral_eq_zero_iff (by fun_prop)] at h1
    have h2 : (gaussianReal 0 1).restrict (Ioi 0) univ = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      exact absurd (ENNReal.ofReal_eq_zero.1 hx) (not_le.2 hx0)
    rw [Measure.restrict_apply_univ,
      TauCeti.Probability.gaussianReal_zero_Ioi_zero one_ne_zero] at h2
    norm_num at h2

end ProbabilityTheory

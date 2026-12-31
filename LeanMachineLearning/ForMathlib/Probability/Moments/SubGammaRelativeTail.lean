/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma

/-!
# Sub-gamma variables whose variance factor contains the mean

Concentration inequalities for a nonnegative variable `Z` with the mean `m` often have the variance
factor `v + a m`. An example is Bousquet's inequality for the supremum of an empirical process. For
the deviation `θ m + t` the part `a m` of the variance factor is at most a multiple of the
deviation, so it only changes the scale factor. The tail is then at most the larger one of a
Gaussian tail with the variance factor `v` and an exponential tail.

## Main results

* `TauCeti.HasSubgammaMGF.measureReal_mul_add_le_le_max`: the bound for the deviation `θ m + t`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 15.9.
* R. Adamczak, *A tail inequality for suprema of unbounded empirical processes with applications to
  Markov chains*, Electron. J. Probab. 13 (2008).
-/

public section

open MeasureTheory Real
open scoped NNReal

/-- A quotient with a sum `v + w` in the denominator is at least one of the quotients for the two
terms, with the weights `q` and `1 - q`. -/
private theorem min_div_le_sq_div {q s t v w k : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t)
    (hts : t ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) (hk : 0 ≤ k) (hwk : w ≤ k * s) :
    min (q * t ^ 2 / (2 * v)) ((1 - q) * t / (2 * k)) ≤ s ^ 2 / (2 * (v + w)) := by
  have hs := ht.trans hts
  have hr : 0 ≤ s ^ 2 / (2 * (v + w)) := by positivity
  by_contra! h
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  have hv0 : 0 < v := hv.lt_of_ne fun h0 ↦
    (h1.trans_eq (by rw [← h0, mul_zero, div_zero])).not_ge hr
  have hk0 : 0 < k := hk.lt_of_ne fun h0 ↦
    (h2.trans_eq (by rw [← h0, mul_zero, div_zero])).not_ge hr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1 h2
  have hs0 : 0 < s := hs.lt_of_ne fun h0 ↦ by
    have ht0 : t = 0 := le_antisymm (hts.trans_eq h0.symm) ht
    simp [ht0, ← h0] at h1
  have h3 : s ^ 2 * v < s ^ 2 * (q * (v + w)) := by
    have : q * t ^ 2 * (v + w) ≤ q * s ^ 2 * (v + w) := by gcongr
    linarith
  have h4 : s * w < s * ((1 - q) * (v + w)) := by
    have h5 : (1 - q) * t * (v + w) ≤ (1 - q) * s * (v + w) := by
      have := sub_nonneg.2 hq1
      gcongr
    have h6 := mul_le_mul_of_nonneg_left hwk hs
    linarith
  linarith [lt_of_mul_lt_mul_left h3 (sq_nonneg s), lt_of_mul_lt_mul_left h4 hs]

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- **A tail bound relative to the mean** (Boucheron, Lugosi and Massart, Exercise 15.9). Let `X` be
sub-gamma with the variance factor `v + a m` and the scale factor `c`. For `θ > 0`, `t ≥ 0` and
`q ∈ [0, 1]`, the probability of `X ≥ θ m + t` is at most the maximum of `exp (-q t² / (2 v))` and
`exp (-(1 - q) t / (2 (c + a / θ)))`. In the applications `X = Z - 𝔼 Z` and `m = 𝔼 Z`. -/
theorem HasSubgammaMGF.measureReal_mul_add_le_le_max {v a m c : ℝ≥0}
    (h : HasSubgammaMGF X (v + a * m) c μ) {θ q t : ℝ} (hθ : 0 < θ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) :
    μ.real {ω | θ * m + t ≤ X ω} ≤
      max (exp (-(q * t ^ 2 / (2 * v)))) (exp (-((1 - q) * t / (2 * (c + a / θ))))) := by
  have hm : 0 ≤ θ * m := mul_nonneg hθ.le m.coe_nonneg
  refine (h.measureReal_ge_le (add_nonneg hm ht)).trans ?_
  have key := min_div_le_sq_div (w := a * m + c * (θ * m + t)) (k := c + a / θ) hq0 hq1 ht
    (le_add_of_nonneg_left hm) v.coe_nonneg (by positivity) (by positivity) ?_
  · rw [← exp_monotone.map_max, max_neg_neg]
    refine exp_le_exp.2 (neg_le_neg (key.trans_eq ?_))
    push_cast
    rw [add_assoc]
  · have h1 : a / θ * (θ * m + t) = a * m + a / θ * t := by field
    rw [add_mul, h1]
    have : 0 ≤ a / θ * t := by positivity
    linarith

end TauCeti

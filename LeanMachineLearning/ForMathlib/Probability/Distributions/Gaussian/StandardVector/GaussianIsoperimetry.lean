/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.InnerThickening
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BobkovInequality
import LeanMachineLearning.ForMathlib.Probability.GaussianIsoperimetricEnlargement
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# The Gaussian isoperimetric theorem

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space, let `Φ`
be the distribution function of the standard Gaussian law on the line, and let `A_t` be the
`t`-neighbourhood of a set `A`. If `Φ (a) ≤ γ (A)`, then `Φ (a + t) ≤ γ (A_t)`. For a half-space
`A = {x | ⟪x, ν⟫ ≤ a}` with a unit vector `ν` there is equality. So among all sets with a given
Gaussian measure, half-spaces have the smallest neighbourhoods and the smallest boundary measure.
No constant depends on the dimension, and the sets do not need to be measurable.

## Main results

* `ProbabilityTheory.cdf_gaussianReal_add_le_measureReal_stdGaussian_cthickening` and
  `ProbabilityTheory.cdf_gaussianReal_add_le_measureReal_stdGaussian_thickening`: closed and open
  neighbourhoods.
* `ProbabilityTheory.ofReal_gaussianIsoperimetricProfile_le_liminf_stdGaussian`: the boundary
  measure.
* `ProbabilityTheory.measureReal_stdGaussian_thickening_setOf_inner_le` and
  `ProbabilityTheory.tendsto_stdGaussian_thickening_setOf_inner_le_sdiff`: half-spaces.
* `LipschitzWith.measureReal_stdGaussian_add_le_le`: Lipschitz functions and their medians.
* `ProbabilityTheory.measureReal_stdGaussian_le_infDist_le`: the points far from a set of measure at
  least `1 / 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Sections 10.4 and 10.5.
* M. Ledoux, *The Concentration of Measure Phenomenon*, AMS, 2001, Section 1.2.
-/

public section

open MeasureTheory Filter Set Metric TauCeti.Probability
open scoped NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : Set E}

/-- **The Gaussian isoperimetric theorem** for closed neighbourhoods (Boucheron, Lugosi and Massart,
Theorem 10.15). If `Φ (a) ≤ γ (A)`, then the set of the points with distance at most `t ≥ 0` from
`A` has at least the measure `Φ (a + t)`. -/
theorem cdf_gaussianReal_add_le_measureReal_stdGaussian_cthickening {a t : ℝ}
    (ha : cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A) (ht : 0 ≤ t) :
    cdf (gaussianReal 0 1) (a + t) ≤ (stdGaussian E).real (cthickening t A) :=
  cdf_gaussianReal_add_le_measureReal_cthickening
    (fun _ ⟨_, hf⟩ => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith hf)
    ha ht

/-- **The Gaussian isoperimetric theorem** (Boucheron, Lugosi and Massart, Theorem 10.15). If
`Φ (a) ≤ γ (A)`, then the set of the points with distance less than `t > 0` from `A` has at least
the measure `Φ (a + t)`. -/
theorem cdf_gaussianReal_add_le_measureReal_stdGaussian_thickening {a t : ℝ}
    (ha : cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A) (ht : 0 < t) :
    cdf (gaussianReal 0 1) (a + t) ≤ (stdGaussian E).real (thickening t A) :=
  cdf_gaussianReal_add_le_measureReal_thickening
    (fun _ ⟨_, hf⟩ => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith hf)
    ha ht

/-- **The Gaussian isoperimetric inequality for the boundary measure** (Boucheron, Lugosi and
Massart, Theorem 10.14). The lower limit of `γ (A_t \ A) / t` for `t → 0` is at least `I (γ (A))`,
where `I` is the Gaussian isoperimetric function. -/
theorem ofReal_gaussianIsoperimetricProfile_le_liminf_stdGaussian (A : Set E) :
    ENNReal.ofReal (gaussianIsoperimetricProfile ((stdGaussian E).real A)) ≤
      liminf (fun t => stdGaussian E (thickening t A \ A) / ENNReal.ofReal t) (𝓝[>] 0) :=
  ofReal_gaussianIsoperimetricProfile_le_liminf_measure_thickening_sdiff
    (fun _ ⟨_, hf⟩ => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith hf) A

/-- **Half-spaces give equality in the Gaussian isoperimetric theorem** (Boucheron, Lugosi and
Massart, Theorem 10.15). The half-space `{x | ⟪x, ν⟫ ≤ s}` has the measure `Φ (s)`, and its
`t`-neighbourhood has the measure `Φ (s + t)`. -/
theorem measureReal_stdGaussian_thickening_setOf_inner_le {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) {t : ℝ}
    (ht : 0 < t) : (stdGaussian E).real (thickening t {x | ⟪x, ν⟫ ≤ s}) =
      cdf (gaussianReal 0 1) (s + t) := by
  rw [thickening_setOf_inner_le hν ht, measureReal_stdGaussian_setOf_inner_lt hν]

/-- **Half-spaces give equality in the inequality for the boundary measure** (Boucheron, Lugosi and
Massart, Theorem 10.14). The boundary measure of `{x | ⟪x, ν⟫ ≤ s}` is the Gaussian density `φ (s)`.
This is `I (Φ (s))` by `TauCeti.Probability.gaussianIsoperimetricProfile_cdf`. -/
theorem tendsto_stdGaussian_thickening_setOf_inner_le_sdiff {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    Tendsto (fun t => stdGaussian E (thickening t {x | ⟪x, ν⟫ ≤ s} \ {x | ⟪x, ν⟫ ≤ s}) /
      ENNReal.ofReal t) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (gaussianPDFReal 0 1 s))) := by
  refine (tendsto_ofReal_cdf_gaussianReal_add_sub_div s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← measureReal_stdGaussian_thickening_setOf_inner_le hν s ht,
    ← measureReal_stdGaussian_setOf_inner_le hν s, ← measureReal_sdiff (self_subset_thickening ht _)
      (measurableSet_le (by fun_prop) measurable_const), ofReal_measureReal]

/-- **Lipschitz functions of a Gaussian vector** (Boucheron, Lugosi and Massart, Theorem 10.17). Let
`f` be Lipschitz with constant `K`, and let `f ≤ m` have probability at least `1 / 2`, for example
because `m` is a median. Then `f ≥ m + t` has probability at most `1 - Φ (t / K)` for all `t > 0`.
There is equality for `f x = ⟪x, ν⟫` with `‖ν‖ = 1`, `m = 0` and `K = 1`. -/
theorem _root_.LipschitzWith.measureReal_stdGaussian_add_le_le {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {m t : ℝ} (hm : 1 / 2 ≤ (stdGaussian E).real {x | f x ≤ m})
    (ht : 0 < t) : (stdGaussian E).real {x | m + t ≤ f x} ≤ 1 - cdf (gaussianReal 0 1) (t / K) := by
  simpa only [zero_add] using measureReal_add_le_le_one_sub_cdf_of_lipschitzWith
    (fun _ ⟨_, hf⟩ => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith hf) hf
    ((cdf_gaussianReal_self 0 one_ne_zero).trans_le hm) ht

/-- **Points far from a set of Gaussian measure at least `1 / 2` are rare.** The points with
distance at least `t > 0` from the set have probability at most `exp (-t² / 2) / 2`. -/
theorem measureReal_stdGaussian_le_infDist_le (hA : 1 / 2 ≤ (stdGaussian E).real A) {t : ℝ}
    (ht : 0 < t) : (stdGaussian E).real {x | t ≤ infDist x A} ≤ Real.exp (-t ^ 2 / 2) / 2 := by
  have h := (lipschitz_infDist_pt A).measureReal_stdGaussian_add_le_le (m := 0)
    (hA.trans (measureReal_mono fun x hx => (infDist_zero_of_mem hx).le)) ht
  rw [NNReal.coe_one, div_one] at h
  simpa only [zero_add] using h.trans (one_sub_cdf_gaussianReal_le_exp_div_two ht.le)

end ProbabilityTheory

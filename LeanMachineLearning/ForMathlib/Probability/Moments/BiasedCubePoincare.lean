/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RussoFormula
public import TauCeti.Probability.Concentration.EfronStein
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultilinearExtension

/-!
# The Poincaré inequality on the biased cube

For independent Bernoulli coordinates with parameters `p i`, the variance of a function `c` on the
cube is at most `∑ i, p i (1 - p i) 𝔼 (Δᵢ c)²`, where `Δᵢ c` is the difference of `c` between
`q i = true` and `q i = false`. It is stated through the multilinear extension, which is the mean.

## Main results

* `multilinearExtension_sq_sub_sq_le`: the inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 2.4 and the
  proof of Corollary 8.6.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Set unitInterval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Poincaré inequality on the biased cube.** -/
theorem multilinearExtension_sq_sub_sq_le (c : (ι → Bool) → ℝ) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    multilinearExtension (fun q => c q ^ 2) p - multilinearExtension c p ^ 2 ≤
      ∑ i, p i * (1 - p i) * multilinearExtension
        (fun q => (c (update q i true) - c (update q i false)) ^ 2) p := by
  set P : ι → unitInterval := fun i => ⟨p i, hp i⟩ with hP
  have hint (d : (ι → Bool) → ℝ) :
      ∫ q, d q ∂Measure.pi (fun i => Ber(true, false, P i)) = multilinearExtension d p :=
    integral_pi_bernoulliMeasure_eq_multilinearExtension P d
  have hES := TauCeti.Probability.variance_pi_le_sum_integral_variance
    (fun i => Ber(true, false, P i)) (measurable_of_finite c) .of_discrete
  rw [variance_eq_sub .of_discrete] at hES
  simp only [hint, Pi.pow_def] at hES
  refine hES.trans_eq (sum_congr rfl fun i _ => ?_)
  simp only [TauCeti.Probability.variance_bernoulliMeasure]
  rw [← hint, ← hint]
  exact integral_const_mul _ _

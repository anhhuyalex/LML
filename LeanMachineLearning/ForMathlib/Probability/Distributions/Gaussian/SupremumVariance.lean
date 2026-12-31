/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import TauCeti.Probability.Distributions.Gaussian.SupLipschitz
import TauCeti.Probability.RandomField.GaussianField.BorellTIS

/-!
# The variance of the supremum of a Gaussian process

The supremum of a Gaussian process on a countable set has variance at most the largest variance of
the variables. The covariances do not matter, and neither does the number of variables. The same
bound holds for every function of a Gaussian vector that is Lipschitz for the sup norm.

Both bounds follow from sub-Gaussian concentration, because a variable that is sub-Gaussian about
its mean has variance at most its variance proxy
(`ProbabilityTheory.HasSubgaussianMGF.variance_le`). For independent standard Gaussian variables the
bound is not sharp; see `ProbabilityTheory.variance_iSup_stdGaussian_le`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.variance_iSup_le`: the supremum of a Gaussian process.
* `LipschitzWith.variance_comp_multivariateGaussian_le`: functions that are Lipschitz for the sup
  norm.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.8(b).
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The variance of the supremum of a Gaussian process** on a countable set is at most the
largest variance of the variables. The process need not be centered. For a finite index set the
boundedness of the paths is automatic. -/
theorem IsGaussianProcess.variance_iSup_le [Countable T] {f : T → Ω → ℝ}
    (hf : IsGaussianProcess f P) {c : ℝ≥0} (hc : ∀ t, Var[f t; P] ≤ c)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t => f t ω)) :
    Var[fun ω => ⨆ t, f t ω; P] ≤ c :=
  have := hf.isProbabilityMeasure
  (hf.hasSubgaussianMGF_iSup_sub_integral_of_variance_le hc hbdd).variance_le

/-- **The variance of a Lipschitz function of a Gaussian vector.** If the coordinates have variance
at most `a` and `f` is `K`-Lipschitz for the sup norm, then the variance of `f` is at most
`K² a`. -/
theorem _root_.LipschitzWith.variance_comp_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} {a K : ℝ≥0} {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K f)
    (m : EuclideanSpace ℝ ι) (hS : ∀ i, S i i ≤ a) :
    Var[fun x : EuclideanSpace ℝ ι => f fun i => x i; multivariateGaussian m S] ≤ K ^ 2 * a := by
  simpa using (hf.hasSubgaussianMGF_multivariateGaussian_sub_integral m hS).variance_le

end ProbabilityTheory

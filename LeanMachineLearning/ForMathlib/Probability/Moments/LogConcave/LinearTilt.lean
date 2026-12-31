/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Convex.Strong
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.LogSobolev
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance

/-!
# Linear functionals under uniformly log-concave measures and their exponential tilts

Let `H` be `m`-strongly convex on a convex set `C` of a finite-dimensional normed space, `m > 0`,
and let `μ` have a density proportional to `exp (-H)` on `C`. Let `ℓ` be a continuous linear
functional.
The exponential tilt of `μ` by `t ℓ` has the potential `H - t ℓ`, which is `m`-strongly convex too.
So the Brascamp--Lieb bound of the variance holds for all tilts with the same constant.

## Main results

* `integrableExpSet_eq_univ_of_strongConvexOn`: `ℓ` has all exponential moments.
* `variance_tilted_mul_le_of_strongConvexOn`: the variance of `ℓ` is at most `‖ℓ‖² / m` for all
  exponential tilts of `μ`.

## References

* H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn-Minkowski and Prékopa-Leindler theorems,
  including inequalities for log concave functions, and with an application to the diffusion
  equation*, Journal of Functional Analysis 22 (1976), 366--389.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E}
  {H : E → ℝ} {m : ℝ≥0}

/-- **Linear functionals have all exponential moments under a uniformly log-concave measure.** The
potential `H` is `m`-strongly convex on `C`, with `m > 0`. -/
theorem integrableExpSet_eq_univ_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    (ℓ : StrongDual ℝ E) :
    integrableExpSet ℓ ((μ₀.restrict C).tilted fun x => -H x) = univ := by
  obtain ⟨-, h⟩ := integrable_and_hasSubgaussianMGF_of_strongConvexOn (μ₀ := μ₀) hH hm
    (ℓ.lipschitzWith.lipschitzOnWith (s := C)) rfl
  refine eq_univ_of_forall fun t => ((h.integrable_exp_mul t).mul_const
    (Real.exp (t * ∫ y, ℓ y ∂(μ₀.restrict C).tilted fun x => -H x))).congr (.of_forall fun x => ?_)
  simp only [← Real.exp_add]
  ring_nf

/-- **The Brascamp--Lieb bound for all exponential tilts.** Let `H` be `m`-strongly convex on `C`,
with `m > 0`, and let `μ` have a density proportional to `exp (-H)` on `C`. For every `t` the
variance of the linear functional `ℓ` under the tilt of `μ` by `t ℓ` is at most `‖ℓ‖² / m`. -/
theorem variance_tilted_mul_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    (ℓ : StrongDual ℝ E) (t : ℝ) :
    Var[ℓ; ((μ₀.restrict C).tilted fun x => -H x).tilted fun x => t * ℓ x] ≤ ‖ℓ‖ ^ 2 / m := by
  by_cases hi : Integrable (fun x => Real.exp (-H x)) (μ₀.restrict C)
  swap
  · simpa [tilted_of_not_integrable hi, variance_zero_measure] using by positivity
  have hH' : StrongConvexOn C m fun x => H x - t * ℓ x := by
    simpa [sub_eq_add_neg, Pi.add_def] using hH.add_convexOn (g := fun x => -(t * ℓ x))
      (((-(t • ℓ)).toLinearMap.convexOn hH.1).congr fun x _ => by simp)
  obtain ⟨-, h⟩ := integrable_and_hasSubgaussianMGF_of_strongConvexOn (μ₀ := μ₀) hH' hm
    (ℓ.lipschitzWith.lipschitzOnWith (s := C)) rfl
  rw [tilted_tilted hi, show ((fun x => -H x) + fun x => t * ℓ x) = fun x => -(H x - t * ℓ x) from
    funext fun x => by simp only [Pi.add_apply]; ring]
  exact h.variance_le.trans_eq (by simp [div_eq_inv_mul])

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance matrices are positive semidefinite

For the entrywise integral of positive semidefinite matrices use `TauCeti.posSemidef_integral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Matrix

/-- **The covariance matrix of square integrable functions is positive semidefinite.** -/
theorem posSemidef_covariance_of_memLp {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (g : ι → α → ℝ) (hg : ∀ u, MemLp (g u) 2 ν) :
    (Matrix.of fun u v => ∫ a, g u a * g v a ∂ν - (∫ a, g u a ∂ν) * ∫ a, g v a ∂ν).PosSemidef := by
  convert posSemidef_covariance hg using 4 with u v
  exact (covariance_eq_sub (hg u) (hg v)).symm

/-- **The covariance matrix of bounded measurable functions is positive semidefinite.** -/
theorem posSemidef_covariance_of_bounded {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (g : ι → α → ℝ) (hg : ∀ u, Measurable (g u))
    {B : ℝ} (hB : ∀ u a, |g u a| ≤ B) :
    (Matrix.of fun u v => ∫ a, g u a * g v a ∂ν - (∫ a, g u a ∂ν) * ∫ a, g v a ∂ν).PosSemidef :=
  posSemidef_covariance_of_memLp ν g fun u => MemLp.of_bound (hg u).aestronglyMeasurable B
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hB u a)

end Matrix

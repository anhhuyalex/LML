/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Coordinates of a standard Gaussian vector

Restricting a standard Gaussian vector of `ℝ^κ` to the coordinates in the range of an injective map
`e : ι → κ` gives a standard Gaussian vector of `ℝ^ι`.

## Main results

* `ProbabilityTheory.measurePreserving_stdGaussian_comp_of_injective`: the statement.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Restricting a standard Gaussian vector to some of its coordinates gives a standard Gaussian
vector. -/
theorem measurePreserving_stdGaussian_comp_of_injective {e : ι → κ} (he : Function.Injective e) :
    MeasurePreserving (fun z : EuclideanSpace ℝ κ => WithLp.toLp 2 fun i => z (e i))
      (stdGaussian (EuclideanSpace ℝ κ)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  set Q : Matrix ι κ ℝ := Matrix.of fun i k => if e i = k then 1 else 0
  have hQ : Q * Q.transpose = 1 := by
    ext i j
    simp [Q, Matrix.mul_apply, Matrix.one_apply, he.eq_iff, eq_comm]
  have hQz (z : EuclideanSpace ℝ κ) : Q.toEuclideanLin z = WithLp.toLp 2 fun i => z (e i) := by
    ext i
    simp [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hm : Measurable fun z : EuclideanSpace ℝ κ => WithLp.toLp 2 fun i => z (e i) := by
    fun_prop
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ κ)).map
      fun z => WithLp.toLp 2 fun i => z (e i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm, Measure.ext fun t ht => ?_⟩
  have h := Matrix.integral_comp_toEuclideanLin_stdGaussian Q (f := t.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator ht).aestronglyMeasurable
  rw [hQ, multivariateGaussian_zero_one] at h
  simp only [hQz] at h
  rw [← integral_map hm.aemeasurable (measurable_const.indicator ht).aestronglyMeasurable,
    integral_indicator_const _ ht, integral_indicator_const _ ht] at h
  simp only [smul_eq_mul, mul_one] at h
  exact (measureReal_eq_measureReal_iff).1 h

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Independent Gaussian coordinates as a scaled standard Gaussian

The product `Measure.pi (fun _ => gaussianReal 0 v)` of independent centred Gaussians with
variance `v` is, after `WithLp.toLp 2`, the image of the standard Gaussian of
`EuclideanSpace ℝ κ` under the scaling `x ↦ √v • x`. This lets results stated for
`stdGaussian` (the Gaussian Poincaré inequality) be used for i.i.d. Gaussian coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ]

/-- **Independent `N(0, v)` coordinates are a scaled standard Gaussian:** the law of the vector
of i.i.d. `N(0, v)` coordinates, seen in `EuclideanSpace ℝ κ`, is the image of `stdGaussian`
under `x ↦ √v • x`. -/
theorem map_toLp_pi_gaussianReal (v : ℝ≥0) :
    (Measure.pi fun _ : κ => gaussianReal 0 v).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => Real.sqrt v • x) := by
  have hsc : (Measure.pi fun _ : κ => gaussianReal 0 v) =
      (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun x i => Real.sqrt v * x i) := by
    rw [Measure.pi_map_pi (fun _ => (measurable_const_mul (Real.sqrt v)).aemeasurable)]
    congr 1
    ext1 i
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [hsc, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop),
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  congr 1

end ProbabilityTheory

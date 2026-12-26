/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The area of a part of a sphere

Let `E` be a Euclidean space of dimension `d`, and let `r > 0`. The `(d - 1)`-dimensional area of
the points of a Borel set `A` on the sphere of radius `r` is the area of the whole sphere times the
uniform probability of the points `u` of the unit sphere with `r u ∈ A`. The area is the normalized
Hausdorff measure `μHE[d - 1]`.

## Main results

* `TauCeti.Probability.euclideanHausdorffMeasure_sphere_inter`: this identity.
-/

public section

open MeasureTheory Measure Metric Set Module
open scoped ENNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The area of a part of a sphere** of radius `r` around the origin is the area of the sphere
times the uniform probability of the part. -/
theorem euclideanHausdorffMeasure_sphere_inter {r : ℝ} (hr : 0 < r) {A : Set E}
    (hA : MeasurableSet A) :
    μHE[finrank ℝ E - 1] (sphere (0 : E) r ∩ A) =
      μHE[finrank ℝ E - 1] (sphere (0 : E) r) *
        uniformSphereMeasure E {u : sphere (0 : E) 1 | r • (u : E) ∈ A} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h : sphere (0 : E) r = ∅ :=
      sphere_eq_empty_of_subsingleton hr.ne'
    simp [h]
  have h1 : μHE[finrank ℝ E - 1] (sphere (0 : E) r ∩ A) = ENNReal.ofReal r ^ (finrank ℝ E - 1) *
      (volume : Measure E).toSphere {u : sphere (0 : E) 1 | r • (u : E) ∈ A} := by
    have h2 := euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (E := E) (finrank ℝ E - 1) 0 hr
    rw [euclideanHausdorffMeasure_restrict_sphere, map_map (by fun_prop) (by fun_prop)] at h2
    rw [inter_comm, ← restrict_apply hA, h2, smul_apply, map_apply (by fun_prop) hA]
    simp [preimage]
  have h0 : (volume : Measure E).toSphere univ ≠ 0 := by
    rw [toSphere_apply_univ]
    exact mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') (measure_ball_pos _ _ one_pos).ne'
  have h2 (T : Set (sphere (0 : E) 1)) : (volume : Measure E).toSphere T =
      (volume : Measure E).toSphere univ * uniformSphereMeasure E T := by
    rw [uniformSphereMeasure_def, smul_apply, smul_eq_mul,
      ENNReal.mul_inv_cancel_left h0 (measure_ne_top _ _)]
  rw [h1, h2, euclideanHausdorffMeasure_sphere _ hr, ← toSphere_apply_univ]
  ring

end TauCeti.Probability

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.Pi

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

/-- Independent centred Gaussian variables of variance `v` are `√v` times standard ones. -/
theorem pi_gaussianReal_eq_map_sqrt_mul (v : ℝ≥0) :
    (Measure.pi fun _ : κ => gaussianReal 0 v) =
      (Measure.pi fun _ : κ => gaussianReal 0 1).map fun z j => √(v : ℝ) * z j := by
  have h : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt v.coe_nonneg
  rw [← h]
  exact (Measure.pi_map_pi (f := fun _ => (√(v : ℝ) * ·)) fun _ => by fun_prop).symm

/-- **Independent `N(0, v)` coordinates are a scaled standard Gaussian:** the law of the vector
of i.i.d. `N(0, v)` coordinates, seen in `EuclideanSpace ℝ κ`, is the image of `stdGaussian`
under `x ↦ √v • x`. -/
theorem map_toLp_pi_gaussianReal (v : ℝ≥0) :
    (Measure.pi fun _ : κ => gaussianReal 0 v).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => Real.sqrt v • x) := by
  rw [pi_gaussianReal_eq_map_sqrt_mul, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop),
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  congr 1

/-- **The covariance of i.i.d. standard Gaussian coordinates is the identity:**
`𝔼[ω k ω l] = 1` if `k = l` and `0` otherwise. -/
theorem integral_pi_gaussianReal_coord_mul [DecidableEq κ] (k l : κ) :
    ∫ ω : κ → ℝ, ω k * ω l ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst h
    have := integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x * x) (by fun_prop)
    simp only [ite_true]
    rw [this]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at hv
    simpa [sq] using hv
  · have := TauCeti.integral_comp_eval_mul_comp_eval (fun _ : κ => gaussianReal 0 1) (i := l)
      (j := k) h (fun x : ℝ => x) (fun x : ℝ => x)
    simpa [h] using this

/-- The coordinates of i.i.d. standard Gaussians are centered. -/
theorem integral_pi_gaussianReal_coord (k : κ) :
    ∫ ω : κ → ℝ, ω k ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  rw [integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (by fun_prop)]
  simp

end ProbabilityTheory

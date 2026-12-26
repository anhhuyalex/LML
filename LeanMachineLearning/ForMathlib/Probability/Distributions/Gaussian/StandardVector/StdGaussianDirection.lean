/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The direction of a standard Gaussian vector is uniform on the sphere

On a nontrivial finite-dimensional real inner product space `E`, the normalized vector
`x ↦ ‖x‖⁻¹ • x` of a standard Gaussian `x` has the uniform law on the unit sphere, Tau Ceti's
`uniformSphereMeasure`, viewed as a measure on `E`. The map sends `0` to `0`, which the Gaussian
never charges, so no value on the sphere has to be assigned to `0`. The law of the direction is Tau
Ceti's `stdGaussian_map_sphereDirection`; this file gives the form without the assigned value, and
the form for the rows of a Gaussian matrix. Dimension one is included.

## Main declarations

* `ProbabilityTheory.map_normalize_stdGaussian_eq`: the law of the direction of `stdGaussian E`.
* `ProbabilityTheory.inner_nonneg_normalize_iff`: normalizing a normal vector keeps its
  half-space `{x | 0 ≤ ⟪x, g⟫}`.
* `ProbabilityTheory.map_normalize_toLp_pi_pi_gaussianReal`: the rows of a matrix of i.i.d.
  standard normals, normalized, are i.i.d. with the uniform-direction law.
* `ProbabilityTheory.iIndepFun_normalize_toLp_pi_pi_gaussianReal`: the normalized rows are
  independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric TauCeti.Probability
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The direction of a standard Gaussian is uniform on the unit sphere.** For `E` nontrivial,
the law of `‖x‖⁻¹ • x` under `stdGaussian E` is the uniform law on the unit sphere, viewed as a
measure on `E`. This is Tau Ceti's `stdGaussian_map_sphereDirection` for the map that sends `0` to
`0`. -/
theorem map_normalize_stdGaussian_eq [Nontrivial E] :
    (stdGaussian E).map (fun x : E => ‖x‖⁻¹ • x) =
      (uniformSphereMeasure E).map (Subtype.val : sphere (0 : E) 1 → E) := by
  obtain ⟨e, he⟩ := NormedSpace.sphere_nonempty (E := E).2 zero_le_one
  have h0 : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
    simpa [ae_iff] using stdGaussian_submodule_eq_zero (E := E) ⊥ bot_ne_top
  rw [← stdGaussian_map_sphereDirection ⟨e, he⟩, Measure.map_map measurable_subtypeVal
    (TauCeti.measurable_sphereDirection _)]
  exact Measure.map_congr
    (h0.mono fun x hx => (TauCeti.coe_sphereDirection_of_ne_zero _ hx).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Normalizing a normal vector keeps its half-space.**  For any `g`, `x ∈ E`:
`0 ≤ ⟪x, ‖g‖⁻¹ • g⟫ ↔ 0 ≤ ⟪x, g⟫`.  For `g = 0` both sides hold. -/
theorem inner_nonneg_normalize_iff (g x : E) :
    0 ≤ ⟪x, ‖g‖⁻¹ • g⟫_ℝ ↔ 0 ≤ ⟪x, g⟫_ℝ := by
  rw [real_inner_smul_right]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · exact mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hg))

section Rows

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **A normalized Gaussian vector in coordinates has the uniform-direction law.**  For `κ`
nonempty, the normalized `toLp` image of a vector of i.i.d. standard normals has the law of
`map_normalize_stdGaussian_eq` on `EuclideanSpace ℝ κ`. -/
theorem map_normalize_toLp_pi_gaussianReal [Nonempty κ] :
    (Measure.pi fun _ : κ => gaussianReal 0 1).map
        (fun x : κ → ℝ => ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x) =
      (uniformSphereMeasure (EuclideanSpace ℝ κ)).map
        (Subtype.val : sphere (0 : EuclideanSpace ℝ κ) 1 → EuclideanSpace ℝ κ) := by
  rw [← map_normalize_stdGaussian_eq, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **The normalized rows of an i.i.d. Gaussian matrix are i.i.d. uniform directions.**  The
pushforward of `Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1` under the normalized rows
is the product of the uniform-direction law. -/
theorem map_normalize_toLp_pi_pi_gaussianReal [Nonempty κ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1).map
        (fun (g : ι → κ → ℝ) (k : ι) => ‖WithLp.toLp 2 (g k)‖⁻¹ • WithLp.toLp 2 (g k)) =
      Measure.pi fun _ : ι =>
        (uniformSphereMeasure (EuclideanSpace ℝ κ)).map
          (Subtype.val : sphere (0 : EuclideanSpace ℝ κ) 1 → EuclideanSpace ℝ κ) := by
  rw [Measure.pi_map_pi (f := fun (_ : ι) (x : κ → ℝ) => ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x)
    fun _ => (by fun_prop : Measurable _).aemeasurable]
  simp only [map_normalize_toLp_pi_gaussianReal]

/-- **The normalized rows of an i.i.d. Gaussian matrix are independent.** -/
theorem iIndepFun_normalize_toLp_pi_pi_gaussianReal :
    iIndepFun (fun (k : ι) (g : ι → κ → ℝ) => ‖WithLp.toLp 2 (g k)‖⁻¹ • WithLp.toLp 2 (g k))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) :=
  iIndepFun_pi (X := fun _ (x : κ → ℝ) => ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x)
    (μ := fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1)
    fun _ => (by fun_prop : Measurable _).aemeasurable

end Rows

end ProbabilityTheory

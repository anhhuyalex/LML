/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Comparing a set with its radial sections on a shell

Let `x` be a random vector whose direction and norm are independent, for instance a standard
Gaussian vector. Let `A` be a set that contains `t • x` whenever it contains `x` and `1 ≤ t`, for
instance an intersection of half-spaces that do not contain the origin in their interior. The
radial section of `A` at radius `r` is the set of directions `u` with `r • u ∈ A`. It increases
with `r`, so on a shell of vectors of norm at least `r` the set `A` has conditional probability at
least that of its section at radius `r`, and on a shell of vectors of norm at most `r` it has
conditional probability at most that.

This is the general form of the passage from a rotation invariant confinement to the sphere in
the Gardner problem.

## Main results

* `ProbabilityTheory.map_sphereDirection_mul_le_measure_inter_norm`: the lower bound on an outer
  shell.
* `ProbabilityTheory.measure_inter_norm_le_map_sphereDirection_mul`: the upper bound on an inner
  shell.
* `ProbabilityTheory.uniformSphereMeasure_mul_stdGaussian_le` and
  `ProbabilityTheory.stdGaussian_inter_norm_le`: the two bounds for the standard Gaussian
  measure, whose direction is uniform on the sphere.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4,
  (8.97)-(8.104).
-/

public section

open MeasureTheory ProbabilityTheory Metric Set

open TauCeti TauCeti.Probability

namespace ProbabilityTheory

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {e : sphere (0 : E) 1} {A : Set E} {r : ℝ} {S : Set ℝ}

/-- **Lower bound on an outer shell.** If the direction and the norm are independent under `μ` and
`A` is closed under multiplication by scalars `t ≥ 1`, then on a shell of vectors of norm at least
`r` the set `A` has at least the proportion of its radial section at radius `r`. -/
theorem map_sphereDirection_mul_le_measure_inter_norm (hr : 0 < r) (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ici r)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ.map (sphereDirection e) {u | r • (u : E) ∈ A} * μ ((fun x => ‖x‖) ⁻¹' S) ≤
      μ (A ∩ (fun x => ‖x‖) ⁻¹' S) := by
  have hT : MeasurableSet {u : sphere (0 : E) 1 | r • (u : E) ∈ A} :=
    (measurable_subtypeVal.const_smul r) hAm
  rw [Measure.map_apply (measurable_sphereDirection e) hT,
    ← hind.measure_inter_preimage_eq_mul _ _ hT hS]
  refine measure_mono fun x hx => ⟨?_, hx.2⟩
  have hrx : r ≤ ‖x‖ := hSr hx.2
  have h := hA _ hx.1 (‖x‖ / r) ((one_le_div hr).2 hrx)
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne', norm_smul_sphereDirection] at h

/-- **Upper bound on an inner shell.** If the direction and the norm are independent under `μ` and
`A` is closed under multiplication by scalars `t ≥ 1`, then on a shell of nonzero vectors of norm
at most `r` the set `A` has at most the proportion of its radial section at radius `r`. -/
theorem measure_inter_norm_le_map_sphereDirection_mul (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ioc 0 r)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ (A ∩ (fun x => ‖x‖) ⁻¹' S) ≤
      μ.map (sphereDirection e) {u | r • (u : E) ∈ A} * μ ((fun x => ‖x‖) ⁻¹' S) := by
  have hT : MeasurableSet {u : sphere (0 : E) 1 | r • (u : E) ∈ A} :=
    (measurable_subtypeVal.const_smul r) hAm
  rw [Measure.map_apply (measurable_sphereDirection e) hT,
    ← hind.measure_inter_preimage_eq_mul _ _ hT hS]
  refine measure_mono fun x hx => ⟨?_, hx.2⟩
  obtain ⟨hx0, hxr⟩ := hSr hx.2
  have h := hA _ hx.1 (r / ‖x‖) ((one_le_div hx0).2 hxr)
  rw [← norm_smul_sphereDirection e x, smul_smul, norm_smul_sphereDirection,
    div_mul_cancel₀ _ hx0.ne'] at h
  exact h

end NormedSpace

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {A : Set E} {r : ℝ} {S : Set ℝ}

/-- **Lower bound on an outer shell for a Gaussian vector.** If `A` is closed under multiplication
by scalars `t ≥ 1`, the uniform measure of its section at radius `r`, times the Gaussian measure of
a shell of vectors of norm at least `r`, is at most the Gaussian measure of `A` in the shell. -/
theorem uniformSphereMeasure_mul_stdGaussian_le (hr : 0 < r) (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ici r) :
    uniformSphereMeasure E {u | r • (u : E) ∈ A} * stdGaussian E ((fun x => ‖x‖) ⁻¹' S) ≤
      stdGaussian E (A ∩ (fun x => ‖x‖) ⁻¹' S) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  rw [← stdGaussian_map_sphereDirection e]
  exact map_sphereDirection_mul_le_measure_inter_norm hr hAm hA hS hSr
    (HasLaw.id.indepFun_sphereDirection_norm_stdGaussian e)

/-- **Upper bound on an inner shell for a Gaussian vector.** If `A` is closed under multiplication
by scalars `t ≥ 1`, the Gaussian measure of `A` in a shell of nonzero vectors of norm at most `r`
is at most the uniform measure of its section at radius `r` times the measure of the shell. -/
theorem stdGaussian_inter_norm_le (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ioc 0 r) :
    stdGaussian E (A ∩ (fun x => ‖x‖) ⁻¹' S) ≤
      uniformSphereMeasure E {u | r • (u : E) ∈ A} * stdGaussian E ((fun x => ‖x‖) ⁻¹' S) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  rw [← stdGaussian_map_sphereDirection e]
  exact measure_inter_norm_le_map_sphereDirection_mul hAm hA hS hSr
    (HasLaw.id.indepFun_sphereDirection_norm_stdGaussian e)

end StdGaussian

end ProbabilityTheory

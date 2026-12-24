/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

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

* `ProbabilityTheory.map_sphereDirection_mul_le_of_smul_mem` and
  `ProbabilityTheory.measure_inter_norm_le_of_mem_of_smul_mem`: the two bounds for a set of
  directions and a set of vectors that are related on the shell.
* `ProbabilityTheory.map_sphereDirection_mul_le_measure_inter_norm`: the lower bound on an outer
  shell.
* `ProbabilityTheory.measure_inter_norm_le_map_sphereDirection_mul`: the upper bound on an inner
  shell.
* `ProbabilityTheory.uniformSphereMeasure_mul_stdGaussian_le` and
  `ProbabilityTheory.stdGaussian_inter_norm_le`: the two bounds for the standard Gaussian
  measure, whose direction is uniform on the sphere.
* `ProbabilityTheory.uniformSphereMeasure_mul_volume_le` and
  `ProbabilityTheory.volume_inter_norm_le`: the two bounds for Lebesgue measure.
* `ProbabilityTheory.volume_norm_preimage_Icc`: the volume of a shell.
* `ProbabilityTheory.ofReal_mul_volume_closedBall_le_volume_shell`: the shell between the radii
  `1 - δ` and `1` has at least the fraction `δ` of the volume of the unit ball.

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

/-- **Lower bound on a shell.** Let the direction and the norm be independent under `μ`. If
`s • u ∈ A` for all directions `u ∈ T` and all radii `s ∈ S`, then the probability of `T` times that
of the shell is at most the measure of `A` in the shell. -/
theorem map_sphereDirection_mul_le_of_smul_mem {T : Set (sphere (0 : E) 1)} (hT : MeasurableSet T)
    (hS : MeasurableSet S) (h : ∀ u ∈ T, ∀ s ∈ S, s • (u : E) ∈ A)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ.map (sphereDirection e) T * μ ((fun x => ‖x‖) ⁻¹' S) ≤ μ (A ∩ (fun x => ‖x‖) ⁻¹' S) := by
  rw [Measure.map_apply (measurable_sphereDirection e) hT,
    ← hind.measure_inter_preimage_eq_mul _ _ hT hS]
  refine measure_mono fun x hx => ⟨?_, hx.2⟩
  have h1 := h _ hx.1 _ hx.2
  rwa [norm_smul_sphereDirection] at h1

/-- **Upper bound on a shell.** Let the direction and the norm be independent under `μ`. If
`s • u ∈ A` for a radius `s ∈ S` implies that the direction `u` is in `T`, then the measure of `A`
in the shell is at most the probability of `T` times that of the shell. -/
theorem measure_inter_norm_le_of_mem_of_smul_mem {T : Set (sphere (0 : E) 1)}
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (h : ∀ u : sphere (0 : E) 1, ∀ s ∈ S, s • (u : E) ∈ A → u ∈ T)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ (A ∩ (fun x => ‖x‖) ⁻¹' S) ≤ μ.map (sphereDirection e) T * μ ((fun x => ‖x‖) ⁻¹' S) := by
  rw [Measure.map_apply (measurable_sphereDirection e) hT,
    ← hind.measure_inter_preimage_eq_mul _ _ hT hS]
  refine measure_mono fun x hx => ⟨h _ _ hx.2 ?_, hx.2⟩
  rw [norm_smul_sphereDirection]
  exact hx.1

/-- **Lower bound on an outer shell.** If the direction and the norm are independent under `μ` and
`A` is closed under multiplication by scalars `t ≥ 1`, then on a shell of vectors of norm at least
`r` the set `A` has at least the proportion of its radial section at radius `r`. -/
theorem map_sphereDirection_mul_le_measure_inter_norm (hr : 0 < r) (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ici r)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ.map (sphereDirection e) {u | r • (u : E) ∈ A} * μ ((fun x => ‖x‖) ⁻¹' S) ≤
      μ (A ∩ (fun x => ‖x‖) ⁻¹' S) :=
  map_sphereDirection_mul_le_of_smul_mem ((measurable_subtypeVal.const_smul r) hAm) hS
    (fun u hu s hs => by
      have h := hA _ hu (s / r) ((one_le_div hr).2 (hSr hs))
      rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at h) hind

/-- **Upper bound on an inner shell.** If the direction and the norm are independent under `μ` and
`A` is closed under multiplication by scalars `t ≥ 1`, then on a shell of nonzero vectors of norm
at most `r` the set `A` has at most the proportion of its radial section at radius `r`. -/
theorem measure_inter_norm_le_map_sphereDirection_mul (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, ∀ t : ℝ, 1 ≤ t → t • x ∈ A) (hS : MeasurableSet S) (hSr : S ⊆ Ioc 0 r)
    (hind : IndepFun (sphereDirection e) (fun x : E => ‖x‖) μ) :
    μ (A ∩ (fun x => ‖x‖) ⁻¹' S) ≤
      μ.map (sphereDirection e) {u | r • (u : E) ∈ A} * μ ((fun x => ‖x‖) ⁻¹' S) :=
  measure_inter_norm_le_of_mem_of_smul_mem ((measurable_subtypeVal.const_smul r) hAm) hS
    (fun u s hs hu => by
      obtain ⟨hs0, hsr⟩ := hSr hs
      have h := hA _ hu (r / s) ((one_le_div hs0).2 hsr)
      rwa [smul_smul, div_mul_cancel₀ _ hs0.ne'] at h) hind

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

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : Set E} {T : Set (sphere (0 : E) 1)} {S : Set ℝ}

/-- For Lebesgue measure on a centered ball, the direction and the norm are independent. -/
private theorem indepFun_sphereDirection_norm_uniformBallMeasure {R : ℝ} (hR : 0 < R)
    (e : sphere (0 : E) 1) :
    IndepFun (sphereDirection e) (fun x : E => ‖x‖) (uniformBallMeasure (0 : E) R) := by
  have h := (HasLaw.id (μ := uniformBallMeasure (0 : E)
    R)).indepFun_sphereDirection_norm_uniformBallMeasure hR e
  have h1 := h.comp measurable_id (measurable_id.mul_const R)
  simpa only [id_eq, sub_zero, Function.comp_def, div_mul_cancel₀ _ hR.ne'] using h1

/-- The volume of a part of a ball in terms of the uniform law on the ball. -/
private theorem volume_eq_mul_uniformBallMeasure {R : ℝ} (hR : 0 < R) {B : Set E}
    (hB : B ⊆ ball 0 R) : volume B = volume (ball (0 : E) R) * uniformBallMeasure (0 : E) R B := by
  rw [uniformBallMeasure_apply hR.ne', inter_eq_right.2 hB,
    ENNReal.mul_div_cancel (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne]

variable [Nontrivial E]

/-- **Lower bound for the volume of a set in a shell.** If `s • u ∈ A` for all directions `u ∈ T`
and all radii `s` in the bounded set `S`, then the uniform measure of `T` times the volume of the
shell is at most the volume of `A` in the shell. -/
theorem uniformSphereMeasure_mul_volume_le {R : ℝ} (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hSR : S ⊆ Iio R) (h : ∀ u ∈ T, ∀ s ∈ S, s • (u : E) ∈ A) :
    uniformSphereMeasure E T * volume ((fun x : E => ‖x‖) ⁻¹' S) ≤
      volume (A ∩ (fun x => ‖x‖) ⁻¹' S) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hsub : (fun x : E => ‖x‖) ⁻¹' S ⊆ ball 0 (max R 1) := fun x hx =>
    mem_ball_zero_iff.2 (lt_max_of_lt_left (hSR hx))
  have h1 := map_sphereDirection_mul_le_of_smul_mem hT hS h
    (indepFun_sphereDirection_norm_uniformBallMeasure hR e)
  have h2 := map_sphereDirection_uniformBallMeasure e 0 hR
  simp only [sub_zero] at h2
  rw [h2] at h1
  rw [volume_eq_mul_uniformBallMeasure hR hsub,
    volume_eq_mul_uniformBallMeasure hR (inter_subset_right.trans hsub), mul_left_comm]
  gcongr

/-- **Upper bound for the volume of a set in a shell.** If `s • u ∈ A` for a radius `s` in the
bounded set `S` implies that the direction `u` is in `T`, then the volume of `A` in the shell is at
most the uniform measure of `T` times the volume of the shell. -/
theorem volume_inter_norm_le {R : ℝ} (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hSR : S ⊆ Iio R) (h : ∀ u : sphere (0 : E) 1, ∀ s ∈ S, s • (u : E) ∈ A → u ∈ T) :
    volume (A ∩ (fun x => ‖x‖) ⁻¹' S) ≤
      uniformSphereMeasure E T * volume ((fun x : E => ‖x‖) ⁻¹' S) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hsub : (fun x : E => ‖x‖) ⁻¹' S ⊆ ball 0 (max R 1) := fun x hx =>
    mem_ball_zero_iff.2 (lt_max_of_lt_left (hSR hx))
  have h1 := measure_inter_norm_le_of_mem_of_smul_mem hT hS h
    (indepFun_sphereDirection_norm_uniformBallMeasure hR e)
  have h2 := map_sphereDirection_uniformBallMeasure e 0 hR
  simp only [sub_zero] at h2
  rw [h2] at h1
  rw [volume_eq_mul_uniformBallMeasure hR hsub,
    volume_eq_mul_uniformBallMeasure hR (inter_subset_right.trans hsub), mul_left_comm]
  gcongr

/-- The volume of a shell in terms of the volume of the unit ball. -/
theorem volume_norm_preimage_Icc {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume ((fun x : E => ‖x‖) ⁻¹' Icc r R) =
      ENNReal.ofReal (R ^ Module.finrank ℝ E - r ^ Module.finrank ℝ E) *
        volume (ball (0 : E) 1) := by
  have h : (fun x : E => ‖x‖) ⁻¹' Icc r R = closedBall 0 R \ ball 0 r := by
    ext x
    simp [and_comm]
  rw [h, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR))
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall _ _ (hr.trans hrR), Measure.addHaar_ball _ _ hr,
    ENNReal.ofReal_sub _ (by positivity), ENNReal.sub_mul fun _ _ => measure_ball_lt_top.ne]

/-- The volume of the shell between the radii `1 - δ` and `1` is at least the fraction `δ` of the
volume of the unit ball. -/
theorem ofReal_mul_volume_closedBall_le_volume_shell {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal δ * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1) ≤
      volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) := by
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  rw [volume_norm_preimage_Icc le_rfl zero_le_one,
    volume_norm_preimage_Icc (sub_nonneg.2 hδ1) (sub_le_self 1 hδ), ← mul_assoc,
    ← ENNReal.ofReal_mul hδ, zero_pow hd]
  gcongr
  have h1 : (1 - δ) ^ Module.finrank ℝ E ≤ 1 - δ :=
    pow_le_of_le_one (sub_nonneg.2 hδ1) (sub_le_self 1 hδ) hd
  rw [one_pow]
  linarith only [h1]

end Volume

end ProbabilityTheory

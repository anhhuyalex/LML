/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RadialShell
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The Gardner volume of the spherical perceptron

Let `g k`, for `k` in an index type `ι`, be vectors of a finite-dimensional real inner product
space `E`, and let `τ k` be real thresholds. The Gardner volume is the proportion of the unit
sphere of `E` on which all the constraints `τ k ≤ ⟪g k, u⟫` hold. For `E = ℝ^N`, writing
`σ = √N u`, it is the proportion of the sphere of radius `√N` on which `τ k ≤ ⟪g k, σ⟫ / √N`.

The volume is also the probability that a standard Gaussian vector `x` satisfies the constraints
`τ k * ‖x‖ ≤ ⟪g k, x⟫`. For nonnegative thresholds the constraints become easier when the radius of
the sphere increases, and this compares the volume with the Gaussian probability of the
constraints with thresholds that do not depend on `‖x‖`, on shells of the space.

The volume can be zero, so its logarithm must be used with care: in Lean `Real.log 0 = 0`.

## Main declarations

* `SpinGlasses.gardnerVolume`: the Gardner volume.
* `SpinGlasses.gardnerVolume_eq_stdGaussian`: the volume as a Gaussian probability.
* `SpinGlasses.gardnerVolume_anti`, `SpinGlasses.gardnerVolume_le_comp`: the volume decreases when
  the thresholds increase and when constraints are added.
* `SpinGlasses.gardnerVolume_eq_zero_of_eq_neg`: two opposite patterns can make it zero.
* `SpinGlasses.gardnerVolume_div_le_gardnerVolume_div`: monotonicity in the radius of the sphere.
* `SpinGlasses.gardnerVolume_div_mul_le`, `SpinGlasses.stdGaussian_real_inter_norm_le`: the
  comparison with a Gaussian confinement on an outer and on an inner shell.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, (1.5).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι κ : Type*}

/-- **The Gardner volume** (Shcherbina and Tirozzi, (1.5)): the proportion of the unit sphere of
`E` on which `τ k ≤ ⟪g k, u⟫` for all `k`. -/
noncomputable def gardnerVolume (τ : ι → ℝ) (g : ι → E) : ℝ :=
  (uniformSphereMeasure E).real {u | ∀ k, τ k ≤ ⟪g k, (u : E)⟫}

/-- The defining formula of the Gardner volume, for rewriting. -/
theorem gardnerVolume_def (τ : ι → ℝ) (g : ι → E) :
    gardnerVolume τ g = (uniformSphereMeasure E).real {u | ∀ k, τ k ≤ ⟪g k, (u : E)⟫} := rfl

theorem gardnerVolume_nonneg (τ : ι → ℝ) (g : ι → E) : 0 ≤ gardnerVolume τ g :=
  measureReal_nonneg

omit [FiniteDimensional ℝ E] in
/-- The set of the vectors that satisfy the constraints is measurable. -/
theorem measurableSet_forall_le_inner [Countable ι] (τ : ι → ℝ) (g : ι → E) :
    MeasurableSet {x : E | ∀ k, τ k ≤ ⟪g k, x⟫} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)

/-- The Gardner volume is a measurable function of the patterns. -/
theorem measurable_gardnerVolume [Countable ι] (τ : ι → ℝ) :
    Measurable fun g : ι → E => gardnerVolume τ g := by
  have hm : MeasurableSet {p : (ι → E) × sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪p.1 k, (p.2 : E)⟫} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := uniformSphereMeasure E) hm).ennreal_toReal

/-- The Gardner volume decreases when the thresholds increase. -/
theorem gardnerVolume_anti (g : ι → E) : Antitone fun τ : ι → ℝ => gardnerVolume τ g :=
  fun _ _ h => measureReal_mono fun _ hu k => (h k).trans (hu k)

/-- The Gardner volume of a subfamily of the constraints is at least that of all of them. -/
theorem gardnerVolume_le_comp (τ : ι → ℝ) (g : ι → E) (f : κ → ι) :
    gardnerVolume τ g ≤ gardnerVolume (τ ∘ f) (g ∘ f) :=
  measureReal_mono fun _ hu k => hu (f k)

/-- **The Gardner volume can be zero.** If two patterns are opposite and the sum of their
thresholds is positive, no point satisfies both constraints. -/
theorem gardnerVolume_eq_zero_of_eq_neg {τ : ι → ℝ} {g : ι → E} {j k : ι} (hg : g j = -g k)
    (hτ : 0 < τ j + τ k) : gardnerVolume τ g = 0 := by
  have h : {u : sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪g k, (u : E)⟫} = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    have h1 := hu j
    rw [hg, inner_neg_left] at h1
    linarith only [h1, hu k, hτ]
  rw [gardnerVolume_def, h, measureReal_empty]

/-- **Monotonicity in the radius** (Talagrand, Section 8.4). For nonnegative thresholds, the
proportion of the sphere of radius `r` that satisfies the constraints increases with `r`. -/
theorem gardnerVolume_div_le_gardnerVolume_div {τ : ι → ℝ} (hτ : 0 ≤ τ) (g : ι → E) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) :
    gardnerVolume (fun k => τ k / r) g ≤ gardnerVolume (fun k => τ k / s) g :=
  gardnerVolume_anti g fun k => div_le_div_of_nonneg_left (hτ k) hr hrs

/-- The Gardner volume with thresholds divided by `r` is the uniform measure of the radial section
at radius `r` of the set of the vectors that satisfy the constraints. -/
theorem gardnerVolume_div_eq (τ : ι → ℝ) (g : ι → E) {r : ℝ} (hr : 0 < r) :
    gardnerVolume (fun k => τ k / r) g =
      (uniformSphereMeasure E).real {u | r • (u : E) ∈ {x : E | ∀ k, τ k ≤ ⟪g k, x⟫}} := by
  simp only [gardnerVolume_def, div_le_iff₀' hr, mem_ofPred_eq, inner_smul_right]

section Nontrivial

variable [Nontrivial E]

theorem gardnerVolume_le_one (τ : ι → ℝ) (g : ι → E) : gardnerVolume τ g ≤ 1 :=
  measureReal_le_one

variable [Countable ι]

/-- **The Gardner volume as a Gaussian probability.** It is the probability that a standard
Gaussian vector `x` satisfies `τ k * ‖x‖ ≤ ⟪g k, x⟫` for all `k`. -/
theorem gardnerVolume_eq_stdGaussian (τ : ι → ℝ) (g : ι → E) :
    gardnerVolume τ g = (stdGaussian E).real {x | ∀ k, τ k * ‖x‖ ≤ ⟪g k, x⟫} := by
  have hm : MeasurableSet {x : E | ∀ k, τ k * ‖x‖ ≤ ⟪g k, x⟫} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) (by fun_prop)
  rw [measureReal_def, stdGaussian_eq_uniformSphereMeasure_of_smul_mem hm fun x hx c hc k => ?_,
    gardnerVolume_def, measureReal_def]
  · simp
  · rw [norm_smul, Real.norm_of_nonneg hc.le, inner_smul_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx k) hc.le

/-- **Comparison on an outer shell** (Talagrand, (8.97)-(8.98)). For nonnegative thresholds, the
proportion of the sphere of radius `r` that satisfies the constraints, times the Gaussian measure
of a shell of vectors of norm at least `r`, is at most the Gaussian measure of the points of the
shell that satisfy the constraints. -/
theorem gardnerVolume_div_mul_le {τ : ι → ℝ} (hτ : 0 ≤ τ) (g : ι → E) {r : ℝ} (hr : 0 < r)
    {S : Set ℝ} (hS : MeasurableSet S) (hSr : S ⊆ Ici r) :
    gardnerVolume (fun k => τ k / r) g * (stdGaussian E).real {x | ‖x‖ ∈ S} ≤
      (stdGaussian E).real {x | (∀ k, τ k ≤ ⟪g k, x⟫) ∧ ‖x‖ ∈ S} := by
  have h := uniformSphereMeasure_mul_stdGaussian_le hr (measurableSet_forall_le_inner τ g)
    (fun x hx t ht k => ?_) hS hSr
  · have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    rw [ENNReal.toReal_mul] at h'
    rw [gardnerVolume_div_eq τ g hr]
    exact h'
  · rw [inner_smul_right]
    exact (hx k).trans (le_mul_of_one_le_left ((hτ k).trans (hx k)) ht)

/-- **Comparison on an inner shell** (Talagrand, (8.103)-(8.104)). For nonnegative thresholds, the
Gaussian measure of the points of a shell of nonzero vectors of norm at most `r` that satisfy the
constraints is at most the proportion of the sphere of radius `r` that satisfies them, times the
measure of the shell. -/
theorem stdGaussian_real_inter_norm_le {τ : ι → ℝ} (hτ : 0 ≤ τ) (g : ι → E) {r : ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (hSr : S ⊆ Ioc 0 r) :
    (stdGaussian E).real {x | (∀ k, τ k ≤ ⟪g k, x⟫) ∧ ‖x‖ ∈ S} ≤
      gardnerVolume (fun k => τ k / r) g * (stdGaussian E).real {x | ‖x‖ ∈ S} := by
  rcases le_or_gt r 0 with hr | hr
  · have hS0 : S = ∅ := subset_empty_iff.1 (hSr.trans_eq (Ioc_eq_empty hr.not_gt))
    simp [hS0]
  have h := stdGaussian_inter_norm_le (measurableSet_forall_le_inner τ g)
    (fun x hx t ht k => ?_) hS hSr
  · have h' := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul] at h'
    rw [gardnerVolume_div_eq τ g hr]
    exact h'
  · rw [inner_smul_right]
    exact (hx k).trans (le_mul_of_one_le_left ((hτ k).trans (hx k)) ht)

end Nontrivial

end SpinGlasses

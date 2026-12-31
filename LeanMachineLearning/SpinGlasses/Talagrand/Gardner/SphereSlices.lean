/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import LeanMachineLearning.ForMathlib.Probability.RadialShell

/-!
# The Gardner volume at a fixed overlap, and volumes in balls

Let `e` be a unit vector of a Euclidean space `E`. This file compares the uniform measure of the
points `u` of the unit sphere that satisfy the constraints `c k ≤ ⟪g k, u⟫` and have an overlap
`⟪e, u⟫` in a set `I` with an integral over `x ∈ I` of the volumes of convex sets in `eᗮ`. These
sets are given by the constraints `c k - x ⟪g k, e⟫ ≤ ⟪g k, y⟫` and by `‖y‖² ≤ 1 - x²`.

The comparison goes through a shell `1 - δ ≤ ‖z‖ ≤ 1` of `E`. It changes the thresholds by `δ |c k|`
and the overlap by `δ`. No sign of the thresholds is assumed, and there is no error term.

## Main results

* `SpinGlasses.volume_constraints_shell_eq_lintegral`: the volume in a shell as an integral of the
  volumes of the slices.
* `SpinGlasses.uniformSphereMeasure_overlap_mul_volume_le`: the upper bound for the sphere.
* `SpinGlasses.lintegral_volume_overlap_le`: the lower bound for the sphere.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Countable ι]

/-- **Constraints in a shell, by slices.** The volume of the points of the shell `r ≤ ‖z‖ ≤ R` that
satisfy the constraints and have an overlap in `J` with the unit vector `e`, as an integral over the
overlap. -/
theorem volume_constraints_shell_eq_lintegral {e : E} (he : ‖e‖ = 1) (c : ι → ℝ) (g : ι → E)
    {J : Set ℝ} (hJ : MeasurableSet J) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    volume ({z : E | (∀ k, c k ≤ ⟪g k, z⟫) ∧ ⟪e, z⟫ ∈ J} ∩ (fun z => ‖z‖) ⁻¹' Icc r R) =
      ∫⁻ x in J, volume {y : (ℝ ∙ e)ᗮ | (∀ k, c k - x * ⟪g k, e⟫ ≤ ⟪g k, (y : E)⟫) ∧
        r ^ 2 - x ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ R ^ 2 - x ^ 2} := by
  have hm : MeasurableSet {z : E | (∀ k, c k ≤ ⟪g k, z⟫) ∧ ⟪e, z⟫ ∈ J} :=
    (measurableSet_forall_le_inner c g).inter ((by fun_prop : Measurable fun z : E => ⟪e, z⟫) hJ)
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
    (hm.inter (measurable_norm measurableSet_Icc)).nullMeasurableSet, ← lintegral_indicator hJ]
  simp only [add_comm _ (_ • e)]
  refine lintegral_congr fun x => ?_
  have hin (y : (ℝ ∙ e)ᗮ) : ⟪e, x • e + (y : E)⟫ = x := by
    simp [inner_add_right, real_inner_smul_right, he,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property]
  have hno (y : (ℝ ∙ e)ᗮ) : ‖x • e + (y : E)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
    simp [norm_add_sq_real, real_inner_smul_left, norm_smul, he,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property]
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Icc, hin, hx, and_true,
      ← pow_le_pow_iff_left₀ hr (norm_nonneg _) two_ne_zero,
      ← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero, hno, inner_add_right,
      real_inner_smul_right, sub_le_iff_le_add', le_sub_iff_add_le']
  · rw [indicator_of_notMem hx]
    refine measure_mono_null (fun y hy => hx ?_) measure_empty
    rw [← hin y]
    exact hy.1.2

/-- The radii of the shell move an overlap by at most `δ`. -/
private theorem abs_mul_sub_self_le {δ s x : ℝ} (hs : s ∈ Icc (1 - δ) 1) (hx : |x| ≤ 1) :
    |s * x - x| ≤ δ := by
  have h : s * x - x = -((1 - s) * x) := by ring
  rw [h, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
  exact (mul_le_of_le_one_right (sub_nonneg.2 hs.2) hx).trans (by linarith only [hs.1])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_inner_sphere_le_one {e : E} (he : ‖e‖ = 1) (u : sphere (0 : E) 1) :
    |⟪e, (u : E)⟫| ≤ 1 := by
  simpa [he] using abs_real_inner_le_norm e (u : E)

omit [FiniteDimensional ℝ E] in
/-- The constraints and the overlap on the sphere are a measurable condition. -/
private theorem measurableSet_sphere_overlap (e : E) (c : ι → ℝ) (g : ι → E)
    {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet {u : sphere (0 : E) 1 | (∀ k, c k ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I} :=
  (measurable_subtypeVal (measurableSet_forall_le_inner c g)).inter
    ((by fun_prop : Measurable fun u : sphere (0 : E) 1 => ⟪e, (u : E)⟫) hI)

variable [Nontrivial E]

/-- **Upper bound for the Gardner volume at overlaps in `I`.** The set `J` contains all points at
distance at most `δ` from `I`, and the thresholds are lowered by `δ |c k|`. -/
theorem uniformSphereMeasure_overlap_mul_volume_le {e : E} (he : ‖e‖ = 1) (c : ι → ℝ) (g : ι → E)
    {δ : ℝ} (hδ : δ ≤ 1) {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hIJ : ∀ x ∈ I, ∀ y, |y - x| ≤ δ → y ∈ J) :
    uniformSphereMeasure E {u | (∀ k, c k ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I} *
        volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) ≤
      ∫⁻ x in J, volume {y : (ℝ ∙ e)ᗮ | (∀ k, c k - δ * |c k| - x * ⟪g k, e⟫ ≤ ⟪g k, (y : E)⟫) ∧
        (1 - δ) ^ 2 - x ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 1 ^ 2 - x ^ 2} := by
  rw [← volume_constraints_shell_eq_lintegral he (fun k => c k - δ * |c k|) g hJ
    (sub_nonneg.2 hδ) zero_le_one]
  refine uniformSphereMeasure_mul_volume_le (R := 2) (measurableSet_sphere_overlap e c g hI)
    measurableSet_Icc (fun s hs => hs.2.trans_lt one_lt_two) fun u hu s hs => ⟨fun k => ?_, ?_⟩
  · have hs0 := (sub_nonneg.2 hδ).trans hs.1
    rw [real_inner_smul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.1 k) hs0)
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (c k)) (sub_nonneg.2 hs.2)
    have h2 := mul_le_mul_of_nonneg_right (sub_le_comm.1 hs.1) (abs_nonneg (c k))
    linarith only [h1, h2]
  · rw [real_inner_smul_right]
    exact hIJ _ hu.2 _ (abs_mul_sub_self_le hs (abs_inner_sphere_le_one he u))

/-- **Lower bound for the Gardner volume at overlaps in `I`.** The set `I` contains all points at
distance at most `δ` from `J`, and the thresholds are raised by `δ |c k|`. -/
theorem lintegral_volume_overlap_le {e : E} (he : ‖e‖ = 1) (c : ι → ℝ) (g : ι → E)
    {δ : ℝ} (hδ : δ < 1) {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hJI : ∀ x ∈ J, ∀ y, |y - x| ≤ δ → y ∈ I) :
    ∫⁻ x in J, volume {y : (ℝ ∙ e)ᗮ | (∀ k, c k + δ * |c k| - x * ⟪g k, e⟫ ≤ ⟪g k, (y : E)⟫) ∧
        (1 - δ) ^ 2 - x ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ 1 ^ 2 - x ^ 2} ≤
      uniformSphereMeasure E {u | (∀ k, c k ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I} *
        volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) := by
  rw [← volume_constraints_shell_eq_lintegral he (fun k => c k + δ * |c k|) g hJ
    (sub_nonneg.2 hδ.le) zero_le_one]
  refine volume_inter_norm_le (R := 2) (measurableSet_sphere_overlap e c g hI)
    measurableSet_Icc (fun s hs => hs.2.trans_lt one_lt_two) fun u s hs hu => ⟨fun k => ?_, ?_⟩
  · have hs0 := (sub_pos.2 hδ).trans_le hs.1
    have h := hu.1 k
    rw [real_inner_smul_right] at h
    refine le_of_mul_le_mul_left (le_trans ?_ h) hs0
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (c k)) (sub_nonneg.2 hs.2)
    have h2 := mul_le_mul_of_nonneg_right (sub_le_comm.1 hs.1) (abs_nonneg (c k))
    linarith only [h1, h2]
  · have h := hu.2
    rw [real_inner_smul_right] at h
    refine hJI _ h _ ?_
    rw [abs_sub_comm]
    exact abs_mul_sub_self_le hs (abs_inner_sphere_le_one he u)

end SpinGlasses

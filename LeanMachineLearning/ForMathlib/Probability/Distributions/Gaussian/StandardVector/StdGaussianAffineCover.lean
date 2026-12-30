/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian measure of a set that is covered by affine copies of another set

Let `T x = (1 - l) x + l w` with `0 ≤ l < 1`, an affine map that moves every point towards `w`. If
`T` maps the set `D` into the set `H`, then the standard Gaussian measure of `H` is at least
`(1 - l) ^ n exp (-l ‖w‖² / 2)` times that of `D`: the first factor is the Jacobian, and by
convexity `‖T x‖² ≤ ‖x‖² + l ‖w‖²`. If `D` is covered by the preimages of `H` under finitely many
such maps, the bound loses the number of maps as a further factor.

## Main results

* `ProbabilityTheory.mul_stdGaussian_real_le_of_affine`: one affine map.
* `ProbabilityTheory.mul_stdGaussian_real_le_card_mul_of_affine_cover`: finitely many affine maps.
-/

public section

open MeasureTheory Module

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Convexity of the squared norm along the segment from `x` to `w`. -/
private theorem norm_sq_segment_le {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (x w : E) :
    ‖(1 - l) • x + l • w‖ ^ 2 ≤ ‖x‖ ^ 2 + l * ‖w‖ ^ 2 := by
  have h1 : ‖(1 - l) • x + l • w‖ ≤ (1 - l) * ‖x‖ + l * ‖w‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hl1), Real.norm_of_nonneg hl]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ l * (1 - l) * (‖x‖ - ‖w‖) ^ 2 :=
    mul_nonneg (mul_nonneg hl (sub_nonneg.2 hl1)) (sq_nonneg _)
  have h4 : 0 ≤ l * ‖x‖ ^ 2 := by positivity
  linarith only [h2, h3, h4]

/-- **The Gaussian measure of an affine copy.** If `x ↦ (1 - l) x + l w` with `0 ≤ l < 1` maps `D`
into `H`, then `(1 - l) ^ n exp (-l ‖w‖² / 2) γ(D) ≤ γ(H)`. -/
theorem mul_stdGaussian_real_le_of_affine {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) (w : E) {D H : Set E}
    (hD : MeasurableSet D) (hH : MeasurableSet H) (h : ∀ x ∈ D, (1 - l) • x + l • w ∈ H) :
    (1 - l) ^ finrank ℝ E * Real.exp (-(l * ‖w‖ ^ 2 / 2)) * (stdGaussian E).real D ≤
      (stdGaussian E).real H := by
  have h1l : 0 < 1 - l := sub_pos.2 hl1
  set f : E → ℝ := fun x => Real.exp (-(‖x‖ ^ 2 / 2)) with hf
  have hfi : Integrable f volume := integrable_exp_neg_half_sq_norm
  have hreal {B : Set E} (hB : MeasurableSet B) :
      (stdGaussian E).real B = (∫ x, f x)⁻¹ * ∫ x, B.indicator f x := by
    rw [stdGaussian_eq_tilted_volume, ← integral_indicator_one hB, integral_tilted,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, Pi.one_apply, hf]
      ring
    · simp [Set.indicator_of_notMem hx]
  have hchange : ∫ x, H.indicator f ((1 - l) • x + l • w) =
      ((1 - l) ^ finrank ℝ E)⁻¹ * ∫ x, H.indicator f x := by
    have h1 := Measure.integral_comp_smul (volume : Measure E)
      (fun x => H.indicator f (x + l • w)) (1 - l)
    rw [integral_add_right_eq_self (μ := (volume : Measure E)) (H.indicator f) (l • w),
      abs_of_pos (inv_pos.2 (pow_pos h1l _)), smul_eq_mul] at h1
    exact h1
  have hle : Real.exp (-(l * ‖w‖ ^ 2 / 2)) * ∫ x, D.indicator f x ≤
      ∫ x, H.indicator f ((1 - l) • x + l • w) := by
    rw [← integral_const_mul]
    refine integral_mono ((hfi.indicator hD).const_mul _)
      (((hfi.indicator hH).comp_add_right (l • w)).comp_smul h1l.ne') fun x => ?_
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (h x hx), hf, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [norm_sq_segment_le hl hl1.le x w]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
      exact Set.indicator_nonneg (fun y _ => (Real.exp_pos _).le) _
  rw [hchange, ← div_eq_inv_mul, le_div_iff₀ (pow_pos h1l _)] at hle
  rw [hreal hD, hreal hH]
  have hc : 0 ≤ (∫ x, f x)⁻¹ := inv_nonneg.2 (integral_nonneg fun x => (Real.exp_pos _).le)
  have h2 := mul_le_mul_of_nonneg_left hle hc
  linarith only [h2]

/-- **A set covered by few affine copies of another set.** Let `0 ≤ l < 1` and `‖w j‖² ≤ W` for all
`j` in a finite set `J`. If every point `x` of `D` is moved into `H` by one of the maps
`x ↦ (1 - l) x + l w j`, then `(1 - l) ^ n exp (-l W / 2) γ(D) ≤ card J * γ(H)`. The images under
different maps may overlap. -/
theorem mul_stdGaussian_real_le_card_mul_of_affine_cover {κ : Type*} {l W : ℝ} (hl : 0 ≤ l)
    (hl1 : l < 1) (J : Finset κ) {w : κ → E} (hw : ∀ j ∈ J, ‖w j‖ ^ 2 ≤ W) {D H : Set E}
    (hD : MeasurableSet D) (hH : MeasurableSet H)
    (h : ∀ x ∈ D, ∃ j ∈ J, (1 - l) • x + l • w j ∈ H) :
    (1 - l) ^ finrank ℝ E * Real.exp (-(l * W / 2)) * (stdGaussian E).real D ≤
      J.card * (stdGaussian E).real H := by
  have h1l : 0 < 1 - l := sub_pos.2 hl1
  set D' : κ → Set E := fun j => D ∩ (fun x => (1 - l) • x + l • w j) ⁻¹' H with hD'
  have hm (j : κ) : MeasurableSet (D' j) :=
    hD.inter ((by fun_prop : Measurable fun x : E => (1 - l) • x + l • w j) hH)
  have hcov : (stdGaussian E).real D ≤ ∑ j ∈ J, (stdGaussian E).real (D' j) := by
    refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le J D')
    obtain ⟨j, hj, hx'⟩ := h x hx
    exact Set.mem_biUnion hj ⟨hx, hx'⟩
  refine (mul_le_mul_of_nonneg_left hcov (by positivity)).trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  refine le_trans ?_ (mul_stdGaussian_real_le_of_affine hl hl1 (w j) (hm j) hH fun x hx => hx.2)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity)) measureReal_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hw j hj) hl
  linarith only [h2]

end ProbabilityTheory

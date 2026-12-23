/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence

/-!
# Weighted sums of point masses, and truncation

This file has two tools for families of points `x k` whose measures `c ∑ k, δ_{x k}` converge. The
first is a set of formulas for integrals and images of `c ∑ k, δ_{x k}`. The factor `c` is a
nonnegative real number, so the measure is always finite. The second is the truncation
`t ↦ max (-L) (min L t)` of a finite measure on `ℝ` with a second moment. As `L → ∞`, the truncated
measures converge with quadratic growth, and the mean squared error of the truncation tends to zero.

## Main results

* `MeasureTheory.integral_smul_sum_dirac`, `MeasureTheory.map_smul_sum_dirac`: the formulas.
* `MeasureTheory.tendstoWithGrowth_map_truncation`,
  `MeasureTheory.tendsto_integral_sq_sub_truncation`: the truncation.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace MeasureTheory

/-! ### Weighted sums of point masses -/

variable {κ X Y : Type*} [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]

/-- The integral with respect to `c ∑ k, δ_{x k}`. -/
theorem integral_smul_sum_dirac [MeasurableSingletonClass X] (c : ℝ≥0) (x : κ → X) (f : X → ℝ) :
    ∫ t, f t ∂(c • ∑ k, Measure.dirac (x k)) = c * ∑ k, f (x k) := by
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp [NNReal.smul_def]

/-- Every function is integrable with respect to `c ∑ k, δ_{x k}`. -/
theorem integrable_smul_sum_dirac [MeasurableSingletonClass X] (c : ℝ≥0) (x : κ → X) (f : X → ℝ) :
    Integrable f (c • ∑ k, Measure.dirac (x k)) :=
  (integrable_finsetSum_measure.2 fun _ _ => integrable_dirac (by simp)).smul_measure_nnreal

/-- The mass of `c ∑ k, δ_{x k}`. -/
theorem measureReal_univ_smul_sum_dirac (c : ℝ≥0) (x : κ → X) :
    (c • ∑ k, Measure.dirac (x k)).real univ = c * Fintype.card κ := by
  rw [measureReal_nnreal_smul_apply, measureReal_def, FunLike.coe_sum, Finset.sum_apply]
  simp

/-- The image of `c ∑ k, δ_{x k}`. -/
theorem map_smul_sum_dirac (c : ℝ≥0) (x : κ → X) {φ : X → Y} (hφ : Measurable φ) :
    (c • ∑ k, Measure.dirac (x k)).map φ = c • ∑ k, Measure.dirac (φ (x k)) := by
  rw [Measure.map_smul, Measure.map_finset_sum hφ.aemeasurable]
  · simp only [Measure.map_dirac' hφ]
  · exact hφ.aemeasurable

/-! ### One-sided growth -/

/-- The square of the positive part is at most the square. -/
theorem max_zero_sq_le (t : ℝ) : max t 0 ^ 2 ≤ t ^ 2 := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, zero_pow two_ne_zero]
    exact sq_nonneg t
  · rw [max_eq_left ht]

/-- One-sided quadratic growth is weaker than quadratic growth. -/
theorem TendstoWithGrowth.max_sq {ι : Type*} {l : Filter ι} {νs : ι → Measure ℝ} {ν : Measure ℝ}
    (h : TendstoWithGrowth (fun t => t ^ 2) νs l ν) :
    TendstoWithGrowth (fun t => max t 0 ^ 2) νs l ν :=
  h.mono (fun t => sq_nonneg _) (K := 1) fun t => by linarith only [max_zero_sq_le t]

/-- The squared positive part is integrable if the square is. -/
theorem Integrable.max_zero_sq {ν : Measure ℝ} (hν : Integrable (fun t => t ^ 2) ν) :
    Integrable (fun t => max t 0 ^ 2) ν :=
  hν.mono' (by fun_prop) (ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact max_zero_sq_le t)

/-! ### Truncation -/

/-- The truncation to `[-L, L]` is between `-L` and `L`. -/
theorem abs_max_min_le {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : |max (-L) (min L t)| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hL) (min_le_left _ _)⟩

/-- The truncation does not increase the square, and its error is at most the square. -/
theorem max_min_sq_le {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    max (-L) (min L t) ^ 2 ≤ t ^ 2 ∧ (t - max (-L) (min L t)) ^ 2 ≤ t ^ 2 := by
  rcases le_total L t with h | h
  · rw [min_eq_left h, max_eq_right (neg_le_self hL)]
    constructor <;> nlinarith only [h, hL]
  · rw [min_eq_right h]
    rcases le_total (-L) t with h' | h'
    · rw [max_eq_right h', sub_self]
      exact ⟨le_rfl, by rw [zero_pow two_ne_zero]; exact sq_nonneg t⟩
    · rw [max_eq_left h']
      constructor <;> nlinarith only [h', hL]

/-- For a large level the truncation does not change a given point. -/
theorem tendsto_max_min (t : ℝ) : Tendsto (fun L : ℝ => max (-L) (min L t)) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |t|] with L hL
  rw [min_eq_right ((le_abs_self t).trans hL), max_eq_right (neg_le.1 ((neg_le_abs t).trans hL))]

variable {ν : Measure ℝ}

/-- **The truncated measures converge with quadratic growth**, as the level tends to infinity. -/
theorem tendstoWithGrowth_map_truncation [IsFiniteMeasure ν] (hν : Integrable (fun t => t ^ 2) ν) :
    TendstoWithGrowth (fun t => t ^ 2) (fun L : ℝ => ν.map fun t => max (-L) (min L t)) atTop
      ν := by
  have h := tendstoWithGrowth_map (l := (atTop : Filter ℝ)) (w' := fun t : ℝ => t ^ 2)
    (φs := fun L t => max (-L) (min L t)) (φ := fun t => t) (K := 1) hν (fun t => sq_nonneg t)
    (fun L => by fun_prop) continuous_id ?_ tendsto_max_min
  · rwa [Measure.map_id'] at h
  · filter_upwards [eventually_ge_atTop 0] with L hL t
    linarith only [(max_min_sq_le hL t).1]

/-- **The mean squared error of the truncation tends to zero.** -/
theorem tendsto_integral_sq_sub_truncation (hν : Integrable (fun t => t ^ 2) ν) :
    Tendsto (fun L : ℝ => ∫ t, (t - max (-L) (min L t)) ^ 2 ∂ν) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => ∫ t, (t - max (-L) (min L t)) ^ 2 ∂ν) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => t ^ 2)
      (Eventually.of_forall fun L => by fun_prop) ?_ hν (ae_of_all _ fun t => ?_)
    · filter_upwards [eventually_ge_atTop 0] with L hL
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (max_min_sq_le hL t).2
    · simpa using ((tendsto_max_min t).const_sub t).pow 2
  simpa using h

end MeasureTheory

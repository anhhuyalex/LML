/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Expanding maps of the real line

A map `ρ : ℝ → ℝ` with `y - x ≤ ρ y - ρ x` for `x ≤ y` in a set `I` does not contract any part of
`I`, so the image of Lebesgue measure on `I` is at most Lebesgue measure. No derivative and no
continuity is needed. In the adaptive interpolation method this replaces the change of variables
along the flow of a differential equation, whose Jacobian is at least one.

## Main results

* `Real.map_volume_restrict_le_of_sub_le_sub`: `(volume.restrict I).map ρ ≤ volume`.
* `Real.setLIntegral_comp_le_of_sub_le_sub`: `∫⁻ x in I, f (ρ x) ≤ ∫⁻ y in J, f y` if `ρ` maps
  `I` to `J`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Real

variable {ρ : ℝ → ℝ} {I J : Set ℝ}

/-- An expanding map of a set of real numbers is strictly monotone on it. -/
theorem strictMonoOn_of_sub_le_sub (hρ : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → y - x ≤ ρ y - ρ x) :
    StrictMonoOn ρ I :=
  fun x hx y hy h => by linarith [hρ x hx y hy h.le]

/-- **An expanding map does not increase Lebesgue measure**: the image under `ρ` of Lebesgue
measure on `I` is at most Lebesgue measure. -/
theorem map_volume_restrict_le_of_sub_le_sub (hI : MeasurableSet I)
    (hρ : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → y - x ≤ ρ y - ρ x) :
    ((volume : Measure ℝ).restrict I).map ρ ≤ volume := by
  have hanti : AntilipschitzWith 1 (I.domRestrict ρ) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    rcases le_total (x : ℝ) y with h | h
    · rw [abs_sub_comm (x : ℝ), abs_sub_comm (I.domRestrict ρ x), abs_of_nonneg (sub_nonneg.2 h)]
      exact (hρ x x.property y y.property h).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hρ y y.property x x.property h).trans (le_abs_self _)
  have hm : AEMeasurable ρ (volume.restrict I) :=
    aemeasurable_restrict_of_monotoneOn hI (strictMonoOn_of_sub_le_sub hρ).monotoneOn
  refine Measure.le_iff.2 fun s hs => ?_
  have hset : ρ ⁻¹' s ∩ I = Subtype.val '' (I.domRestrict ρ ⁻¹' s) := by
    ext x
    simp [and_comm, domRestrict]
  calc (volume.restrict I).map ρ s = volume (Subtype.val '' (I.domRestrict ρ ⁻¹' s)) := by
        rw [Measure.map_apply_of_aemeasurable hm hs,
          Measure.restrict_apply₀' hI.nullMeasurableSet, hset]
    _ = μH[1] (I.domRestrict ρ ⁻¹' s) := by
        rw [← hausdorffMeasure_real,
          isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_one)]
    _ ≤ volume s := by
        simpa [hausdorffMeasure_real] using hanti.hausdorffMeasure_preimage_le zero_le_one s

/-- **Change of variables for an expanding map.** If `ρ` is expanding on `I` and maps `I` to `J`,
then the integral of `f ∘ ρ` over `I` is at most the integral of `f` over `J`. -/
theorem setLIntegral_comp_le_of_sub_le_sub (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hρ : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → y - x ≤ ρ y - ρ x) (hIJ : MapsTo ρ I J) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x in I, f (ρ x) ≤ ∫⁻ y in J, f y := by
  have hm : AEMeasurable ρ (volume.restrict I) :=
    aemeasurable_restrict_of_monotoneOn hI (strictMonoOn_of_sub_le_sub hρ).monotoneOn
  calc ∫⁻ x in I, f (ρ x) = ∫⁻ x in I, J.indicator f (ρ x) :=
        setLIntegral_congr_fun hI fun x hx => (indicator_of_mem (hIJ hx) f).symm
    _ = ∫⁻ y, J.indicator f y ∂((volume.restrict I).map ρ) :=
        (lintegral_map' (hf.indicator hJ).aemeasurable hm).symm
    _ ≤ ∫⁻ y, J.indicator f y :=
        lintegral_mono' (map_volume_restrict_le_of_sub_le_sub hI hρ) le_rfl
    _ = ∫⁻ y in J, f y := lintegral_indicator hJ f

end Real

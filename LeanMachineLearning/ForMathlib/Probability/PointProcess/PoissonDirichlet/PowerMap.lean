/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Basic

/-!
# Power maps of the `ζ`-Poisson intensity

The map `x ↦ x ^ e` carries the intensity `ζ x ^ (-1 - ζ) dx` on `(0, ∞)` to the intensity
`(ζ / e) y ^ (-1 - ζ / e) dy` (Panchenko, Eq. (2.98)); this is the computation behind Lemma 2.6.
-/

@[expose] public section

open MeasureTheory Set
open TauCeti.Probability (zetaIntensity zetaIntensity_of_nonpos ae_pos_zetaIntensity
  zetaIntensity_Ioi)
open scoped ENNReal

namespace ProbabilityTheory

/-- **Power maps of the `ζ`-Poisson intensity.** -/
theorem zetaIntensity_map_rpow {ζ e : ℝ} (he : 0 < e) :
    (zetaIntensity ζ).map (fun x : ℝ => x ^ e) = zetaIntensity (ζ / e) := by
  rcases le_or_gt ζ 0 with hζ | hζ
  · simp [zetaIntensity_of_nonpos hζ,
      zetaIntensity_of_nonpos (div_nonpos_of_nonpos_of_nonneg hζ he.le)]
  have hm : Measurable fun x : ℝ => x ^ e := measurable_id.pow_const e
  rw [← one_smul ℝ≥0∞ (zetaIntensity (ζ / e))]
  refine eq_smul_zetaIntensity_of_Ioi (div_pos hζ he) ENNReal.one_ne_top
    ((ae_map_iff hm.aemeasurable measurableSet_Ioi).2 ((ae_pos_zetaIntensity ζ).mono
      fun x hx => Real.rpow_pos_of_pos hx e)) fun s hs => ?_
  have hset : (fun x : ℝ => x ^ e) ⁻¹' Ioi s =ᵐ[zetaIntensity ζ] Ioi (s ^ e⁻¹) :=
    Filter.eventuallyEqSet_iff.2 ((ae_pos_zetaIntensity ζ).mono fun x hx =>
      (Real.rpow_inv_lt_iff_of_pos hs.le hx.le he).symm)
  have hexp : (s ^ e⁻¹) ^ (-ζ) = s ^ (-(ζ / e)) := by
    rw [← Real.rpow_mul hs.le]
    ring_nf
  rw [Measure.map_apply hm measurableSet_Ioi, measure_congr hset,
    one_mul, zetaIntensity_Ioi hζ (Real.rpow_pos_of_pos hs _)]
  exact congrArg ENNReal.ofReal hexp

end ProbabilityTheory

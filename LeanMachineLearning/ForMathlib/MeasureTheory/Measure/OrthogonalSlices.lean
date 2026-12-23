/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a set as an integral of its slices orthogonal to a unit vector

## Main results

* `MeasureTheory.volume_eq_lintegral_volume_orthogonal`: for a unit vector `e` of a Euclidean space,
  the volume of a measurable set `B` is `∫ vol {y ∈ eᗮ | t e + y ∈ B} dt`.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Volume by slices.** For a unit vector `e`, the volume of `B` is the integral over `t` of the
volumes of the slices `{y ∈ eᗮ | t e + y ∈ B}`. Mathlib has the version for Hausdorff measures of
the intersections of `B` with affine hyperplanes. -/
theorem volume_eq_lintegral_volume_orthogonal {e : E} (he : ‖e‖ = 1) {B : Set E}
    (hB : MeasurableSet B) :
    volume B = ∫⁻ t : ℝ, volume {y : (ℝ ∙ e)ᗮ | t • e + (y : E) ∈ B} := by
  let L : WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) ≃ₗᵢ[ℝ] E := ((ℝ ∙ e).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.toSpanUnitSingleton e he).symm
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ e)ᗮ))).symm
  have hL (t : ℝ) (y : (ℝ ∙ e)ᗮ) : L (WithLp.toLp 2 (t, y)) = t • e + (y : E) := by
    simp [L, LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.coe_refl]
  have hm : MeasurePreserving fun p : ℝ × (ℝ ∙ e)ᗮ => L (WithLp.toLp 2 p) :=
    L.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (ℝ ∙ e)ᗮ)
  rw [← hm.measure_preimage hB.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hm.measurable hB)]
  simp only [preimage, mem_ofPred_eq, hL]

end MeasureTheory

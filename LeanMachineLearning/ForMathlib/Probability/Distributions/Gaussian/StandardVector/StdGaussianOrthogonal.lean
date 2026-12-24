/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# The component of a standard Gaussian vector in one direction

Let `e` be a unit vector of a Euclidean space `E`. A standard Gaussian vector of `E` has the law of
`Z e + G`, where `Z` is a standard Gaussian variable and `G` is an independent standard Gaussian
vector in the orthogonal complement of `e`.

## Main results

* `ProbabilityTheory.measurePreserving_smul_add_sub_inner_smul`: the component of a standard
  Gaussian vector in the direction `e` can be replaced by an independent standard Gaussian variable.
* `ProbabilityTheory.stdGaussian_eq_map_prod_orthogonal`: the decomposition. It is the case of a
  line in `Submodule.map_add_prod_stdGaussian` of Tau Ceti.
* `ProbabilityTheory.stdGaussian_map_neg`: the symmetry of the standard Gaussian measure.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian measure is symmetric. -/
theorem stdGaussian_map_neg : (stdGaussian E).map (fun x => -x) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ)

/-- **The decomposition of a standard Gaussian vector** in the direction of a unit vector `e` and in
the orthogonal complement of `e`. -/
theorem stdGaussian_eq_map_prod_orthogonal {e : E} (he : ‖e‖ = 1) :
    stdGaussian E = ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)).map
      fun p => p.1 • e + (p.2 : E) := by
  have h : MeasurePreserving (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) e he)
      (gaussianReal 0 1) (stdGaussian (ℝ ∙ e)) :=
    ⟨by fun_prop, by rw [← TauCeti.Probability.stdGaussian_real, stdGaussian_map]⟩
  have h1 := h.prod (MeasurePreserving.id (stdGaussian (ℝ ∙ e)ᗮ))
  rw [← (ℝ ∙ e).map_add_prod_stdGaussian, ← h1.map_eq,
    Measure.map_map (by fun_prop) h1.measurable]
  rfl

/-- **Replacing one component of a standard Gaussian vector.** Let `e` be a unit vector, `z` a
standard Gaussian variable and `x` an independent standard Gaussian vector. Then
`z e + (x - ⟪e, x⟫ e)` is a standard Gaussian vector. Its component in the direction `e` is `z`. -/
theorem measurePreserving_smul_add_sub_inner_smul {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (fun p : ℝ × E => p.1 • e + (p.2 - ⟪e, p.2⟫ • e))
      ((gaussianReal 0 1).prod (stdGaussian E)) (stdGaussian E) := by
  have h0 : MeasurePreserving (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (stdGaussian E)
    (stdGaussian (ℝ ∙ e)ᗮ) := ⟨by fun_prop, (ℝ ∙ e)ᗮ.map_orthogonalProjectionOnto_stdGaussian⟩
  have h1 : MeasurePreserving (fun p : ℝ × (ℝ ∙ e)ᗮ => p.1 • e + (p.2 : E))
    ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) (stdGaussian E) :=
      ⟨by fun_prop, (stdGaussian_eq_map_prod_orthogonal he).symm⟩
  convert h1.comp ((MeasurePreserving.id (gaussianReal 0 1)).prod h0) using 2 with p
  rw [← Submodule.starProjection_unit_singleton ℝ he, ← Submodule.starProjection_orthogonal_val]
  rfl

end ProbabilityTheory

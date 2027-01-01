/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The measure between two subgraphs

The product of a measure `μ` and Lebesgue measure gives the symmetric difference of the subgraphs
`{(x, t) | t < f x}` and `{(x, t) | t < g x}` the mass `∫⁻ ‖f - g‖ₑ ∂μ`. So the subgraph turns the
distance of functions in `L¹(μ)` into the distance of sets, and bounds for classes of sets apply to
classes of functions. With a density `w` the mass is the weighted distance `∫⁻ w ‖f - g‖ₑ ∂μ`.

## Main results

* `MeasureTheory.Measure.prod_volume_symmDiff_subgraph`: the mass of the symmetric difference.
* `MeasureTheory.Measure.withDensity_prod_volume_symmDiff_subgraph`: the same with a density.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), Theorem 2.6.7.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.13.
-/

public section

open scoped ENNReal symmDiff

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f g : X → ℝ}

/-- The subgraph of an almost everywhere measurable function is null-measurable. -/
theorem _root_.AEMeasurable.nullMeasurableSet_subgraph (hf : AEMeasurable f μ) :
    NullMeasurableSet {p : X × ℝ | p.2 < f p.1} (μ.prod volume) :=
  nullMeasurableSet_lt measurable_snd.aemeasurable hf.comp_fst

namespace Measure

/-- **The mass between two subgraphs** is the distance of the functions in `L¹(μ)`. -/
theorem prod_volume_symmDiff_subgraph (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    μ.prod volume ({p : X × ℝ | p.2 < f p.1} ∆ {p | p.2 < g p.1}) = ∫⁻ x, ‖f x - g x‖ₑ ∂μ := by
  have hf' := hf.nullMeasurableSet_subgraph
  have hg' := hg.nullMeasurableSet_subgraph
  rw [prod_apply₀ (hf'.symmDiff hg')]
  refine lintegral_congr fun x ↦ ?_
  have h : Prod.mk x ⁻¹' ({p : X × ℝ | p.2 < f p.1} ∆ {p | p.2 < g p.1}) =
      Set.Ico (g x) (f x) ∪ Set.Ico (f x) (g x) := by
    ext t
    simp [Set.mem_symmDiff, and_comm]
  rw [h, Real.eNorm_eq_ofReal_abs]
  rcases le_total (f x) (g x) with hle | hle
  · simp only [Set.Ico_eq_empty hle.not_gt, Set.empty_union, Real.volume_Ico, abs_sub_comm (f x),
      abs_of_nonneg (sub_nonneg.2 hle)]
  · simp only [Set.Ico_eq_empty hle.not_gt, Set.union_empty, Real.volume_Ico,
      abs_of_nonneg (sub_nonneg.2 hle)]

/-- **The mass between two subgraphs for a measure with a density** is the weighted distance of the
functions in `L¹`. -/
theorem withDensity_prod_volume_symmDiff_subgraph {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (μ.withDensity w).prod volume ({p : X × ℝ | p.2 < f p.1} ∆ {p | p.2 < g p.1}) =
      ∫⁻ x, w x * ‖f x - g x‖ₑ ∂μ := by
  have hac := withDensity_absolutelyContinuous μ w
  rw [prod_volume_symmDiff_subgraph (hf.mono_ac hac) (hg.mono_ac hac)]
  exact lintegral_withDensity_eq_lintegral_mul₀ hw (hf.sub hg).eNorm

end Measure

end MeasureTheory

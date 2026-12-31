/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Convex functions of martingales

A convex function of a martingale is a submartingale, and so is an increasing convex function of a
submartingale. The martingale may take values in any Banach space, and the filtration may be indexed
by any preorder.

## Main results

* `MeasureTheory.Martingale.submartingale_comp_convexOn`: convex functions of martingales.
* `MeasureTheory.Submartingale.comp_convexOn_of_monotone`: increasing convex functions of
  submartingales.
* `MeasureTheory.Submartingale.integrable_comp_convexOn_of_le`: a nonnegative increasing convex
  function that is integrable at a time `j` is integrable at every earlier time.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.14.
-/

open MeasureTheory Set

public section

namespace MeasureTheory

variable {Ω ι E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι m0} [SigmaFiniteFiltration μ ℱ]

/-- **A convex function of a martingale is a submartingale.** The martingale takes values in a
Banach space, and the function is continuous and convex. -/
theorem Martingale.submartingale_comp_convexOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ι → Ω → E} {φ : E → ℝ} (hf : Martingale f ℱ μ)
    (hφ : ConvexOn ℝ univ φ) (hφc : Continuous φ) (hint : ∀ i, Integrable (fun ω ↦ φ (f i ω)) μ) :
    Submartingale (fun i ω ↦ φ (f i ω)) ℱ μ := by
  refine ⟨fun i ↦ hφc.comp_stronglyMeasurable (hf.stronglyAdapted i), fun {i j} hij ↦ ?_, hint⟩
  filter_upwards [hφ.map_condExp_le_univ (ℱ.le i) hφc.lowerSemicontinuous (hf.integrable j)
    (hint j), hf.condExp_ae_eq hij] with ω h1 h2
  exact (congrArg φ h2).symm.trans_le h1

variable {f : ι → Ω → ℝ} {φ : ℝ → ℝ}

/-- An increasing convex function of a submartingale is below its later conditional expectations. -/
private theorem Submartingale.comp_le_condExp_comp (hf : Submartingale f ℱ μ)
    (hφ : ConvexOn ℝ univ φ) (hφm : Monotone φ) {i j : ι} (hij : i ≤ j)
    (hint : Integrable (fun ω ↦ φ (f j ω)) μ) :
    (fun ω ↦ φ (f i ω)) ≤ᵐ[μ] μ[fun ω ↦ φ (f j ω) | ℱ i] := by
  have hφc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  filter_upwards [hφ.map_condExp_le_univ (ℱ.le i) hφc.lowerSemicontinuous (hf.integrable j) hint,
    hf.condExp_ae_ge hij] with ω h1 h2
  exact (hφm h2).trans h1

/-- **An increasing convex function of a submartingale is a submartingale.** -/
theorem Submartingale.comp_convexOn_of_monotone (hf : Submartingale f ℱ μ)
    (hφ : ConvexOn ℝ univ φ) (hφm : Monotone φ) (hint : ∀ i, Integrable (fun ω ↦ φ (f i ω)) μ) :
    Submartingale (fun i ω ↦ φ (f i ω)) ℱ μ :=
  ⟨fun i ↦ (hφm.measurable.comp (hf.stronglyAdapted i).measurable).stronglyMeasurable,
    fun hij ↦ hf.comp_le_condExp_comp hφ hφm hij (hint _), hint⟩

/-- If a nonnegative increasing convex function of a submartingale is integrable at the time `j`,
then it is integrable at every earlier time. -/
theorem Submartingale.integrable_comp_convexOn_of_le (hf : Submartingale f ℱ μ)
    (hφ : ConvexOn ℝ univ φ) (hφm : Monotone φ) (hφ0 : ∀ x, 0 ≤ φ x) {i j : ι} (hij : i ≤ j)
    (hint : Integrable (fun ω ↦ φ (f j ω)) μ) : Integrable (fun ω ↦ φ (f i ω)) μ := by
  refine (integrable_condExp (f := fun ω ↦ φ (f j ω)) (m := ℱ i)).mono'
    (hφm.measurable.comp_aemeasurable (hf.integrable i).aemeasurable).aestronglyMeasurable
    ((hf.comp_le_condExp_comp hφ hφm hij hint).mono fun ω h ↦ ?_)
  rwa [Real.norm_of_nonneg (hφ0 _)]

end MeasureTheory

end

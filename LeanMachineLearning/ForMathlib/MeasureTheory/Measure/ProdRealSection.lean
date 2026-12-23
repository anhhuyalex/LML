/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound

/-!
# The probability of an event of a product space from its sections

Let `S` be an event of a product of two probability spaces. If all sections of `S`, except those
over a set `E`, have probability at most `c`, then `S` has probability at most `μ E + c`. The bounds
are for real-valued measures. The bound without `E` for measures in `ℝ≥0∞` is
`MeasureTheory.measure_prod_le_of_ae_section_le`.

## Main results

* `MeasureTheory.measureReal_prod_le_add`: the bound with an exceptional set.
* `MeasureTheory.measureReal_prod_le_of_forall_measureReal_le`: the bound without it.

## References

* O. Kallenberg, *Foundations of Modern Probability*, Chapter 1.
-/

public section

open Set

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν] {S : Set (X × Y)} {c : ℝ}

/-- **An event of a product space, off a small event of the first factor.** If the section of `S`
at `x` has measure at most `c` for all `x ∉ E`, then `S` has measure at most `μ E + c`. The set `E`
need not be measurable. -/
theorem measureReal_prod_le_add (hS : MeasurableSet S) (E : Set X) (hc : 0 ≤ c)
    (h : ∀ x ∉ E, ν.real (Prod.mk x ⁻¹' S) ≤ c) : (μ.prod ν).real S ≤ μ.real E + c := by
  set E' := toMeasurable μ E with hE'
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have h1 : (μ.prod ν) (S \ E' ×ˢ univ) ≤ ENNReal.ofReal c := by
    refine measure_prod_le_of_ae_section_le μ ν (hS.diff (hE'm.prod .univ)) (.of_forall fun x => ?_)
    by_cases hx : x ∈ E'
    · have e : Prod.mk x ⁻¹' (S \ E' ×ˢ univ) = ∅ := by ext y; simp [hx]
      rw [e, measure_empty]
      exact zero_le
    · refine (measure_mono (preimage_mono sdiff_subset)).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h x fun hxE => hx (subset_toMeasurable μ E hxE))
  have h2 : (μ.prod ν).real (S \ E' ×ˢ univ) ≤ c := ENNReal.toReal_le_of_le_ofReal hc h1
  calc _ ≤ (μ.prod ν).real (E' ×ˢ univ ∪ S \ E' ×ˢ univ) :=
        measureReal_mono (by rw [union_sdiff_self]; exact subset_union_right)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_left (le_of_eq (by
        rw [measureReal_prod_prod, probReal_univ, mul_one, measureReal_def, measureReal_def,
          measure_toMeasurable])) _ |>.trans (add_le_add_right h2 _))

/-- If all sections of a set of pairs have a probability of at most `c`, then so does the set. -/
theorem measureReal_prod_le_of_forall_measureReal_le (hS : MeasurableSet S)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ c) : (μ.prod ν).real S ≤ c := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  simpa using measureReal_prod_le_add hS ∅ (measureReal_nonneg.trans (h x)) fun x _ => h x

end MeasureTheory

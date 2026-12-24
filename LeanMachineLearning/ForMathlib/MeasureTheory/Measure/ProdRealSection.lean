/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The probability of an event of a product space from its sections

Let `S` be an event of a product of two probability spaces. If all sections of `S`, except those
over a set `E`, have probability at most `c`, then `S` has probability at most `μ E + c`. The bounds
are for real-valued measures. The bound without `E` for measures in `ℝ≥0∞` is
`MeasureTheory.measure_prod_le_of_ae_section_le`.

For the preimage of a set of one factor all sections are equal or empty and full, and the measure of
the preimage is the measure of the set. This holds for sets that are not measurable.

## Main results

* `MeasureTheory.measureReal_prod_preimage_fst`, `MeasureTheory.measureReal_prod_preimage_snd`: the
  measure of `Prod.fst ⁻¹' s` and `Prod.snd ⁻¹' s` for arbitrary sets `s`.

* `MeasureTheory.measureReal_prod_le_add`: the bound with an exceptional set.
* `MeasureTheory.measureReal_prod_le_of_forall_measureReal_le`: the bound without it.
* `MeasureTheory.measureReal_setOf_le_measureReal_section_le`: if all sections in one direction have
  a small probability, then few of the sections in the other direction have a large one.

## References

* O. Kallenberg, *Foundations of Modern Probability*, Chapter 1.
-/

public section

open Set

namespace MeasureTheory

/-- For a probability measure `ν` and any set `s`, measurable or not, the product measure of
`Prod.fst ⁻¹' s` is the measure of `s`. For null measurable sets see
`MeasureTheory.measurePreserving_fst`. -/
theorem measureReal_prod_preimage_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] (s : Set X) :
    (μ.prod ν).real (Prod.fst ⁻¹' s) = μ.real s := by
  rw [← prod_univ, measureReal_prod_prod, probReal_univ, mul_one]

/-- For a probability measure `μ` and any set `s`, measurable or not, the product measure of
`Prod.snd ⁻¹' s` is the measure of `s`. -/
theorem measureReal_prod_preimage_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν] (s : Set Y) :
    (μ.prod ν).real (Prod.snd ⁻¹' s) = ν.real s := by
  rw [← univ_prod, measureReal_prod_prod, probReal_univ, one_mul]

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

/-- **From the sections in one direction to the sections in the other direction.** If the event
`{x | (x, y) ∈ S}` has probability at most `q` for all `y`, then the probability of the points `x`
for which `{y | (x, y) ∈ S}` has probability at least `r` is at most `q / r`. This is Fubini's
theorem with Markov's inequality. -/
theorem measureReal_setOf_le_measureReal_section_le {q r : ℝ} (hS : MeasurableSet S) (hr : 0 < r)
    (h : ∀ y, μ.real {x | (x, y) ∈ S} ≤ q) :
    μ.real {x | r ≤ ν.real {y | (x, y) ∈ S}} ≤ q / r := by
  have h1 : (μ.prod ν).real S ≤ q := by
    rw [← (Measure.measurePreserving_swap (μ := ν) (ν := μ)).measureReal_preimage
      hS.nullMeasurableSet]
    exact measureReal_prod_le_of_forall_measureReal_le (measurable_swap hS) h
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => measureReal_nonneg)
    (Measure.integrable_measure_prodMk_left hS (measure_ne_top (μ.prod ν) S)) r
  have h3 : ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ = (μ.prod ν).real S := by
    rw [measureReal_def, Measure.prod_apply hS]
    exact integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (.of_forall fun x => measure_lt_top _ _)
  rw [le_div_iff₀' hr]
  exact (h2.trans_eq h3).trans h1

end MeasureTheory

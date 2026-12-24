/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Union bound with a common bound

* `MeasureTheory.measureReal_le_card_mul_of_forall_exists`: a set covered by finitely many sets,
  each of measure at most `c`, has measure at most the number of sets times `c`.
-/

@[expose] public section

namespace MeasureTheory

/-- **Union bound with a common bound**: if `s` is covered by the sets `t i`, `i ∈ S`, and each has
measure at most `c`, then `s` has measure at most `#S * c`. -/
theorem measureReal_le_card_mul_of_forall_exists {Ω β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (S : Finset β) {s : Set Ω} {t : β → Set Ω} {c : ℝ}
    (h : ∀ ω ∈ s, ∃ i ∈ S, ω ∈ t i) (hc : ∀ i ∈ S, P.real (t i) ≤ c) :
    P.real s ≤ S.card * c :=
  (measureReal_mono (fun ω hω => Set.mem_iUnion₂.2 (by simpa only [exists_prop] using h ω hω))
    (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le S t).trans
      ((Finset.sum_le_card_nsmul _ _ _ hc).trans_eq (nsmul_eq_mul _ _)))

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Order.Basic

/-!
# Union bound with a common bound

* `MeasureTheory.measureReal_le_card_mul_of_forall_exists`: a set covered by finitely many sets,
  each of measure at most `c`, has measure at most the number of sets times `c`.
* `MeasureTheory.tendsto_measureReal_zero_of_subset` and
  `MeasureTheory.tendsto_measureReal_union_zero`: subsets and unions of events whose measures tend
  to zero.
* `MeasureTheory.measureReal_exists_exists_le_choose_two_mul`: the union bound over the unordered
  pairs of a finite type.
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

section Tendsto

open Filter
open scoped Topology

variable {α : Type*} {Ω : α → Type*} [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)}
  [∀ a, IsFiniteMeasure (P a)] {l : Filter α} {s t u : ∀ a, Set (Ω a)}

/-- Events that are eventually contained in events of vanishing measure have vanishing measure. -/
theorem tendsto_measureReal_zero_of_subset (ht : Tendsto (fun a ↦ (P a).real (t a)) l (𝓝 0))
    (h : ∀ᶠ a in l, s a ⊆ t a) : Tendsto (fun a ↦ (P a).real (s a)) l (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (h.mono fun _ ha ↦ measureReal_mono ha) ht

omit [∀ a, IsFiniteMeasure (P a)] in
/-- The union of two events of vanishing measure has vanishing measure. -/
theorem tendsto_measureReal_union_zero (ht : Tendsto (fun a ↦ (P a).real (t a)) l (𝓝 0))
    (hu : Tendsto (fun a ↦ (P a).real (u a)) l (𝓝 0)) :
    Tendsto (fun a ↦ (P a).real (t a ∪ u a)) l (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_union_le _ _)
    (by simpa only [add_zero] using ht.add hu)

end Tendsto

/-- **Union bound over unordered pairs**: let the events `t i j` be symmetric in `i` and `j`, and
empty for `i = j`. If each has measure at most `c`, then their union has measure at most
`(n choose 2) * c`, where `n` is the number of indices. -/
theorem measureReal_exists_exists_le_choose_two_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι] {t : ι → ι → Set Ω} {c : ℝ}
    (hsymm : ∀ i j, t i j ⊆ t j i) (hdiag : ∀ i, t i i = ∅) (hc : ∀ i j, P.real (t i j) ≤ c) :
    P.real {ω | ∃ i j, ω ∈ t i j} ≤ (Fintype.card ι).choose 2 * c := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  rw [← Fintype.card_product_filter_lt]
  refine measureReal_le_card_mul_of_forall_exists _ (t := fun p : ι × ι ↦ t p.1 p.2) ?_
    fun p _ ↦ hc p.1 p.2
  rintro ω ⟨i, j, hω⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨(i, j), by simpa using h, hω⟩
  · simp [hdiag] at hω
  · exact ⟨(j, i), by simpa using h, hsymm i j hω⟩

end MeasureTheory

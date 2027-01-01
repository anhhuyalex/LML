/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Sums of independent variables with the same law

* `ProbabilityTheory.iIndepFun.identDistrib_sum_of_card_eq`: two sums with the same number of terms
  have the same law.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [AddCommMonoid E] [MeasurableSpace E]
  [MeasurableAdd₂ E] {X : ι → Ω → E}

/-- **The law of a sum of independent variables with the same law depends only on the number of
terms.** -/
theorem iIndepFun.identDistrib_sum_of_card_eq (hind : iIndepFun X P)
    (hX : ∀ i j, IdentDistrib (X i) (X j) P P) {s t : Finset ι} (hst : #s = #t) :
    IdentDistrib (fun ω ↦ ∑ i ∈ s, X i ω) (fun ω ↦ ∑ i ∈ t, X i ω) P P := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp only [Subsingleton.elim s t]
    exact .refl (by simp [Subsingleton.elim t ∅])
  have hm (i : ι) : AEMeasurable (X i) P := (hX i i₀).aemeasurable_fst
  have := hind.isProbabilityMeasure
  have key (u : Finset ι) (e : Fin #t ≃ u) :
      P.map (fun ω ↦ ∑ i ∈ u, X i ω) =
        (Measure.pi fun _ : Fin #t ↦ P.map (X i₀)).map fun x ↦ ∑ j, x j := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ hm (e j)).1
      (hind.precomp (g := fun j ↦ (e j : ι)) (Subtype.val_injective.comp e.injective))
    simp only [fun j ↦ (hX (e j : ι) i₀).map_eq] at h1
    have hsum : Measurable fun x : Fin #t → E ↦ ∑ j, x j := by fun_prop
    rw [← h1, AEMeasurable.map_map_of_aemeasurable hsum.aemeasurable
      (AEMeasurable.of_eval fun j ↦ hm (e j))]
    congr 1 with ω
    simp only [Function.comp_apply]
    rw [e.sum_comp fun i : u ↦ X i ω, sum_coe_sort u fun i ↦ X i ω]
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  rw [key s (Fintype.equivOfCardEq (by simp [hst])), key t (Fintype.equivOfCardEq (by simp))]

end ProbabilityTheory

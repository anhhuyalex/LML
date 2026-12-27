/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Separately continuous functions of finitely many variables are measurable

A function on a finite product which is continuous in each coordinate separately need not be
continuous, but it is strongly measurable.

## Main results

* `MeasureTheory.stronglyMeasurable_of_forall_continuous_update`
-/

public section

open Function

namespace MeasureTheory

/-- **A separately continuous function of finitely many variables is strongly measurable.** -/
theorem stronglyMeasurable_of_forall_continuous_update {ι Y : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace.MetrizableSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)] [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] {f : (∀ i, X i) → Y}
    (hf : ∀ k x, Continuous fun y => f (update x k y)) : StronglyMeasurable f := by
  have := Fintype.ofFinite ι
  suffices key : ∀ (s : Finset ι) (z : ∀ i, X i),
      StronglyMeasurable fun x : ∀ i, X i => f (s.piecewise x z) by
    by_cases h : Nonempty (∀ i, X i)
    · simpa using key Finset.univ h.some
    · have := not_nonempty_iff.1 h
      exact StronglyMeasurable.of_subsingleton_dom
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun z => by simpa using stronglyMeasurable_const
  | insert k s hk ih =>
    intro z
    have hu : StronglyMeasurable (uncurry fun (y : X k) (x : ∀ i, X i) =>
        f (update (s.piecewise x z) k y)) := by
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun x => hf k _) fun y => ?_
      have e : ∀ x : ∀ i, X i, update (s.piecewise x z) k y = s.piecewise x (update z k y) :=
        fun x => by
          ext i
          by_cases hi : i ∈ s
          · simp [hi, ne_of_mem_of_not_mem hi hk]
          · by_cases hik : i = k
            · subst hik; simp [hi]
            · simp [hi, hik]
      simpa only [e] using ih (update z k y)
    have hm : Measurable fun x : ∀ i, X i => (x k, x) := by fun_prop
    convert hu.comp_measurable hm using 2 with x
    rw [Finset.piecewise_insert]
    rfl

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Grade
public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding

/-!
# The density of the one-inclusion graph is not self-bounding

The trace of a class of sets on a sample `x₁, …, xₙ` consists of the sets `{i | xᵢ ∈ A}`. The
density of its one-inclusion graph is the number of edges divided by the number of elements of the
trace.
For the class of all subsets of a set with two points and `n = 2`, the density is `1` for two
different points and `0` for two equal points. A lower approximation of it that does not depend on
`xᵢ` is at most `0`, for both `i`, so the two differences add up to `2 > 1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.12, where the density is claimed to be self-bounding.
-/

public section

open Finset

/-- **The density of the one-inclusion graph is not self-bounding**, for the class of all subsets of
a set with two points and samples of two points. -/
theorem not_exists_isSelfBounding_density
    [DecidableRel ((· ⋖ ·) : Finset (Fin 2) → Finset (Fin 2) → Prop)]
    {tr : (Fin 2 → Bool) → Finset (Finset (Fin 2))}
    (htr : ∀ x, tr x = univ.image fun A : Finset Bool ↦ ({i | x i ∈ A} : Finset (Fin 2))) :
    ¬∃ g, TauCeti.IsSelfBounding
      (fun x ↦ (#{p ∈ tr x ×ˢ tr x | p.1 ⋖ p.2} : ℝ) / #(tr x)) g := by
  rintro ⟨g, hg⟩
  obtain ⟨h1, h2, h3⟩ := TauCeti.isSelfBounding_def.1 hg
  have hf (b : Bool) : #{p ∈ tr (fun _ ↦ b) ×ˢ tr (fun _ ↦ b) | p.1 ⋖ p.2} = 0 := by
    simp only [htr, Finset.covBy_iff_card_sdiff_eq_one]
    revert b; decide
  have hne : #{p ∈ tr ![false, true] ×ˢ tr ![false, true] | p.1 ⋖ p.2} = 4 := by
    simp only [htr, Finset.covBy_iff_card_sdiff_eq_one]
    decide
  have hc : #(tr ![false, true]) = 4 := by rw [htr]; decide
  have e0 : Function.update (![false, true] : Fin 2 → Bool) 0 true = fun _ ↦ true := by decide
  have e1 : Function.update (![false, true] : Fin 2 → Bool) 1 false = fun _ ↦ false := by decide
  have g0 : g 0 ![false, true] ≤ 0 := by
    have h := (h2 0 fun _ ↦ true).1
    rw [← e0, h1, e0, hf] at h
    simpa using h
  have g1 : g 1 ![false, true] ≤ 0 := by
    have h := (h2 1 fun _ ↦ false).1
    rw [← e1, h1, e1, hf] at h
    simpa using h
  have h := h3 ![false, true]
  rw [Fin.sum_univ_two, hne, hc] at h
  norm_num at h
  linarith

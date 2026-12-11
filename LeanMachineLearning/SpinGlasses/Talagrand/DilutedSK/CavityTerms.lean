/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The cavity energy as a sum over the terms that meet the removed sites

The energy of the clauses that meet a set `A` of sites (the exponent of `ℰ` in Talagrand's (6.73))
is a sum over the *terms*: pairs `(I, a)` of a clause `I` meeting `A` and an index `a < r I`.

* `SpinGlasses.dilutedEnergy_cavity_eq_sum_terms`: the energy with the counts
  `if Disjoint I A then 0 else r I` is `∑_{(I, a)} θ (t I a) (σ ∘ I.orderEmbOfFin)`, a sum over
  the sigma type of the clauses meeting `A` and the indices below their counts.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The cavity energy as a sum over terms.** -/
theorem dilutedEnergy_cavity_eq_sum_terms (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (σ : ι → X) :
    dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ =
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
        θ (t j.1.1 j.2) (σ ∘ j.1.1.1.orderEmbOfFin j.1.1.2) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, dilutedEnergy]
  have h1 : ∑ I : {I : Finset ι // I.card = p},
      ∑ a ∈ range (if Disjoint I.1 A then 0 else r I), θ (t I a) (σ ∘ I.1.orderEmbOfFin I.2) =
      ∑ I ∈ univ.filter fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.1 A,
        ∑ a ∈ range (r I), θ (t I a) (σ ∘ I.1.orderEmbOfFin I.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Disjoint I.1 A <;> simp [h]
  rw [h1, Finset.sum_subtype (univ.filter fun I : {I : Finset ι // I.card = p} =>
    ¬ Disjoint I.1 A) (p := fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.1 A)
    (fun I => by simp)]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a => θ (t I.1 a) (σ ∘ I.1.1.orderEmbOfFin I.1.2)) _ |>.symm

end SpinGlasses

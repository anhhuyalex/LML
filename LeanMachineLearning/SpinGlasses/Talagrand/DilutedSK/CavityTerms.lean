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
    dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ =
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
        θ (t j.1.val j.2) (σ ∘ j.1.val.val.orderEmbOfFin j.1.val.property) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, dilutedEnergy]
  have h1 : ∑ I : {I : Finset ι // I.card = p},
      ∑ a ∈ range (if Disjoint I.val A then 0 else r I), θ (t I a)
          (σ ∘ I.val.orderEmbOfFin I.property) =
      ∑ I ∈ univ.filter fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A,
        ∑ a ∈ range (r I), θ (t I a) (σ ∘ I.val.orderEmbOfFin I.property) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Disjoint I.val A <;> simp [h]
  rw [h1, Finset.sum_subtype (univ.filter fun I : {I : Finset ι // I.card = p} =>
    ¬ Disjoint I.val A) (p := fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A)
    (fun I => by simp)]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a => θ (t I.val a)
      (σ ∘ I.val.val.orderEmbOfFin I.val.property)) _ |>.symm

end SpinGlasses

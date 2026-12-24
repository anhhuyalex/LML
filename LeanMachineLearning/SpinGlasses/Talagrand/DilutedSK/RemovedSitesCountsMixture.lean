/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostFibres
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums

/-!
# The counts of the clauses meeting the removed sites

Proposition 6.4.6 compares the law of the variables of the removed sites with a product of laws
`T_{γ'}μ`, `γ'` the rate of the clauses meeting `A` in exactly one given site. Both are mixtures
over the counts `n` of the clauses meeting `A`. The rare event `Ω` depends only on `n`, and the
counts `(∑_{I ∩ A = {ℓ}} n_I)_ℓ` are independent `Po(γ')`.

## Main declarations

* `SpinGlasses.measure_removedSitesBad_eq_counts`: `P(Ω)` in terms of the counts.
* `SpinGlasses.pi_map_poissonMeasure_prod_eq_map_removedSites`: independent variables with Poisson
  counts as functions of the counts of the clauses.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], proof of Proposition 6.4.6.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- **The rare event `Ω` only depends on the counts.** Its probability under the i.i.d. clauses
is the `Po(lam)^⊗`-probability that the counts of the clauses meeting `A`, glued with the counts
`d.1` of the others, are in `Ω`. -/
theorem measure_removedSitesBad_eq_counts (q : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T)) (lam : ℝ≥0)
    (ν : Measure T) [IsProbabilityMeasure ν] :
    (dilutedDisorder ι (q + 1) ν lam)
        (removedSitesBad (q + 1) A) =
      (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam) {n | glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
          removedSitesBad (q + 1) A} := by
  have hfst : MeasurePreserving (fun (ω : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val A} → ℕ × (ℕ → T)) I => (ω I).1)
      (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
      (Measure.pi fun _ => poissonMeasure lam) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_fst
  rw [dilutedDisorder_def, ← measure_glueDisorder_const_mem_removedSitesBad (q + 1) A _ d,
    ← hfst.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact mem_removedSitesBad_iff_of_fst_eq (q + 1) A
    (fst_glueDisorder_congr (q + 1) A d fun I => rfl)

/-- **The counts of the removed sites.** If every removed site `ℓ` is read by clauses of total rate
`∑_{I ∩ A = {ℓ}} lam = γ'`, independent variables `H (N_ℓ, y_ℓ)` with `N_ℓ ~ Po(γ')` are the
variables `H (∑_{I ∩ A = {ℓ}} n_I, y_ℓ)`, with independent counts `n_I ~ Po(lam)` of the clauses
meeting `A`. The groups `I ∩ A = {ℓ}` are disjoint. -/
theorem pi_map_poissonMeasure_prod_eq_map_removedSites {E Z : Type*} [MeasurableSpace E]
    [MeasurableSpace Z] (q : ℕ) (A : Finset ι) (lam γ' : ℝ≥0)
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (Q : Measure E) [IsProbabilityMeasure Q] {H : ℕ × E → Z} (hH : Measurable H) :
    Measure.pi (fun _ : {j // ¬ j ∉ A} => ((poissonMeasure γ').prod Q).map H) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod (Measure.pi fun _ : {j // ¬ j ∉ A} => Q)).map
        fun p ℓ => H (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I, p.2 ℓ) := by
  have hGd : Pairwise (Function.onFun Disjoint fun ℓ : {j // ¬ j ∉ A} => univ.filter
      fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
          I.val.val ∩ A = {ℓ.val}) :=
    fun ℓ ℓ' hne => Finset.disjoint_left.2 fun I hI hI' => hne (Subtype.ext
      (Finset.singleton_injective
        ((Finset.mem_filter.1 hI).2.symm.trans (Finset.mem_filter.1 hI').2)))
  have h := pi_map_poissonMeasure_prod_eq_map_sum_groups (fun _ => lam) _ hGd (fun _ => Q)
    (H := fun _ => H) fun _ => hH
  simpa only [hγ'] using h

end SpinGlasses

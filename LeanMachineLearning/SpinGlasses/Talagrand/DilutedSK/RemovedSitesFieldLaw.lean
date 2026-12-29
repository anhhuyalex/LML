/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import LeanMachineLearning.ForMathlib.Data.Fin.SigmaValInjective
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostFibres
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization

/-!
# The law of the terms of the removed sites: marks, cavity means and counts

Given the counts `n` of the clauses meeting `A` (off the rare event `Ω`), the marks `τ` of the
terms and the cavity means `Y` are independent i.i.d. families (`map_marks_means_eq_pi`), and the
number of terms at a removed site `ℓ` is the sum of the counts of the clauses `I` with
`I ∩ A = {ℓ}` (`sum_ite_mem_clause_eq_sum_filter`).

Proposition 6.4.6 compares the law of the variables of the removed sites with a product of laws
`T_{γ'}μ`, `γ'` the rate of the clauses meeting `A` in exactly one given site. Both are mixtures
over the counts `n` of the clauses meeting `A`. The rare event `Ω` depends only on `n`, and the
counts `(∑_{I ∩ A = {ℓ}} n_I)_ℓ` are independent `Po(γ')`.

## Main declarations

* `SpinGlasses.map_marks_means_eq_pi`: the marks and the cavity means, given the counts.
* `SpinGlasses.measure_removedSitesBad_eq_counts`: `P(Ω)` in terms of the counts.
* `SpinGlasses.pi_map_poissonMeasure_prod_eq_map_removedSites`: independent variables with Poisson
  counts as functions of the counts of the clauses.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6
  and its proof.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

section GivenCounts

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

section Law

variable {q : ℕ} [MeasurableSpace T]

/-- **The data of the terms are i.i.d.** The marks `τ ∘ ϕ` of the terms `j : 𝒯` (selected from an
i.i.d. array along an injection `ϕ`) and the clamped cavity means `Y ∘ β` of their blocks (`β`
injective), with the parameters read through the slot permutations `σ j`, are i.i.d. with the law
`(ν.map θ) ⊗ μ^{⊗ q}` when the law `ν.map θ` of the parameters is invariant under the slot
permutations. -/
theorem map_marks_means_eq_pi {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθ : Measurable θ)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    {M' 𝒯 κ : Type*} [Fintype 𝒯] [Fintype κ] {ϕ : 𝒯 → M'} (hϕ : Function.Injective ϕ)
    {β : 𝒯 × Fin q → κ} (hβ : Function.Injective β) (σ : 𝒯 → Equiv.Perm (Fin (q + 1))) :
    ((Measure.infinitePi fun _ : M' => ν).prod (Measure.pi fun _ : κ => μ)).map
        (fun p (j : 𝒯) => (fun s => θ (p.1 (ϕ j)) (s ∘ σ j),
          fun k => max (-1) (min 1 (p.2 (β (j, k)))))) =
      Measure.pi fun _ : 𝒯 => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hθ.aemeasurable).2 inferInstance
  refine Measure.map_prodMk_comp_injective_eq_pi (e := fun j t s => θ t (s ∘ σ j))
    (c := fun x => max (-1) (min 1 x)) (fun _ => by fun_prop) (fun _ => hperm _) (by fun_prop) ?_
    hϕ hβ
  filter_upwards [(mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ] with x hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- **The data of the terms are measurable in the array of marks and the means.** The parameters
`s ↦ θ (τ (ϕ j)) (s ∘ σ j)` and the clamped means `Y ∘ β` of the blocks of the terms `j : 𝒯`
depend measurably on `(τ, Y)`. -/
theorem measurable_marks_means {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθ : Measurable θ)
    {M' 𝒯 κ : Type*} (ϕ : 𝒯 → M') (β : 𝒯 × Fin q → κ) (σ : 𝒯 → Equiv.Perm (Fin (q + 1))) :
    Measurable fun (p : (M' → T) × (κ → ℝ)) (j : 𝒯) => ((fun s => θ (p.1 (ϕ j)) (s ∘ σ j),
      fun k => max (-1) (min 1 (p.2 (β (j, k))))) :
        ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) := by
  refine measurable_pi_iff.2 fun j => Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.2 fun s => ?_
    exact (hθ.comp ((measurable_pi_apply _).comp measurable_fst)) |>.eval
  · exact measurable_pi_iff.2 fun k => measurable_const.max (measurable_const.min
      ((measurable_pi_apply _).comp measurable_snd))

end Law

section Counts

/-- **The number of terms at `ℓ`.** Off the rare event, the terms `j = (I, a)`, `a < n_I`, whose
clause contains `ℓ ∈ A` are the terms of the clauses `I` with `I ∩ A = {ℓ}`. -/
theorem sum_ite_mem_clause_eq_sum_filter (q : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) {ℓ : ι} (hℓ : ℓ ∈ A) :
    ∑ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
        (if ℓ ∈ I.val.val then n I else 0) =
      ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        I.val.val ∩ A = {ℓ}, n I := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h0 : n I = 0
  · simp [h0]
  · have h1 : (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1 ≠ 0 := by
      rw [glueDisorder_of_not_disjoint _ A _ _ I.val I.property]
      exact h0
    have h2 : ¬ 2 ≤ #(I.val.val ∩ A) := fun h2 => hn (Or.inl ⟨I.val, h1, h2⟩)
    have h3 : 0 < #(I.val.val ∩ A) := Finset.card_pos.2 (by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      exact I.property (Finset.disjoint_iff_inter_eq_empty.2 h))
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (by omega : #(I.val.val ∩ A) = 1)
    by_cases hℓI : ℓ ∈ I.val.val
    · have : ℓ ∈ I.val.val ∩ A := Finset.mem_inter.2 ⟨hℓI, hℓ⟩
      rw [hs, Finset.mem_singleton] at this
      subst this
      simp [hs, hℓI]
    · have : ¬ I.val.val ∩ A = {ℓ} := fun h => hℓI (by
        have : ℓ ∈ I.val.val ∩ A := h ▸ Finset.mem_singleton_self ℓ
        exact (Finset.mem_inter.1 this).1)
      simp [hℓI, this]

/-- Off `Ω`, if the label of a term is the only removed site of its clause, then the number of
terms with label `ℓ` is `∑_{I ∩ A = {ℓ}} n_I`. -/
theorem card_subtype_label_eq_sum_filter (q : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A)
    {lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
      Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1) → {j // ¬ j ∉ A}}
    (hlab : ∀ j ℓ, lab j = ℓ ↔ ℓ.val ∈ j.1.val.val) (ℓ : {j // ¬ j ∉ A}) :
    Fintype.card {j // lab j = ℓ} =
      ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        I.val.val ∩ A = {ℓ.val}, n I := by
  rw [← sum_ite_mem_clause_eq_sum_filter q A d n hn (not_not.1 ℓ.property),
    Fintype.card_congr (Equiv.subtypeEquivRight fun j => hlab j ℓ)]
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hI : (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1 = n I := by
    rw [glueDisorder_of_not_disjoint _ A _ _ I.val I.property]
  split_ifs <;> simp [hI]

end Counts

end GivenCounts

section CountsLaw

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

end CountsLaw

end SpinGlasses

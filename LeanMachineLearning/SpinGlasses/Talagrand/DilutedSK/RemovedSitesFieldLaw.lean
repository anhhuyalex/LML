/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesTermsField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import LeanMachineLearning.ForMathlib.Data.Fin.SigmaValInjective

/-!
# The marks and the cavity means of the terms, given the counts

Given the counts `n` of the clauses meeting `A` (off the rare event `Ω`), the marks `τ` of the
terms and the cavity means `Y` are independent i.i.d. families (`map_marks_means_eq_pi`), and the
number of terms at a removed site `ℓ` is the sum of the counts of the clauses `I` with
`I ∩ A = {ℓ}` (`sum_ite_mem_clause_eq_sum_filter`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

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

end SpinGlasses

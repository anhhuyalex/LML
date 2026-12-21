/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesTermsField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityFieldLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import LeanMachineLearning.ForMathlib.Data.Fin.SigmaValInjective

/-!
# The law of the magnetizations of the removed sites, given the counts

Given the counts `n` of the clauses meeting `A` (off the rare event `Ω`), the marks `τ` of the
terms and the cavity means `Y` are independent i.i.d. families, and `w_ℓ` is the field (6.51) of the
terms at `ℓ`: the law of `w` is the product over `ℓ` of the law `T^{(r_ℓ)}` of the field with
`r_ℓ` terms, `r_ℓ` the number of terms at `ℓ` (Proposition 6.4.6).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **`w_ℓ` as the field of its terms, for fixed counts off `Ω`.** For counts `n` with
`glue n ∉ Ω`, the terms `j = (I, a)` (`a < n_I`) of the clauses meeting `A` read the sites outside
`A` through an injection `β` and the removed sites `lab j` (the removed site in the clause of `j`),
and for all marks `τ` and means `Y`, `w_ℓ` is the field of the terms at `ℓ` with parameters
`θ_{τ_j} ∘ σ_j` and cavity means the clamped `Y ∘ β`. -/
theorem exists_removedSitesField_eq_termsCavityField (q : ℕ) (θ : T → (Fin (q + 1) → ℤˣ) → ℝ)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) :
    ∃ (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1) →
          {j // ¬ j ∉ A})
      (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1) × Fin q →
          {j // j ∉ A})
      (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1) →
          Equiv.Perm (Fin (q + 1))),
      Function.Injective β ∧ (∀ j ℓ, lab j = ℓ ↔ ℓ.val ∈ j.1.val.val) ∧
      ∀ [∀ ℓ, DecidableEq {j // lab j = ℓ}]
        (τ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T)
        (Y : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}),
        removedSitesField (q + 1) θ A d (fun I => (n I, fun a => τ (I, a))) Y ℓ =
          termsCavityField (F := {j // lab j = ℓ})
            (fun j s => θ (τ (j.val.1, j.val.2.val)) (s ∘ σ j.val))
            fun i => max (-1) (min 1 (Y (β (i.1.val, i.2)))) := by
  set ωn := glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) with hωn
  obtain ⟨lab, hlab⟩ := exists_label_of_not_mem_removedSitesBad (q + 1) A hn
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks (q + 1) A hn
  obtain ⟨β, σ, hβ, hσ⟩ := exists_term_blocks q A (fun I => (ωn I).1) lab hlab hdisj
  refine ⟨lab, β, σ, hβ, ?_, ?_⟩
  · exact fun j ℓ => label_eq_iff_mem_clause q A (fun I => (ωn I).1) lab hlab j ℓ
  · intro _ τ Y ℓ
    have hℓ : ℓ.val ∈ A := not_not.1 ℓ.property
    have hx : ∀ i, |max (-1) (min 1 (Y i))| ≤ 1 := fun i => abs_max_neg_min_left_le zero_le_one _
    have hωτ : ∀ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
        glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, fun a => τ (I, a))) I.val =
          (n I, fun a => τ (I, a)) := fun I => glueDisorder_of_not_disjoint _ A _ _ I.val I.property
    have hc := cavityRatio_congr (q + 1) θ A hℓ
      (r := fun I => (glueDisorder (q + 1) A (fun _ => d)
        (fun I => (n I, fun a => τ (I, a))) I).1) (r' := fun I => (ωn I).1)
      (t := fun I => (glueDisorder (q + 1) A (fun _ => d)
        (fun I => (n I, fun a => τ (I, a))) I).2)
      (t' := fun I => (glueDisorder (q + 1) A (fun _ => d)
        (fun I => (n I, fun a => τ (I, a))) I).2)
      (fun I hI => by
        have h1 := hωτ ⟨I, hI⟩
        have h2 : ωn I = (n ⟨I, hI⟩, d.2) := glueDisorder_of_not_disjoint _ A _ _ I hI
        simp only [h1, h2])
      (fun _ _ _ _ => rfl)
      (Measure.pi fun k : {j // j ∉ A} => spinLaw[max (-1) (min 1 (Y k))])
    simp only [removedSitesField]
    rw [hc]
    rw [cavityRatio_pi_spinLaw_eq_termsCavityField q θ hθ A hℓ (fun I => (ωn I).1)
      (fun I => (glueDisorder (q + 1) A (fun _ => d)
        (fun I => (n I, fun a => τ (I, a))) I).2) lab hlab hdisj β σ hβ hσ hx]
    congr 1
    funext j s
    simp only [hωτ j.val.1]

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

end Counts

section Fibre

variable [MeasurableSpace T]

/-- **The law of the magnetizations of the removed sites, given good counts (Proposition 6.4.6).**
For counts `n` of the clauses meeting `A` with `glue n ∉ Ω`, the marks `τ ~ ν^{⊗}` and the cavity
means `Y ~ μ^{⊗}` (`μ` concentrated on `[-1, 1]`) are independent, and `w(n, τ, Y)` has the law
`⊗_ℓ T^{(r_ℓ)}`, where `T^{(r)}` is the law of the field (6.51) of `r` terms with i.i.d. data
`(θ_t, X) ~ (ν.map θ) ⊗ μ^{⊗ q}` and `r_ℓ = ∑_{I ∩ A = {ℓ}} n_I` is the number of terms at `ℓ`.
It uses that the law `ν.map θ` of the parameters is invariant under the slot permutations. -/
theorem map_removedSitesField_eq_pi_map_termsCavityField (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθm : Measurable θ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesField (q + 1) θ A d
          (fun I => (n I, fun a => p.1 (I, a))) p.2 ℓ) =
      Measure.pi fun ℓ : {j // ¬ j ∉ A} =>
        (Measure.pi fun _ : Fin (∑ I ∈ univ.filter fun I : {I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I) =>
          (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin (∑ I ∈ univ.filter fun I : {I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I) →
            ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
          termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  classical
  obtain ⟨lab, β, σ, hβ, hlab, hform⟩ :=
    exists_removedSitesField_eq_termsCavityField q θ hθ A d n hn
  have key := map_marks_means_eq_pi hθm ν hperm μ hμ
    (ϕ := fun j => (j.1, (j.2 : ℕ))) (sigma_fin_val_injective _) hβ σ
  set κ := (ν.map θ).prod (Measure.pi fun _ : Fin q => μ) with hκ
  set Dm := fun (p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
      ({j // j ∉ A} → ℝ)) j => ((fun s => θ (p.1 (j.1, (j.2 : ℕ))) (s ∘ σ j),
        fun k => max (-1) (min 1 (p.2 (β (j, k))))) :
          ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) with hDm
  have hDmm : Measurable Dm := measurable_marks_means hθm _ β σ
  set G := fun (z : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A},
      Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1) →
      ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) (ℓ : {j // ¬ j ∉ A}) =>
    termsCavityField (F := {j // lab j = ℓ}) (fun j => (z j.val).1) fun i => (z i.1.val).2 i.2
    with hG
  have hGm : Measurable G := measurable_termsCavityField_group_data lab
  have hF : (fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesField (q + 1) θ A d
      (fun I => (n I, fun a => p.1 (I, a))) p.2 ℓ) = G ∘ Dm := by
    funext p ℓ
    exact hform p.1 p.2 ℓ
  rw [hF, ← Measure.map_map hGm hDmm, key, hG, map_pi_termsCavityField_group lab κ]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  have hcard : Fintype.card {j // lab j = ℓ} =
      ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        I.val.val ∩ A = {ℓ.val}, n I := by
    rw [← sum_ite_mem_clause_eq_sum_filter q A d n hn (not_not.1 ℓ.property),
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => hlab j ℓ), Fintype.card_subtype,
      Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hI : (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.val).1 = n I := by
      rw [glueDisorder_of_not_disjoint _ A _ _ I.val I.property]
    split_ifs <;> simp [hI]
  have hcongr : ∀ m m' : ℕ, m = m' →
      (Measure.pi fun _ : Fin m => κ).map (fun z : Fin m →
        ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
          termsCavityField (fun j => (z j).1) fun i => (z i.1).2 i.2) =
      (Measure.pi fun _ : Fin m' => κ).map (fun z : Fin m' →
        ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
          termsCavityField (fun j => (z j).1) fun i => (z i.1).2 i.2) := by
    rintro _ _ rfl
    rfl
  exact hcongr _ _ hcard

end Fibre

end SpinGlasses

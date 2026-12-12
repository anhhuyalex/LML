/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsDensityField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.ForMathlib.Data.Fin.SuccAbovePerm

/-!
# The removed-site density `w_ℓ` is a field of terms (continuous spins)

Off the exceptional event `Ω`, the density `w_ℓ` of the removed site `ℓ` under independent cavity
densities is the field (`termsDensityField`) of the terms of the clauses meeting `A` at `ℓ`, whose
parameters are the clause parameters read through the slot permutations. Conditionally on the
clause counts, these parameters are i.i.d. with the same law as `ν` once `ν` is invariant under
slot permutations: this is the only place where the hypothesis on the permutation invariance of the
law of the parameters enters.

## Main results

* `SpinGlasses.exists_removedSitesDensity_eq_termsDensityField`,
* `SpinGlasses.map_removedSitesDensity_fibre_eq`: the law of `w_ℓ` on a fibre of the clause counts.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal NNReal SpinGlasses

namespace SpinGlasses

variable {ι T α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α]

section Fibre

variable [MeasurableSpace T] {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}
  (η : Measure α) [IsProbabilityMeasure η]

omit [MeasurableSpace T] in
/-- Clipping the cavity densities does not change `w_ℓ`. -/
theorem removedSitesDensity_clip (p : ℕ) (θ : T → (Fin p → α) → ℝ) (A : Finset ι)
    (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → Lp ℝ 1 η) (ℓ : {j // ¬ j ∉ A}) :
    removedSitesDensity p θ η A d ω₁ (fun k => clipDensity η (x k)) ℓ =
      removedSitesDensity p θ η A d ω₁ x ℓ := by
  have h : ∀ k, clipDensity η (clipDensity η (x k)) = clipDensity η (x k) := fun k =>
    clipDensity_of_mem (clipDensity_mem η (x k))
  simp only [removedSitesDensity, h]

/-- **`w_ℓ` as the field of its terms, for fixed counts off `Ω`.** For counts `n` with
`glue n ∉ Ω`, the terms `j = (I, a)` (`a < n_I`) of the clauses meeting `A` read the sites outside
`A` through an injection `β` and the removed sites `lab j`, and, if the slot permutations
`σ j` can be undone on the clause parameters by maps `e ψ` (`θ (e ψ t) s = θ t (s ∘ ψ)`), for all
marks `τ` and cavity densities `Y`, `w_ℓ` is the field of the terms at `ℓ` with the marks
`e (σ j) (τ_j)` and the cavity densities `Y ∘ β`. -/
theorem exists_removedSitesDensity_eq_termsDensityField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) :
    ∃ (lab : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.1).1) →
          {j // ¬ j ∉ A})
      (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.1).1) × Fin q →
          {j // j ∉ A})
      (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A},
          Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.1).1) →
          Equiv.Perm (Fin (q + 1))),
      Function.Injective β ∧ (∀ j ℓ, lab j = ℓ ↔ ℓ.1 ∈ j.1.1.1) ∧
      ∀ (e : Equiv.Perm (Fin (q + 1)) → T → T) (_ : ∀ ψ t s, θ (e ψ t) s = θ t (s ∘ ψ))
        (τ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T)
        (Y : {j // j ∉ A} → Lp ℝ 1 η) (ℓ : {j // ¬ j ∉ A}),
        removedSitesDensity (q + 1) θ η A d (fun I => (n I, fun a => τ (I, a))) Y ℓ =
          termsDensityField η θ (F := {j // lab j = ℓ})
            (fun j => e (σ j.1) (τ (j.1.1, (j.1.2 : ℕ)))) fun i => Y (β (i.1.1, i.2)) := by
  set ωn := glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) with hωn
  obtain ⟨lab, hlab⟩ := exists_label_of_not_mem_removedSitesBad (q + 1) A hn
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks (q + 1) A hn
  obtain ⟨β, σ, hβ, hσ⟩ := exists_term_blocks_glue (α := α) q A (fun I => (ωn I).1) lab hlab hdisj
  refine ⟨lab, β, σ, hβ, ?_, ?_⟩
  · intro j ℓ
    obtain ⟨a, haI, haA⟩ := Finset.not_disjoint_iff.1 j.1.2
    obtain ⟨u, hu⟩ : a ∈ Set.range (j.1.1.1.orderEmbOfFin j.1.1.2) := by
      rw [Finset.range_orderEmbOfFin]; exact haI
    have hl : (lab j).1 = a := (hlab j u (hu ▸ haA)).symm.trans hu
    constructor
    · rintro rfl
      rw [hl]; exact haI
    · intro hℓI
      have hℓA : ℓ.1 ∈ A := not_not.1 ℓ.2
      obtain ⟨u', hu'⟩ : ℓ.1 ∈ Set.range (j.1.1.1.orderEmbOfFin j.1.1.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hℓI
      exact Subtype.ext ((hlab j u' (hu' ▸ hℓA)).symm.trans hu')
  · intro e he τ Y ℓ
    have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
    obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
    have : Nonempty α := ⟨a₀⟩
    set ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T) :=
      fun I => (n I, fun a => τ (I, a)) with hω₁
    rw [← removedSitesDensity_clip η (q + 1) θ A d ω₁ Y ℓ]
    have hdisj' : ∀ j j', lab j ≠ lab j' →
        Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)) := fun j j' h =>
      hdisj fun hjj' => h (by rw [hjj'])
    have hr : (fun I => (ωn I).1) =
        fun I => (glueDisorder (q + 1) A (fun _ => d) ω₁ I).1 := by
      funext I
      by_cases hI : Disjoint I.1 A
      · simp [hωn, glueDisorder, hI]
      · rw [glueDisorder_of_not_disjoint _ A _ _ I hI]
        simp [hωn, glueDisorder, hI, hω₁]
    have hcl0 : ∀ i, 0 ≤ᵐ[η] clipDensity η (Y i) := fun i => (clipDensity_mem η (Y i)).1
    have hcl1 : ∀ i, ∫ x, clipDensity η (Y i) x ∂η = 1 := fun i => (clipDensity_mem η (Y i)).2
    rw [removedSitesDensity_eq_labelled η A (fun I => (ωn I).1)
      (fun I => (glueDisorder (q + 1) A (fun _ => d) ω₁ I).2) lab hθm' hθ d ω₁ hr rfl hlab
      hdisj' (fun k => clipDensity η (Y k)) hcl0 hcl1 ℓ]
    have hβℓ : Injective fun i : {j // lab j = ℓ} × Fin q => β (i.1.1, i.2) := fun i i' h => by
      have := hβ h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) this.2
    have hW := measurable_termsWeight (α := α) (q := q) hθm
      (F := {j // lab j = ℓ}) fun j => e (σ j.1) (τ (j.1.1, (j.1.2 : ℕ)))
    have hweight : labelledSiteWeight A (fun I => (ωn I).1)
        (fun I => (glueDisorder (q + 1) A (fun _ => d) ω₁ I).2) lab θ ℓ =
        fun ρ y => exp (∑ j : {j // lab j = ℓ}, θ (e (σ j.1) (τ (j.1.1, (j.1.2 : ℕ))))
          (Fin.snoc (fun k => (ρ ∘ fun i : {j // lab j = ℓ} × Fin q => β (i.1.1, i.2))
            (j, k)) y)) := by
      funext ρ y
      simp only [labelledSiteWeight]
      congr 1
      rw [Finset.sum_subtype (univ.filter (lab · = ℓ)) (p := fun j => lab j = ℓ)
        (f := fun j => θ ((glueDisorder (q + 1) A (fun _ => d) ω₁ j.1.1).2 j.2)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
            (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2)) (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2 = _ from hσ j.1 ρ y, ← he,
        glueDisorder_of_not_disjoint _ A _ _ j.1.1.1 j.1.1.2]
      rfl
    rw [hweight]
    simp only [termsDensityField]
    exact normalizedProductAverage_comp_injective hβℓ
      (fun (ρ' : {j // lab j = ℓ} × Fin q → α) y => exp (∑ j : {j // lab j = ℓ},
        θ (e (σ j.1) (τ (j.1.1, (j.1.2 : ℕ)))) (Fin.snoc (fun k => ρ' (j, k)) y)))
      (fun k => clipDensity η (Y k)) hcl0 hcl1 hW

variable [MeasurableSpace (Lp ℝ 1 η)] [OpensMeasurableSpace (Lp ℝ 1 η)]

/-- A probability measure on `L¹(η)` concentrated on the densities is unchanged by clipping, and so
is a product of such measures. -/
theorem map_pi_clipDensity_eq {K : Type*} [Fintype K] (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ] (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    (Measure.pi fun _ : K => μ).map (fun ξ k => clipDensity η (ξ k)) =
      Measure.pi fun _ : K => μ := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  have h1 : ∀ᵐ x ∂μ, x ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    ae_iff.2 ((prob_compl_eq_zero_iff hCm).2 hμ)
  have h2 : ∀ᵐ ξ ∂(Measure.pi fun _ : K => μ), ∀ k, ξ k ∈ {f : Lp ℝ 1 η |
      0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} := by
    rw [ae_all_iff]
    intro k
    refine ae_of_ae_map (measurable_pi_apply k).aemeasurable ?_
    rw [(measurePreserving_eval (fun _ : K => μ) k).map_eq]
    exact h1
  have h3 : (fun ξ k => clipDensity η (ξ k)) =ᵐ[Measure.pi fun _ : K => μ] id := by
    filter_upwards [h2] with ξ hξ
    funext k
    exact clipDensity_of_mem (hξ k)
  rw [Measure.map_congr h3, Measure.map_id]

/-- **The data of the terms are i.i.d.** The marks `e (σ j) (τ (ϕ j))` of the terms `j : 𝒯`
(selected from an i.i.d. array along an injection `ϕ` and moved by measure-preserving maps `e ψ`)
and the clipped cavity densities `Y ∘ β` of their blocks (`β` injective) are i.i.d. with the law
`ν ⊗ μ^{⊗ q}`. -/
theorem map_marks_densities_eq_pi (ν : Measure T) [IsProbabilityMeasure ν]
    {e : Equiv.Perm (Fin (q + 1)) → T → T} (he : ∀ ψ, Measurable (e ψ)) (hν : ∀ ψ, ν.map (e ψ) = ν)
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) {M' 𝒯 κ : Type*} [Fintype 𝒯] [Fintype κ]
    {ϕ : 𝒯 → M'} (hϕ : Function.Injective ϕ) {β : 𝒯 × Fin q → κ} (hβ : Function.Injective β)
    (σ : 𝒯 → Equiv.Perm (Fin (q + 1))) :
    ((Measure.infinitePi fun _ : M' => ν).prod (Measure.pi fun _ : κ => μ)).map
        (fun p (j : 𝒯) => (e (σ j) (p.1 (ϕ j)), fun k => clipDensity η (p.2 (β (j, k))))) =
      Measure.pi fun _ : 𝒯 => ν.prod (Measure.pi fun _ : Fin q => μ) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  set sel₁ : (M' → T) → 𝒯 → T := fun τ j => τ (ϕ j) with hsel₁
  set sel₂ : (κ → Lp ℝ 1 η) → 𝒯 × Fin q → Lp ℝ 1 η := fun Y c => Y (β c) with hsel₂
  have e1 : (Measure.infinitePi fun _ : M' => ν).map sel₁ = Measure.pi fun _ : 𝒯 => ν := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_comp_injective ν hϕ
  have e2 : (Measure.pi fun _ : κ => μ).map sel₂ = Measure.pi fun _ : 𝒯 × Fin q => μ :=
    Measure.map_pi_comp_injective (fun _ : κ => μ) hβ
  set zip : (𝒯 → T) × (𝒯 × Fin q → Lp ℝ 1 η) → 𝒯 → T × (Fin q → Lp ℝ 1 η) :=
    fun z j => (z.1 j, fun k => z.2 (j, k)) with hzip
  set G : 𝒯 → T × (Fin q → Lp ℝ 1 η) → T × (Fin q → Lp ℝ 1 η) :=
    fun j x => (e (σ j) x.1, fun k => clipDensity η (x.2 k)) with hG
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    exact ((he _).comp measurable_fst).prodMk (measurable_pi_iff.2 fun k =>
      measurable_clipDensity.comp ((measurable_pi_apply k).comp measurable_snd))
  have hfun : (fun (p : (M' → T) × (κ → Lp ℝ 1 η)) (j : 𝒯) =>
      (e (σ j) (p.1 (ϕ j)), fun k => clipDensity η (p.2 (β (j, k))))) =
      (fun (z : 𝒯 → T × (Fin q → Lp ℝ 1 η)) j => G j (z j)) ∘ zip ∘ Prod.map sel₁ sel₂ := rfl
  have h2 := Measure.map_pi_prod_infinitePi_curry_general (I := 𝒯) (K := Fin q) ν μ
  rw [Measure.infinitePi_eq_pi (fun _ : 𝒯 × Fin q => μ)] at h2
  have hs₁ : Measurable sel₁ := by fun_prop
  have hs₂ : Measurable sel₂ := by fun_prop
  have hzipm : Measurable zip := by fun_prop
  have hGpi : Measurable fun (z : 𝒯 → T × (Fin q → Lp ℝ 1 η)) j => G j (z j) :=
    measurable_pi_iff.2 fun j => (hGm j).comp (measurable_pi_apply j)
  rw [hfun, ← Measure.map_map hGpi (hzipm.comp (hs₁.prodMap hs₂)),
    ← Measure.map_map hzipm (hs₁.prodMap hs₂), ← Measure.map_prod_map _ _ hs₁ hs₂, e1, e2, h2,
    Measure.pi_map_pi (fun j => (hGm j).aemeasurable)]
  refine congrArg Measure.pi (funext fun j => ?_)
  have hclm : Measurable fun (ξ : Fin q → Lp ℝ 1 η) (k : Fin q) => clipDensity η (ξ k) :=
    measurable_pi_iff.2 fun k => measurable_clipDensity.comp (measurable_pi_apply k)
  have hmp := Measure.map_prod_map ν (Measure.pi fun _ : Fin q => μ)
    (f := e (σ j)) (g := fun ξ k => clipDensity η (ξ k)) (he _)
    hclm
  rw [hν (σ j), map_pi_clipDensity_eq η μ hμ] at hmp
  rw [Measure.infinitePi_eq_pi (fun _ : Fin q => μ)]
  exact hmp.symm

variable [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **The law of the densities `w` of the removed sites, given good counts (Proposition 6.4.6).**
For counts `n` of the clauses meeting `A` with `glue n ∉ Ω`, the marks `τ ~ ν^{⊗}` and the cavity
densities `Y ~ μ^{⊗}` (`μ` concentrated on the densities) are independent, and `w(n, τ, Y)` has the
law `⊗_ℓ T^{(r_ℓ)}`, where `T^{(r)}` is the law of the field (6.137) of `r` terms with i.i.d. data
`(t, X) ~ ν ⊗ μ^{⊗ q}` and `r_ℓ = ∑_{I ∩ A = {ℓ}} n_I` is the number of terms at `ℓ`. It uses that
the slot permutations of the clause parameters are realized by measure-preserving maps of the
parameter space. -/
theorem map_removedSitesDensity_fibre_eq (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (n I, fun a => p.1 (I, a))) p.2 ℓ) =
      Measure.pi fun ℓ : {j // ¬ j ∉ A} =>
        (Measure.pi fun _ : Fin (∑ I ∈ univ.filter fun I : {I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, n I) =>
          ν.prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin (∑ I ∈ univ.filter fun I : {I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, n I) →
            T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  classical
  choose e he1 he2 he3 using hperm
  obtain ⟨lab, β, σ, hβ, hlab, hform⟩ :=
    exists_removedSitesDensity_eq_termsDensityField η hθm hθ A d n hn
  have key := map_marks_densities_eq_pi η ν he1 he2 μ hμ
    (ϕ := fun j => (j.1, (j.2 : ℕ))) (by
      rintro ⟨I, a⟩ ⟨I', a'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      simp [Fin.ext h2]) hβ σ
  set κ := ν.prod (Measure.pi fun _ : Fin q => μ) with hκ
  set Dm := fun (p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) ×
      ({j // j ∉ A} → Lp ℝ 1 η)) j => ((e (σ j) (p.1 (j.1, (j.2 : ℕ))),
        fun k => clipDensity η (p.2 (β (j, k)))) : T × (Fin q → Lp ℝ 1 η)) with hDm
  have hDmm : Measurable Dm := by
    refine measurable_pi_iff.2 fun j => Measurable.prodMk ?_ ?_
    · exact (he1 _).comp ((measurable_pi_apply _).comp measurable_fst)
    · exact measurable_pi_iff.2 fun k => measurable_clipDensity.comp
        ((measurable_pi_apply _).comp measurable_snd)
  set G := fun (z : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A},
      Fin (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.1).1) →
      T × (Fin q → Lp ℝ 1 η)) (ℓ : {j // ¬ j ∉ A}) =>
    termsDensityField η θ (F := {j // lab j = ℓ}) (fun j => (z j.1).1) fun i => (z i.1.1).2 i.2
    with hG
  have hGm : Measurable G := measurable_termsDensityField_group_data η hθm hθ lab
  have hF : (fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
      (fun I => (n I, fun a => p.1 (I, a))) p.2 ℓ) = G ∘ Dm := by
    funext p ℓ
    rw [hform e he3 p.1 p.2 ℓ]
    simp only [hG, hDm, Function.comp_apply]
    exact (termsDensityField_clip η _ _).symm
  rw [hF, ← Measure.map_map hGm hDmm, key, hG, map_pi_termsDensityField_group η hθm hθ lab κ]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  have hcard : Fintype.card {j // lab j = ℓ} =
      ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        I.1.1 ∩ A = {ℓ.1}, n I := by
    rw [← sum_ite_mem_clause_eq_sum_filter q A d n hn (not_not.1 ℓ.2),
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => hlab j ℓ), Fintype.card_subtype,
      Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hI : (glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) I.1).1 = n I := by
      rw [glueDisorder_of_not_disjoint _ A _ _ I.1 I.2]
    split_ifs <;> simp [hI]
  have hcongr : ∀ m m' : ℕ, m = m' →
      (Measure.pi fun _ : Fin m => κ).map (fun z : Fin m → T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (z j).1) fun i => (z i.1).2 i.2) =
      (Measure.pi fun _ : Fin m' => κ).map (fun z : Fin m' → T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (z j).1) fun i => (z i.1).2 i.2) := by
    rintro _ _ rfl
    rfl
  exact hcongr _ _ hcard

end Fibre

end SpinGlasses

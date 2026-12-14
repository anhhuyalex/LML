/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsAverageMeasurability
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder

/-!
# The law of the magnetizations `v_ℓ` of the removed sites

The vector `v = (v_ℓ)_{ℓ ∈ A}` of Lemma 6.4.3 (the ratio (6.77) under the product of the marginals
of the Gibbs measure of the smaller system) is a function of the clause data `ω₁` of the clauses
meeting `A` and of the means `Y = (⟨σ_i⟩_-)` of the smaller system, which depend on the clauses
`ω₀` avoiding `A` only, namely `v_ℓ = w_ℓ(ω₁, Y)` (`removedSitesField`). Since the disorder of all
clauses is the independent pair `(ω₁, ω₀)`, the law of `v` is the image of `law(ω₁) ⊗ law(Y)`:
this is the "same law, other presentation" step before Talagrand's Proposition 6.4.4.

## Main declarations

* `SpinGlasses.map_pi_clauses_split`: the i.i.d. disorder of all clauses is the independent pair
  of the disorder of the clauses meeting `A` and that of the clauses avoiding `A` (relabelled as
  the clauses of the sites outside `A`), as a statement about measures.
* `SpinGlasses.map_tilted_dilutedEnergy_eq_spinLaw`: a marginal of the Gibbs measure is the spin
  law with the magnetization of the site.
* `SpinGlasses.map_pi_clauses_cavityRatio_eq`: the law of `v` over the disorder of all clauses.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3 and
  Proposition 6.4.4, (6.72)–(6.82).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Splitting the disorder along `A`, as measures.** The i.i.d. disorder of all clauses, read as
the pair of its restriction to the clauses meeting `A` and its restriction to the clauses avoiding
`A` (relabelled by `restrictClause`), has the product law. The measure-level form of
`integral_pi_clause_eq_integral_integral`. -/
theorem map_pi_clauses_split (p : ℕ) (A : Finset ι) {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map
        (fun ω => ((fun I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => ω I.1),
          fun J : {J : Finset {j // j ∉ A} // J.card = p} => ω (restrictClause A J))) =
      (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ).prod
        (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ) := by
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => μ)
    (fun I => Disjoint I.1 A)
  have h₂ := measurePreserving_piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
    Disjoint I.1 A} => μ) (restrictClauseEquiv p A)
  have h₃ := (MeasurePreserving.id (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.1 A} => μ)).prod
    (h₂.symm (MeasurableEquiv.piCongrLeft _ (restrictClauseEquiv p A)))
  have h := h₃.comp (Measure.measurePreserving_swap.comp h₁)
  have hfun : (fun ω : {I : Finset ι // I.card = p} → B =>
      ((fun I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => ω I.1),
          fun J : {J : Finset {j // j ∉ A} // J.card = p} => ω (restrictClause A J))) =
      Prod.map id (MeasurableEquiv.piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
        Disjoint I.1 A} => B) (restrictClauseEquiv p A)).symm ∘ Prod.swap ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => B)
          (fun I => Disjoint I.1 A)) := by
    funext ω
    refine Prod.ext rfl ?_
    funext J
    simp only [Function.comp_apply, Prod.map_snd]
    simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd, Equiv.piCongrLeft, restrictClauseEquiv_apply]
  rw [hfun]
  exact h.map_eq

section Law

variable {T : Type*} [MeasurableSpace T]

/-- A probability measure on the signs has a mean of absolute value at most one. -/
theorem abs_integral_units_le_one (m : Measure ℤˣ) [IsProbabilityMeasure m] :
    |∫ s, ((s : ℤ) : ℝ) ∂m| ≤ 1 := by
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∀ s : ℤˣ, |((s : ℤ) : ℝ)| = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  simp [this]

omit [MeasurableSpace T] in
/-- The marginal of the Gibbs measure of the small system at a site is the spin law with the
mean of the site. -/
theorem map_tilted_dilutedEnergy_eq_spinLaw (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (ω₀ : {J : Finset ι // J.card = p} → ℕ × (ℕ → T)) (k : ι) :
    ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))).map (fun σ => σ k) =
      spinLaw[∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))] := by
  set G := (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
    (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted Integrable.of_finite
  have hm : IsProbabilityMeasure (G.map fun σ : ι → ℤˣ => σ k) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 hGp
  rw [eq_spinLaw_integral (G.map fun σ : ι → ℤˣ => σ k)]
  have hmean : ∫ s, ((s : ℤ) : ℝ) ∂(G.map fun σ : ι → ℤˣ => σ k) = ∫ σ, ((σ k : ℤ) : ℝ) ∂G :=
    integral_map (measurable_pi_apply k : Measurable fun σ : ι → ℤˣ => σ k).aemeasurable
    (measurable_of_finite (fun s : ℤˣ => ((s : ℤ) : ℝ))).aestronglyMeasurable
  rw [hmean]

omit [MeasurableSpace T] in
/-- The magnetization of a site under the Gibbs measure of the small system is at most one. -/
theorem abs_integral_tilted_dilutedEnergy_le_one (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (ω₀ : {J : Finset ι // J.card = p} → ℕ × (ℕ → T)) (k : ι) :
    |∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))| ≤ 1 := by
  have hGp : IsProbabilityMeasure ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∀ σ : ι → ℤˣ, |((σ k : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (σ k) with h | h <;> simp [h]
  simp [this]

omit [MeasurableSpace T] in
/-- **`v_ℓ = w_ℓ(ω₁, Y)` pointwise (6.77), (6.82).** The ratio under the product of the marginals of
the Gibbs measure of the smaller system is `removedSitesField` evaluated at the magnetizations of
the smaller system. -/
theorem cavityRatio_marginals_eq_removedSitesField (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (A : Finset ι) (d : ℕ × (ℕ → T)) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    (fun ℓ : {j // ¬ j ∉ A} => cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (ω I).1)
      (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) =
      fun ℓ => removedSitesField p θ A d (fun I => ω I.1) (fun k => ∫ σ, ((σ k : ℤ) : ℝ) ∂
        (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))) ℓ := by
  funext ℓ
  simp only [removedSitesField]
  have hmarg : (fun k : {j // j ∉ A} =>
      ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) =
      fun k => spinLaw[max (-1) (min 1 (∫ σ, ((σ k : ℤ) : ℝ) ∂
        (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))))] := by
    funext k
    rw [map_tilted_dilutedEnergy_eq_spinLaw]
    have hb := abs_le.1 (abs_integral_tilted_dilutedEnergy_le_one p
      (θ := θ) (fun I => ω (restrictClause A I)) k)
    rw [min_eq_right hb.2, max_eq_right hb.1]
  rw [hmarg]
  refine cavityRatio_congr p θ A _ (fun I hI => ?_) (fun I hI k _ => ?_) _
  · simp [glueDisorder_of_not_disjoint p A _ _ I hI]
  · simp [glueDisorder_of_not_disjoint p A _ _ I hI]

/-- The vector `v` of Lemma 6.4.3 is measurable in the disorder of all clauses. -/
theorem measurable_cavityRatio_marginals (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T)) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      fun ℓ : {j // ¬ j ∉ A} => cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (ω I).1)
        (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
          ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := by
  rw [funext fun ω => cavityRatio_marginals_eq_removedSitesField (θ := θ) p A d ω]
  refine measurable_pi_iff.2 fun ℓ => ?_
  refine measurable_removedSitesField p hθm A d
    (ω₁ := fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun I => ω I.1)
    (fun I => measurable_pi_apply _)
    (X := fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun k : {j // j ∉ A} =>
      ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))) (fun k => ?_) ℓ
  exact (measurable_integral_tilted_dilutedEnergy (ι := {j // j ∉ A}) p hθm
    (f := fun σ => ((σ k : ℤ) : ℝ)) (measurable_of_finite _) _).comp
      (measurable_pi_iff.2 fun J => measurable_pi_apply _)

/-- **The law of the magnetizations `v` of the removed sites (6.77)–(6.82).** Under the i.i.d.
disorder of all clauses, the vector `ℓ ↦ ⟨Av ε_ℓ ℰ⟩_Y / ⟨Av ℰ⟩_Y` (the ratio under the product of
the marginals of the Gibbs measure of the smaller system) has the law of `w(ω₁, Y)`, with `ω₁` the
clause data of the clauses meeting `A` and `Y` the vector of magnetizations of the smaller system,
independent. -/
theorem map_pi_clauses_cavityRatio_eq (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T))
    (μ : Measure (ℕ × (ℕ → T))) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map
        (fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.2) (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) =
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ).prod
        ((Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ).map
          fun ω₀ k => ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
            uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)))).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) := by
  set Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} with hMm
  set Sm := {J : Finset {j // j ∉ A} // J.card = p} with hSm
  set Yf : (Sm → ℕ × (ℕ → T)) → {j // j ∉ A} → ℝ := fun ω₀ k => ∫ σ, ((σ k : ℤ) : ℝ) ∂
    (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) with hYf
  set g : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (Mm → ℕ × (ℕ → T)) × (Sm → ℕ × (ℕ → T)) :=
    fun ω => ((fun I : Mm => ω I.1), fun J : Sm => ω (restrictClause A J)) with hg
  have hgm : Measurable g := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun I => measurable_pi_apply _)
      (measurable_pi_iff.2 fun J => measurable_pi_apply _)
  have hYm : Measurable Yf := by
    refine measurable_pi_iff.2 fun k => ?_
    exact measurable_integral_tilted_dilutedEnergy (ι := {j // j ∉ A}) p hθm
      (f := fun σ => ((σ k : ℤ) : ℝ)) (measurable_of_finite _) _
  have hfm : Measurable fun z : (Mm → ℕ × (ℕ → T)) × ({j // j ∉ A} → ℝ) =>
      fun ℓ => removedSitesField p θ A d z.1 z.2 ℓ := by
    refine measurable_pi_iff.2 fun ℓ => ?_
    exact measurable_removedSitesField p hθm A d (ω₁ := fun z : (Mm → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → ℝ) => z.1) (fun I => (measurable_pi_apply I).comp measurable_fst)
      (X := fun z => z.2) (fun i => (measurable_pi_apply i).comp measurable_snd) ℓ
  have hpoint := fun ω => cavityRatio_marginals_eq_removedSitesField (θ := θ) p A d ω
  rw [funext hpoint]
  have h1 : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      fun ℓ : {j // ¬ j ∉ A} => removedSitesField p θ A d (g ω).1 (Yf (g ω).2) ℓ) =
      (fun z : (Mm → ℕ × (ℕ → T)) × ({j // j ∉ A} → ℝ) =>
        fun ℓ => removedSitesField p θ A d z.1 z.2 ℓ) ∘ Prod.map id Yf ∘ g := rfl
  have hsplit : (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map g =
      (Measure.pi fun _ : Mm => μ).prod (Measure.pi fun _ : Sm => μ) := map_pi_clauses_split p A μ
  rw [h1, ← Measure.map_map hfm ((measurable_id.prodMap hYm).comp hgm),
    ← Measure.map_map (measurable_id.prodMap hYm) hgm, hsplit,
    ← Measure.map_prod_map _ _ measurable_id hYm, Measure.map_id]

end Law

end SpinGlasses

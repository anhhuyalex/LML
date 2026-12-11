/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityMeansApproximation
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.SigmaFinRange
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteSpaceParametric
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralSplitExceptional
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.BlockCountEvents
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites

/-!
# Lemma 6.4.3 for the full disorder: the magnetizations of the removed sites

For a set `A` of removed sites and `ℓ ∈ A`, the magnetization `⟨σ_ℓ⟩` is the ratio (6.77) of
averages over the Gibbs measure of the system on the sites outside `A`; replacing that Gibbs measure
by the product of its marginals gives the quantity `v_ℓ` of Lemma 6.4.3. `cavityRatio` is that ratio
under an arbitrary measure `μ` on the configurations outside `A`.

## Main declarations

* `SpinGlasses.cavityRatio`: the ratio `⟨Av ε_ℓ ℰ⟩_μ / ⟨Av ℰ⟩_μ`, `ℰ = exp E_cav`.
* `SpinGlasses.integral_tilted_dilutedEnergy_eq_cavityRatio`: `⟨σ_ℓ⟩ = cavityRatio` under the Gibbs
  measure of the smaller system.
* `SpinGlasses.exists_integral_abs_cavityRatio_sub_le`: the core of Lemma 6.4.3 for `cavityRatio`.
* `SpinGlasses.glueDisorder`, `SpinGlasses.removedSitesBad`: the disorder split along `A` and the
  rare event `Ω` (6.78).
* `SpinGlasses.exists_integral_abs_tilted_sub_cavityRatio_le`: Lemma 6.4.3 for the full disorder.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.72)–(6.81).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₂

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The ratio (6.77) under a measure `μ` on the sites outside `A`.** For counts `r` and
parameters `t`, `⟨Av ε_ℓ ℰ⟩_μ / ⟨Av ℰ⟩_μ`, where `Av` is the uniform average over the spins `ε` of
the sites of `A`, `⟨·⟩_μ` the average over the configuration `ρ` of the other sites against `μ`, and
`ℰ = exp E_cav` the exponential of the energy of the clauses meeting `A` evaluated at the glued
configuration. -/
noncomputable def cavityRatio (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι) {ℓ : ι}
    (hℓ : ℓ ∈ A) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (μ : Measure ({j // j ∉ A} → ℤˣ)) : ℝ :=
  (∫ ρ, ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) *
      exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) ∂μ) /
    (∫ ρ, ∫ ε, exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) ∂μ)

/-- **`⟨σ_ℓ⟩` is `cavityRatio` under the Gibbs measure of the smaller system (6.72).** -/
theorem integral_tilted_dilutedEnergy_eq_cavityRatio (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A) :
    ∫ σ, (((σ ℓ : ℤˣ) : ℤ) : ℝ)
        ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ r t) =
      cavityRatio p θ A hℓ r t
        ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A))) := by
  have hθm : ∀ t, Measurable (θ t) := fun t => measurable_of_finite _
  have h := integral_tilted_dilutedEnergy_eq_cavity_div p hθm hθ
    (uniformOn (Set.univ : Set ℤˣ)) r t A (f := fun σ => (((σ ℓ : ℤˣ) : ℤ) : ℝ))
    (measurable_of_finite _) (C := 1) (fun σ => by
      rcases Int.units_eq_one_or (σ ℓ) with h | h <;> simp [h])
  rw [h]
  simp only [cavityRatio, glue_apply_of_mem A _ _ hℓ]

omit [Fintype ι] in
/-- The cavity energy only sees the counts and parameters of the clauses that meet `A`. -/
theorem dilutedEnergy_cavity_congr [Fintype ι] (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ∀ k < r I, t I k = t' I k)
    (σ : ι → ℤˣ) :
    dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t σ =
      dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r' I) t' σ := by
  have hfun : (fun I : {I : Finset ι // I.card = p} => if Disjoint I.1 A then 0 else r I) =
      fun I => if Disjoint I.1 A then 0 else r' I := funext fun I => by
    by_cases h : Disjoint I.1 A
    · simp [h]
    · simp [h, hr I h]
  rw [hfun]
  refine dilutedEnergy_congr_param p θ _ (fun I k hk => ?_) σ
  by_cases h : Disjoint I.1 A
  · simp [h] at hk
  · simp only [h, ↓reduceIte] at hk
    exact ht I h k ((hr I h).symm ▸ hk)

/-- `cavityRatio` only depends on the counts and parameters of the clauses that meet `A`. -/
theorem cavityRatio_congr (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι) {ℓ : ι}
    (hℓ : ℓ ∈ A) {r r' : {I : Finset ι // I.card = p} → ℕ}
    {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ∀ k < r I, t I k = t' I k)
    (μ : Measure ({j // j ∉ A} → ℤˣ)) :
    cavityRatio p θ A hℓ r t μ = cavityRatio p θ A hℓ r' t' μ := by
  simp only [cavityRatio, dilutedEnergy_cavity_congr p θ A hr ht]

section Glue

variable {B : Type*}

/-- **Gluing the disorders** of the clauses that avoid `A` (relabelled as the clauses of the sites
outside `A`) and of the clauses that meet `A`: the disorder `ω₀` of the smaller system and the
clause data `ω₁` of the terms of `ℰ` give the disorder of all clauses (the splitting of
`integral_pi_clause_eq_integral_integral`). -/
noncomputable def glueDisorder (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → B) :
    {I : Finset ι // I.card = p} → B := fun I =>
  if h : Disjoint I.1 A then ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩

omit [Fintype ι] in
theorem glueDisorder_restrictClause (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → B) :
    glueDisorder p A ω₀ ω₁ ∘ restrictClause A = ω₀ :=
  funext fun J => dite_disjoint_restrictClause p A ω₀ ω₁ J

omit [Fintype ι] in
theorem glueDisorder_of_not_disjoint (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → B)
    (I : {I : Finset ι // I.card = p}) (h : ¬ Disjoint I.1 A) :
    glueDisorder p A ω₀ ω₁ I = ω₁ ⟨I, h⟩ := by
  simp [glueDisorder, h]

end Glue

/-- **The rare event `Ω`** (Talagrand (6.78)) in per-clause form: (a) a clause with two sites in `A`
carries a term, or (b) a clause meeting `A` carries two or more terms, or (c) two different clauses
meeting `A` carry terms and share a site outside `A`. -/
def removedSitesBad (p : ℕ) (A : Finset ι) :
    Set ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
  {ω | (∃ I, (ω I).1 ≠ 0 ∧ 2 ≤ #(I.1 ∩ A)) ∨ (∃ I, 2 ≤ (ω I).1 ∧ ¬ Disjoint I.1 A) ∨
    ∃ I I', I ≠ I' ∧ (ω I).1 ≠ 0 ∧ (ω I').1 ≠ 0 ∧ ¬ Disjoint I.1 A ∧
      ¬ Disjoint I'.1 A ∧ ¬ Disjoint (I.1 \ A) (I'.1 \ A)}

omit [Fintype ι] in
/-- The rare event only depends on the clauses that meet `A`. -/
theorem mem_removedSitesBad_congr (p : ℕ) (A : Finset ι)
    {ω ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)}
    (h : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ω I = ω' I) :
    ω ∈ removedSitesBad p A ↔ ω' ∈ removedSitesBad p A := by
  have hI : ∀ I : {I : Finset ι // I.card = p}, 2 ≤ #(I.1 ∩ A) → ¬ Disjoint I.1 A :=
      fun I h2 hd => by
    rw [Finset.disjoint_iff_inter_eq_empty] at hd
    simp [hd] at h2
  have key : ∀ ω ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A → ω I = ω' I) →
      ω ∈ removedSitesBad p A → ω' ∈ removedSitesBad p A := by
    intro ω ω' h hω
    rcases hω with ⟨I, h1, h2⟩ | ⟨I, h1, h2⟩ | ⟨I, I', h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨I, by rw [← h I (hI I h2)]; exact h1, h2⟩
    · exact Or.inr (Or.inl ⟨I, by rw [← h I h2]; exact h1, h2⟩)
    · exact Or.inr (Or.inr ⟨I, I', h1, by rw [← h I h4]; exact h2, by rw [← h I' h5]; exact h3,
        h4, h5, h6⟩)
  exact ⟨key ω ω' h, key ω' ω fun I hI => (h I hI).symm⟩

omit [Fintype ι] in
/-- Off the rare event, the blocks `I_j ∖ A` of the terms of the clauses meeting `A` are pairwise
disjoint, each of size `p - 1`. -/
theorem removedSitesBad_blocks (p : ℕ) (A : Finset ι)
    {ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)} (hω : ω ∉ removedSitesBad p A) :
    Pairwise (Function.onFun Disjoint fun j : (Σ I :
        {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (ω I.1).1) =>
      j.1.1.1.subtype (· ∉ A)) ∧
    ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (ω I.1).1),
      (j.1.1.1.subtype (· ∉ A)).card = p - 1 := by
  simp only [removedSitesBad, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not,
    not_le] at hω
  obtain ⟨ha, hb, hc⟩ := hω
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨I, hI⟩, a⟩ ⟨⟨I', hI'⟩, a'⟩ hne
    simp only [Function.onFun]
    by_cases hII : I = I'
    · subst hII
      exfalso
      have hr : 2 ≤ (ω I).1 := by
        have : a.1 ≠ a'.1 := fun h => hne (by
          have : a = a' := Fin.ext h
          subst this; rfl)
        have h1 : a.1 < (ω I).1 := a.2
        have h2 : a'.1 < (ω I).1 := a'.2
        omega
      exact hI (hb I hr)
    · have hr : (ω I).1 ≠ 0 := by have h1 : a.1 < (ω I).1 := a.2; omega
      have hr' : (ω I').1 ≠ 0 := by have h1 : a'.1 < (ω I').1 := a'.2; omega
      have hd := hc I I' hII hr hr' hI hI'
      rw [Finset.disjoint_left] at hd ⊢
      intro x hx hx'
      rw [Finset.mem_subtype] at hx hx'
      exact hd (Finset.mem_sdiff.2 ⟨hx, x.2⟩) (Finset.mem_sdiff.2 ⟨hx', x.2⟩)
  · rintro ⟨⟨I, hI⟩, a⟩
    have hr : (ω I).1 ≠ 0 := by have h1 : a.1 < (ω I).1 := a.2; omega
    have h2 := ha I hr
    have h1 : 0 < #(I.1 ∩ A) := Finset.card_pos.2 (by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hI (Finset.disjoint_iff_inter_eq_empty.2 h))
    have hsub : #(I.1.subtype (· ∉ A)) = #(I.1.filter (· ∉ A)) := Finset.card_subtype _ _
    have hsum := Finset.card_filter_add_card_filter_not (s := I.1) (fun x => x ∈ A)
    rw [Finset.filter_mem_eq_inter] at hsum
    have hp := I.2
    simp only [hsub]
    omega

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

/-- **`cavityRatio` is measurable in the disorder.** Let the counts `R ω` and parameters `Tt ω`
be measurable in `ω` and `μ ω` probability measures on the configurations outside `A`, with
`ω ↦ μ ω {ρ}` measurable. Then `ω ↦ cavityRatio (R ω) (Tt ω) (μ ω)` is measurable. -/
theorem measurable_cavityRatio (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    {R : Ω → {I : Finset ι // I.card = p} → ℕ} (hR : ∀ I, Measurable fun ω => R ω I)
    {Tt : Ω → {I : Finset ι // I.card = p} → ℕ → T} (hT : ∀ I k, Measurable fun ω => Tt ω I k)
    (μ : Ω → Measure ({j // j ∉ A} → ℤˣ)) [∀ ω, IsProbabilityMeasure (μ ω)]
    (hμ : ∀ ρ, Measurable fun ω => μ ω {ρ}) :
    Measurable fun ω => cavityRatio p θ A hℓ (R ω) (Tt ω) (μ ω) := by
  have hE : ∀ (ρ : {j // j ∉ A} → ℤˣ),
      Measurable fun z : Ω × ({j // ¬ j ∉ A} → ℤˣ) =>
        dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else R z.1 I) (Tt z.1)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, z.2)) := by
    intro ρ
    have hC : Measurable fun z : Ω × ({j // ¬ j ∉ A} → ℤˣ) =>
        (fun I : {I : Finset ι // I.card = p} => if Disjoint I.1 A then 0 else R z.1 I) := by
      refine measurable_pi_iff.2 fun I => ?_
      by_cases h : Disjoint I.1 A
      · simp [h]
      · simp only [h, ↓reduceIte]; exact (hR I).comp measurable_fst
    have hP : Measurable fun z : Ω × ({j // ¬ j ∉ A} → ℤˣ) => Tt z.1 :=
      measurable_pi_iff.2 fun I => measurable_pi_iff.2 fun k => (hT I k).comp measurable_fst
    have hG : Measurable fun z : Ω × ({j // ¬ j ∉ A} → ℤˣ) =>
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, z.2) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm.measurable.comp
        (measurable_const.prodMk measurable_snd)
    have key := measurable_dilutedEnergy_uncurry (ι := ι) (T := T) (X := ℤˣ) p hθ
    have hcomp := key.comp (hC.prodMk (hP.prodMk hG))
    exact hcomp
  have hs : Measurable fun ε : {j // ¬ j ∉ A} → ℤˣ => (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) :=
    measurable_of_finite _
  have hnum : ∀ ρ, Measurable fun ω => ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) *
      exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else R ω I) (Tt ω)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := fun ρ =>
    ((hs.comp (measurable_snd (α := Ω))).mul
      (measurable_exp.comp (hE ρ))).stronglyMeasurable.integral_prod_right'.measurable
  have hden : ∀ ρ, Measurable fun ω => ∫ ε,
      exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else R ω I) (Tt ω)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := fun ρ =>
    (measurable_exp.comp (hE ρ)).stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_integral_finite μ hμ _ hnum).div (measurable_integral_finite μ hμ _ hden)

end Measurability

/-- `|cavityRatio| ≤ 1`: the weights `exp E_cav` are positive and `|ε_ℓ| ≤ 1` (the integrals are
over finite spaces, so no integrability hypothesis is needed). -/
theorem abs_cavityRatio_le_one (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι) {ℓ : ι}
    (hℓ : ℓ ∈ A) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (μ : Measure ({j // j ∉ A} → ℤˣ))
    [IsFiniteMeasure μ] : |cavityRatio p θ A hℓ r t μ| ≤ 1 := by
  set η := Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)
  set E : ({j // j ∉ A} → ℤˣ) → ({j // ¬ j ∉ A} → ℤˣ) → ℝ := fun ρ ε =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
  have hs : ∀ ε : {j // ¬ j ∉ A} → ℤˣ, |(((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ)| ≤ 1 := fun ε => by
    rcases Int.units_eq_one_or (ε ⟨ℓ, not_not.2 hℓ⟩) with h | h <;> simp [h]
  have hin : ∀ ρ, |∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) * E ρ ε ∂η| ≤ ∫ ε, E ρ ε ∂η :=
    fun ρ => by
    refine (abs_integral_le_integral_abs).trans (integral_mono Integrable.of_finite
      Integrable.of_finite fun ε => ?_)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (hs ε)
  have hout : |∫ ρ, ∫ ε, (((ε ⟨ℓ, not_not.2 hℓ⟩ : ℤˣ) : ℤ) : ℝ) * E ρ ε ∂η ∂μ| ≤
      ∫ ρ, ∫ ε, E ρ ε ∂η ∂μ :=
    (abs_integral_le_integral_abs).trans
      (integral_mono Integrable.of_finite Integrable.of_finite hin)
  have hb : 0 ≤ ∫ ρ, ∫ ε, E ρ ε ∂η ∂μ :=
    integral_nonneg fun ρ => integral_nonneg fun ε => (exp_pos _).le
  simp only [cavityRatio]
  rw [abs_div, abs_of_nonneg hb]
  exact div_le_one_of_le₀ hout hb

omit [Fintype ι] in
/-- The rare event only depends on the counts of the clauses, so it is measurable. -/
theorem measurableSet_removedSitesBad [Finite ι] [MeasurableSpace T] (p : ℕ) (A : Finset ι) :
    MeasurableSet (removedSitesBad (T := T) p A) := by
  have := Fintype.ofFinite ι
  let S : Set ({I : Finset ι // I.card = p} → ℕ) :=
    {c | (∃ I : {I : Finset ι // I.card = p}, c I ≠ 0 ∧ 2 ≤ #(I.1 ∩ A)) ∨
      (∃ I : {I : Finset ι // I.card = p}, 2 ≤ c I ∧ ¬ Disjoint I.1 A) ∨
      ∃ I I' : {I : Finset ι // I.card = p}, I ≠ I' ∧ c I ≠ 0 ∧ c I' ≠ 0 ∧ ¬ Disjoint I.1 A ∧
        ¬ Disjoint I'.1 A ∧ ¬ Disjoint (I.1 \ A) (I'.1 \ A)}
  have hc : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun I => (ω I).1 :=
    measurable_pi_iff.2 fun I => measurable_fst.comp (measurable_pi_apply I)
  exact hc (MeasurableSet.of_discrete (s := S))


omit [Fintype ι] in
/-- Gluing the clause data of the meeting clauses with a constant is measurable. -/
theorem measurable_glueDisorder_const {B : Type*} [MeasurableSpace B] (p : ℕ) (A : Finset ι)
    (d : B) :
    Measurable (glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d)) := by
  refine measurable_pi_iff.2 fun I => ?_
  by_cases hI : Disjoint I.1 A
  · simp [glueDisorder, hI]
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact measurable_pi_apply _

omit [Fintype ι] in
/-- A glued disorder is in the rare event iff its meeting-clause part, extended by default values,
is. -/
theorem glueDisorder_mem_removedSitesBad_iff [MeasurableSpace T] (p : ℕ) (A : Finset ι)
    (d : ℕ × (ℕ → T)) (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) :
    glueDisorder p A ω₀ ω₁ ∈ removedSitesBad p A ↔
      glueDisorder p A (fun _ => d) ω₁ ∈ removedSitesBad p A :=
  mem_removedSitesBad_congr p A fun I hI => by
    rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI,
      glueDisorder_of_not_disjoint p A _ ω₁ I hI]

/-- **The rare event for the clauses meeting `A`.** Its probability for the i.i.d. clauses meeting
`A` (extended by default values) equals the probability of the rare event for all clauses. -/
theorem measure_glueDisorder_const_mem_removedSitesBad [MeasurableSpace T] (p : ℕ)
    (A : Finset ι) (μ : Measure (ℕ × (ℕ → T))) [IsProbabilityMeasure μ] (d : ℕ × (ℕ → T)) :
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ)
        ((glueDisorder p A (fun _ => d)) ⁻¹' removedSitesBad p A) =
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) (removedSitesBad p A) := by
  have hm := measurableSet_removedSitesBad (T := T) p A
  have hint : Integrable ((removedSitesBad (T := T) p A).indicator (fun _ => (1 : ℝ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) :=
    (integrable_const 1).indicator hm
  have h := integral_pi_clause_eq_integral_integral p A μ hint
  set Bad : Set ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) :=
    (glueDisorder p A (fun _ => d)) ⁻¹' removedSitesBad p A with hBad
  have hconst : ∀ (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)),
      ∫ ω₀, (removedSitesBad (T := T) p A).indicator (fun _ => (1 : ℝ)) (fun I =>
        if h : Disjoint I.1 A then ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩)
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ) =
      Bad.indicator (fun _ => (1 : ℝ)) ω₁ := fun ω₁ => by
    have : ∀ ω₀, (removedSitesBad (T := T) p A).indicator (fun _ => (1 : ℝ))
        (glueDisorder p A ω₀ ω₁) = Bad.indicator (fun _ => (1 : ℝ)) ω₁ := fun ω₀ => by
      have hiff := glueDisorder_mem_removedSitesBad_iff p A d ω₀ ω₁
      by_cases hb : ω₁ ∈ Bad
      · rw [Set.indicator_of_mem (hiff.2 hb), Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem (fun h => hb (hiff.1 h)), Set.indicator_of_notMem hb]
    exact (integral_congr_ae (ae_of_all _ fun ω₀ => this ω₀)).trans (by simp)
  simp only [hconst] at h
  have hme := measurable_glueDisorder_const p A d
  rw [integral_indicator_const _ hm, integral_indicator_const _ (hme hm : MeasurableSet Bad)] at h
  simp only [smul_eq_mul, mul_one, Measure.real] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h.symm

/-- **Splitting the disorder along `A` with an exceptional event.** Let `F ≥ 0` be a measurable
function of the clause data, bounded by `c`, whose average over the clauses avoiding `A` is at most
`h ω₁` for every clause data `ω₁` of the clauses meeting `A` outside a measurable exceptional set
`Bad`. Then `E F ≤ E h + c P(Bad)`. -/
theorem integral_le_integral_add_mul_measure_glue {B : Type*} [MeasurableSpace B] (p : ℕ)
    (A : Finset ι)
    (μ : Measure B) [IsProbabilityMeasure μ] (F : ({I : Finset ι // I.card = p} → B) → ℝ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hFm : Measurable F) {c : ℝ} (hFc : ∀ ω, F ω ≤ c)
    {Bad : Set ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → B)}
    (hBad : MeasurableSet Bad) {h : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} →
      B) → ℝ} (hh0 : ∀ ω₁, 0 ≤ h ω₁)
    (hhi : Integrable h (Measure.pi fun _ => μ))
    (hfh : ∀ ω₁ ∉ Bad, ∫ ω₀, F (glueDisorder p A ω₀ ω₁)
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ) ≤ h ω₁) :
    ∫ ω, F ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ) ≤
      ∫ ω₁, h ω₁ ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ)
        + c * (Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ)
          Bad).toReal := by
  have hint : Integrable F (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable c (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact hFc ω
  rw [integral_pi_clause_eq_integral_integral p A μ hint]
  refine integral_integral_le_integral_add_mul_measure
    (Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ))
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} => μ)
    (fun ω₁ ω₀ => F (glueDisorder p A ω₀ ω₁)) (fun ω₁ ω₀ => hF0 _) (fun ω₁ => ?_) hBad hh0 hhi hfh
  exact (integral_mono_of_nonneg (ae_of_all _ fun ω₀ => hF0 _) (integrable_const c)
    (ae_of_all _ fun ω₀ => hFc _)).trans (by simp)

/-- **Lemma 6.4.3, core, for `cavityRatio`.** Fix counts `r` and parameters `t` such that the blocks
`I_j ∖ A` of the terms of the clauses meeting `A` are pairwise disjoint of size `p - 1`. Then for
the random disorder `ω` of the nonempty system on the sites outside `A` (rate
`lam binom(N-k-1, p-1) ≤ γ₀`),
the ratio `u_ℓ` under the Gibbs measure `G ω` and the ratio `v_ℓ` under the product of the marginals
of `G ω` differ in expectation by at most `8 |R| (p-1)² K₀ / (N-k) ∑_j e^{2 S_j}` (`R` the
terms). -/
theorem exists_integral_abs_cavityRatio_sub_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι) [Nonempty {j // j ∉ A}]
        {ℓ : ι} (hℓ : ℓ ∈ A) (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T),
        Pairwise (Function.onFun Disjoint fun j : (Σ I :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) =>
            j.1.1.1.subtype (· ∉ A)) →
        (∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
          (j.1.1.1.subtype (· ∉ A)).card = p - 1) →
        ∫ ω, |cavityRatio p θ A hℓ r t ((Measure.pi fun _ : {j // j ∉ A} =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            cavityRatio p θ A hℓ r t (Measure.pi fun k : {j // j ∉ A} =>
              ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))).map
                  (fun σ => σ k))|
          ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
            Fin (r I.1)) * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card {j // j ∉ A} *
            ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              exp (2 * Sθ (t j.1.1 j.2)) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_abs_ratio_terms_sub_diag_le.{u, w₂} p γ₀
  refine ⟨K₀, fun {T} _ {θ} hθm {Sθ} hSm hθ ν _ hU h610 {ι} _ _ A _ {ℓ} hℓ lam hlam r t hJ hJc =>
    ?_⟩
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_))
    (hK₀ hθm hSm hθ ν hU h610 A hℓ lam hlam r t hJ hJc)
  simp only [cavityRatio, ← dilutedEnergy_cavity_eq_sum_terms]
  congr 2
  · congr 1
    · exact (integral_diag_pi _ (measurable_of_finite _).stronglyMeasurable).symm
    · exact (integral_diag_pi _ (measurable_of_finite _).stronglyMeasurable).symm

/-- **Lemma 6.4.3 (full disorder).** For `2 ≤ p < N`, a set `A` of `k < N` removed sites and
`ℓ ∈ A`, under (6.10) and with rate `γ = lam binom(N-1, p-1) ≤ γ₀`: the expected distance between
the magnetization `⟨σ_ℓ⟩` and the same ratio `v_ℓ` under the product of the marginals of the Gibbs
measure of the system on the other sites is at most
`K (kγ + (kγ)²) / (N - k) · E e^{2S} + 2 (k² (p-1) γ + k γ² + k² (p-1)² γ²) / (N - 1)`. -/
theorem exists_integral_abs_tilted_sub_cavityRatio_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι → ∀ {ℓ : ι} (hℓ : ℓ ∈ A) (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∫ ω, |(∫ σ, (((σ ℓ : ℤˣ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))|
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          K * ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_abs_cavityRatio_sub_le.{u, w₂} p γ₀
  refine ⟨8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0, by positivity, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hUi h610 ι _ _ A hkN hpN ℓ hℓ lam hlam
  -- abbreviations
  obtain ⟨G, hG⟩ : ∃ G : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
      Measure ({j // j ∉ A} → ℤˣ), ∀ ω, G ω = (Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ
          (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2)) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hG]
  obtain ⟨PM, hPM⟩ : ∃ PM : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
      Measure ({j // j ∉ A} → ℤˣ), ∀ ω, PM ω = Measure.pi fun k : {j // j ∉ A} =>
        (G ω).map (fun σ => σ k) := ⟨_, fun _ => rfl⟩
  simp only [← hPM]
  obtain ⟨U, hU⟩ : ∃ U : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ, ∀ ω, U ω =
      ∫ σ, (((σ ℓ : ℤˣ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) := ⟨_, fun _ => rfl⟩
  simp only [← hU]
  have hUG : ∀ ω, U ω = cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (G ω) :=
    fun ω => by
    rw [hU, hG]
    exact integral_tilted_dilutedEnergy_eq_cavityRatio p hθ (fun I => (ω I).1)
      (fun I => (ω I).2) A hℓ
  have hθm' : ∀ t, Measurable (θ t) := fun t => measurable_of_finite _
  have hprob : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => by
    rw [hG]
    exact isProbabilityMeasure_tilted_of_ae_le
      (measurable_dilutedEnergy p hθm' _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
  have hres : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ω ∘ restrictClause A := measurable_pi_iff.2 fun I => measurable_pi_apply _
  have hGmeas : ∀ s : Set ({j // j ∉ A} → ℤˣ), MeasurableSet s → Measurable fun ω => G ω s := by
    intro s hs
    have hz : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
        ({j // j ∉ A} → ℤˣ) =>
        ((fun J => (z.1 (restrictClause A J)).1, (fun J => (z.1 (restrictClause A J)).2, z.2)) :
          ({J : Finset {j // j ∉ A} // J.card = p} → ℕ) ×
            (({J : Finset {j // j ∉ A} // J.card = p} → ℕ → T) × ({j // j ∉ A} → ℤˣ))) :=
      (measurable_pi_iff.2 fun J => measurable_fst.comp ((measurable_pi_apply _).comp
        (measurable_fst))).prodMk ((measurable_pi_iff.2 fun J => measurable_snd.comp
          ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd)
    have he : Measurable (Function.uncurry fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
        (σ : {j // j ∉ A} → ℤˣ) => dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
          (fun J => (ω (restrictClause A J)).2) σ) :=
      (measurable_dilutedEnergy_uncurry (ι := {j // j ∉ A}) p hθm).comp hz
    have := (Measure.measurable_coe hs).comp (Measure.measurable_tilted
      (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) he)
    have hfun : (fun ω => G ω s) = (fun μ : Measure ({j // j ∉ A} → ℤˣ) => μ s) ∘ fun ω =>
        (Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted fun σ =>
          dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
            (fun J => (ω (restrictClause A J)).2) σ :=
      funext fun ω => by rw [Function.comp_apply, hG]
    rw [hfun]
    exact this
  have hprobPM : ∀ ω, IsProbabilityMeasure (PM ω) := fun ω => by
    have := hprob ω
    have : ∀ k, IsProbabilityMeasure ((G ω).map (fun σ : {j // j ∉ A} → ℤˣ => σ k)) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
    rw [hPM]; infer_instance
  have hRm : ∀ I, Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => (ω I).1 :=
    fun I => measurable_fst.comp (measurable_pi_apply I)
  have hTm : ∀ I k, Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => (ω I).2 k :=
    fun I k => (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply I))
  have hm1 : Measurable fun ω => cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2)
      (G ω) :=
    measurable_cavityRatio p hθm A hℓ hRm hTm G fun ρ => hGmeas {ρ} (measurableSet_singleton ρ)
  have hm2 : Measurable fun ω => cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2)
      (PM ω) :=
    measurable_cavityRatio p hθm A hℓ hRm hTm PM fun ρ => by
      simp only [hPM]
      exact measurable_pi_marginals_singleton G hGmeas ρ
  have hF0 : ∀ ω, 0 ≤ |cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (G ω) -
      cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (PM ω)| := fun ω => abs_nonneg _
  have hF2 : ∀ ω, |cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (G ω) -
      cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (PM ω)| ≤ 2 := fun ω => by
    have := hprob ω; have := hprobPM ω
    have h1 := abs_cavityRatio_le_one p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (G ω)
    have h2 := abs_cavityRatio_le_one p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (PM ω)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hFm : Measurable fun ω => |cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2)
      (G ω) - cavityRatio p θ A hℓ (fun I => (ω I).1) (fun I => (ω I).2) (PM ω)| :=
    continuous_abs.measurable.comp (hm1.sub hm2)
  simp only [hUG]
  -- the small system
  have hN : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hpos : 0 < Fintype.card {j // j ∉ A} := by rw [hN]; omega
  have : Nonempty {j // j ∉ A} := Fintype.card_pos_iff.1 hpos
  have hlam' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ lam.2) hlam
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  obtain ⟨d⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  set d' : ℕ × (ℕ → T) := (0, fun _ => d) with hd'
  have hg : Measurable fun t => exp (2 * Sθ t) := measurable_exp.comp (hSm.const_mul 2)
  have hgi : Integrable (fun t => exp (2 * Sθ t)) ν := by
    refine (integrable_exp_mul_of_integrable_mul_exp (c := 4) hSm.aemeasurable
      (ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => 1)) hUi).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (by nlinarith [(abs_nonneg _).trans (hθ t fun _ => 1)])
  -- the integrand `h` of the bound off the rare event
  set Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} with hMm
  set P₁ := Measure.pi (fun _ : Mm => (poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν)) with hP₁
  set C₁ : ℝ := 8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0 / ((Fintype.card ι : ℝ) - A.card) with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := by
      have : A.card < Fintype.card ι := hkN
      have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast this
      linarith
    positivity
  obtain ⟨hhi, hhint⟩ := integrable_and_integral_card_mul_sum_pi_poisson_infinitePi (M := Mm) ν
    (fun _ => lam) hg (fun t => (exp_pos _).le) hgi
  have hBadm : MeasurableSet ((glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      d')) ⁻¹' removedSitesBad p A) :=
    measurable_glueDisorder_const p A d' (measurableSet_removedSitesBad p A)
  have hfh : ∀ ω₁ ∉ (glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d')) ⁻¹'
      removedSitesBad p A, ∫ ω₀, |cavityRatio p θ A hℓ (fun I => (glueDisorder p A ω₀ ω₁ I).1)
        (fun I => (glueDisorder p A ω₀ ω₁ I).2) (G (glueDisorder p A ω₀ ω₁)) -
        cavityRatio p θ A hℓ (fun I => (glueDisorder p A ω₀ ω₁ I).1)
        (fun I => (glueDisorder p A ω₀ ω₁ I).2) (PM (glueDisorder p A ω₀ ω₁))|
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
        C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
          ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) := by
    intro ω₁ hnb
    set ωx := glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d') ω₁ with hωx
    have hωx' : ∀ I : Mm, ωx I.1 = ω₁ I := fun I => glueDisorder_of_not_disjoint p A _ ω₁ I.1 I.2
    obtain ⟨hJ, hJc⟩ := removedSitesBad_blocks p A (show ωx ∉ removedSitesBad p A from hnb)
    have core := hK₀ hθm hSm hθ ν hUi h610 A hℓ lam hlam' (fun I => (ωx I).1) (fun I => (ωx I).2)
      hJ hJc
    have hint_eq : ∀ ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T),
        |cavityRatio p θ A hℓ (fun I => (glueDisorder p A ω₀ ω₁ I).1)
          (fun I => (glueDisorder p A ω₀ ω₁ I).2) (G (glueDisorder p A ω₀ ω₁)) -
        cavityRatio p θ A hℓ (fun I => (glueDisorder p A ω₀ ω₁ I).1)
          (fun I => (glueDisorder p A ω₀ ω₁ I).2) (PM (glueDisorder p A ω₀ ω₁))| =
        |cavityRatio p θ A hℓ (fun I => (ωx I).1) (fun I => (ωx I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))) -
        cavityRatio p θ A hℓ (fun I => (ωx I).1) (fun I => (ωx I).2)
          (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))).map
                (fun σ => σ k))| := by
      intro ω₀
      have hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A →
          (glueDisorder p A ω₀ ω₁ I).1 = (ωx I).1 := fun I hI => by
        rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI, hωx' ⟨I, hI⟩]
      have ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A →
          ∀ k < (glueDisorder p A ω₀ ω₁ I).1, (glueDisorder p A ω₀ ω₁ I).2 k = (ωx I).2 k :=
        fun I hI k _ => by
        rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI, hωx' ⟨I, hI⟩]
      have hres : ∀ (f : ℕ × (ℕ → T) → ℕ) , (fun I => f (glueDisorder p A ω₀ ω₁
          (restrictClause A I))) = fun I => f (ω₀ I) := fun f => funext fun I => by
        have := congrFun (glueDisorder_restrictClause p A ω₀ ω₁) I
        simp only [Function.comp_apply] at this
        rw [this]
      have hres2 : (fun I => (glueDisorder p A ω₀ ω₁ (restrictClause A I)).2) =
          fun I => (ω₀ I).2 := funext fun I => by
        have := congrFun (glueDisorder_restrictClause p A ω₀ ω₁) I
        simp only [Function.comp_apply] at this
        rw [this]
      have hGg : G (glueDisorder p A ω₀ ω₁) = (Measure.pi fun _ : {j // j ∉ A} =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) := by
        rw [hG, hres Prod.fst, hres2]
      rw [hPM, hGg, cavityRatio_congr p θ A hℓ hr ht, cavityRatio_congr p θ A hℓ hr ht]
    simp only [hint_eq]
    refine core.trans ?_
    have hcard : Fintype.card (Σ I : Mm, Fin ((fun I => (ωx I).1) I.1)) = ∑ I : Mm, (ω₁ I).1 := by
      rw [Fintype.card_sigma_fin (fun I : Mm => (ωx I.1).1)]
      exact sum_congr rfl fun I _ => by rw [hωx' I]
    have hsum : ∑ j : (Σ I : Mm, Fin ((fun I => (ωx I).1) I.1)),
        exp (2 * Sθ ((fun I => (ωx I).2) j.1.1 j.2)) =
        ∑ I : Mm, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k)) := by
      rw [Finset.sum_sigma_fin_eq_sum_range (fun I : Mm => (ωx I.1).1)
        (fun I k => exp (2 * Sθ ((ωx I.1).2 k)))]
      exact sum_congr rfl fun I _ => by rw [hωx' I]
    rw [hcard, hsum, hN, hC₁]
    have hS0 : 0 ≤ ∑ I : Mm, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k)) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
    have hk : ((Fintype.card ι - A.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - A.card := by
      rw [Nat.cast_sub hkN.le]
    rw [hk]
    have hRS : 0 ≤ (∑ I : Mm, (ω₁ I).1 : ℕ) * ∑ I : Mm, ∑ k ∈ range (ω₁ I).1,
        exp (2 * Sθ ((ω₁ I).2 k)) := mul_nonneg (Nat.cast_nonneg _) hS0
    calc _ = (8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀ / ((Fintype.card ι : ℝ) - A.card)) *
          (((∑ I : Mm, (ω₁ I).1 : ℕ) : ℝ) * ∑ I : Mm, ∑ k ∈ range (ω₁ I).1,
            exp (2 * Sθ ((ω₁ I).2 k))) := by push_cast; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hRS
        have hD : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - A.card := by
          have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast hkN
          linarith
        have hmax : K₀ ≤ max K₀ 0 := le_max_left _ _
        have hm0 : (0 : ℝ) ≤ 8 * ((p - 1 : ℕ) : ℝ) ^ 2 := by positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hm0) hD
  have hmain := integral_le_integral_add_mul_measure_glue p A
    ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) _ hF0 hFm hF2 hBadm
    (h := fun ω₁ => C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
          ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))))
    (fun ω₁ => mul_nonneg hC₁0 (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le))) (hhi.const_mul C₁) hfh
  refine hmain.trans ?_
  set γ : ℝ := (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hΛ : ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ≤ A.card * γ := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]
    have := card_filter_not_disjoint_le p A
    have h2 : ((#{I : {I : Finset ι // I.card = p} | ¬ Disjoint I.1 A} : ℕ) : ℝ) ≤
        A.card * ((Fintype.card ι - 1).choose (p - 1) : ℕ) := by exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_right h2 (NNReal.coe_nonneg lam)
    calc _ ≤ _ := h3
      _ = A.card * γ := by rw [hγ]; ring
  have hΛ0 : (0 : ℝ) ≤ ((∑ _ : Mm, lam : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hint : ∫ ω₁, C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
      ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) ∂P₁ =
      C₁ * ((((∑ _ : Mm, lam : ℝ≥0) : ℝ) + ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) := by
    rw [integral_const_mul]; congr 1
  have hbad : (P₁ ((glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d')) ⁻¹'
      removedSitesBad p A)) = (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A) :=
    measure_glueDisorder_const_mem_removedSitesBad p A _ d'
  have hbound := measure_removedSites_bad_le ν p A lam hp hpN
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (p : ℝ) < Fintype.card ι := by exact_mod_cast hpN
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hNk : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := by
    have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast hkN
    linarith
  set Pb := ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A)).toReal
    with hPb
  have hPb' : ((Fintype.card ι : ℝ) - 1) * Pb ≤ (A.card : ℝ) ^ 2 * (p - 1) * γ +
      A.card * γ ^ 2 + (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * γ ^ 2 := by
    have h1 := ENNReal.toReal_mono (by finiteness) hbound
    rw [ENNReal.toReal_mul] at h1
    have hc : (Fintype.card ι : ℝ) - 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ENNReal.toReal_natCast] at h1
    simp only [Nat.cast_mul, Nat.cast_pow, hp1] at h1
    convert h1 using 2
    exact hPb
  have hG0 : 0 ≤ ∫ t, exp (2 * Sθ t) ∂ν := integral_nonneg fun t => (exp_pos _).le
  rw [hbad, hint]
  have h1 : C₁ * ((((∑ _ : Mm, lam : ℝ≥0) : ℝ) + ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) ≤ C₁ * (((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) hG0) hC₁0
  have h2 : Pb ≤ ((A.card : ℝ) ^ 2 * (p - 1) * γ + A.card * γ ^ 2 +
      (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * γ ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]; linarith
  have h3 : C₁ * (((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) * ∫ t, exp (2 * Sθ t) ∂ν) =
      8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0 * ((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) /
        ((Fintype.card ι : ℝ) - A.card) * ∫ t, exp (2 * Sθ t) ∂ν := by
    rw [hC₁]; ring
  calc _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by rw [h3]; ring

end SpinGlasses

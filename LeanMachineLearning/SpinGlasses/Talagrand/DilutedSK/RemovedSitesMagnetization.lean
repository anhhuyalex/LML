/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityMeansApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteSpaceParametric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IntegralSplitExceptional
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.BlockCountEvents
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiDiagonal
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition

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
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) ∂μ) /
    (∫ ρ, ∫ ε, exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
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
    (measurable_of_finite _) (C := 1) fun σ => Int.abs_units_cast_le_one _
  rw [h]
  simp only [cavityRatio, piEquivPiSubtypeProd_symm_apply_of_mem A _ _ hℓ]

omit [Fintype ι] in
/-- The cavity energy only sees the counts and parameters of the clauses that meet `A`. -/
theorem dilutedEnergy_cavity_congr [Fintype ι] (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ∀ k < r I, t I k = t' I k)
    (σ : ι → ℤˣ) :
    dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ =
      dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r' I) t' σ :=
  dilutedEnergy_cavity_eq_of_meeting_eq A hr ht σ

/-- `cavityRatio` only depends on the counts and parameters of the clauses that meet `A`. -/
theorem cavityRatio_congr (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι) {ℓ : ι}
    (hℓ : ℓ ∈ A) {r r' : {I : Finset ι // I.card = p} → ℕ}
    {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ∀ k < r I, t I k = t' I k)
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
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) :
    {I : Finset ι // I.card = p} → B := fun I =>
  if h : Disjoint I.val A then ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩

omit [Fintype ι] in
/-- The glued disorder at a clause avoiding `A` is the disorder `ω₀` of the smaller system. -/
@[simp]
theorem glueDisorder_apply_restrictClause (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B)
    (J : {J : Finset {j // j ∉ A} // J.card = p}) :
    glueDisorder p A ω₀ ω₁ (restrictClause A J) = ω₀ J :=
  dite_disjoint_restrictClause p A ω₀ ω₁ J

omit [Fintype ι] in
theorem glueDisorder_restrictClause (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) :
    glueDisorder p A ω₀ ω₁ ∘ restrictClause A = ω₀ :=
  funext (glueDisorder_apply_restrictClause p A ω₀ ω₁)

omit [Fintype ι] in
/-- A function of the glued disorder, read on the clauses avoiding `A`, is the same function of
the disorder `ω₀` of the smaller system (for instance `f = Prod.fst` or `Prod.snd` on the pairs
`(number of terms, marks)`). -/
theorem glueDisorder_comp_restrictClause {C : Type*} (f : B → C) (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) :
    (fun I => f (glueDisorder p A ω₀ ω₁ I)) ∘ restrictClause A = fun J => f (ω₀ J) :=
  congrArg (f ∘ ·) (glueDisorder_restrictClause p A ω₀ ω₁)

omit [Fintype ι] in
/-- If two families of clause data for the clauses meeting `A` have the same values under `f`, for
instance the same counts, then so have the glued disorders. -/
theorem glueDisorder_comp_congr {C : Type*} (f : B → C) (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    {ω₁ ω₁' : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B}
    (h : ∀ I, f (ω₁ I) = f (ω₁' I)) :
    (fun I => f (glueDisorder p A ω₀ ω₁ I)) = fun I => f (glueDisorder p A ω₀ ω₁' I) := by
  funext I
  by_cases hI : Disjoint I.val A <;> simp [glueDisorder, hI, h]

omit [Fintype ι] in
theorem glueDisorder_of_not_disjoint (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B)
    (I : {I : Finset ι // I.card = p}) (h : ¬ Disjoint I.val A) :
    glueDisorder p A ω₀ ω₁ I = ω₁ ⟨I, h⟩ := by
  simp [glueDisorder, h]

/-- A sum over the terms of the clauses meeting `A` in terms of the clause data of these clauses. -/
theorem sum_terms_glueDisorder {M : Type*} [AddCommMonoid M] (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) (g : T → M) :
    ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
        Fin (glueDisorder p A ω₀ ω₁ I.val).1), g ((glueDisorder p A ω₀ ω₁ j.1.val).2 j.2) =
      ∑ I, ∑ k ∈ range (ω₁ I).1, g ((ω₁ I).2 k) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun I _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => g ((glueDisorder p A ω₀ ω₁ I.val).2 k)),
    glueDisorder_of_not_disjoint p A ω₀ ω₁ I.val I.property]

/-- The number of terms of the clauses meeting `A` in terms of the clause data of these clauses. -/
theorem card_terms_glueDisorder (p : ℕ) (A : Finset ι)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :
    Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      Fin (glueDisorder p A ω₀ ω₁ I.val).1) = ∑ I, (ω₁ I).1 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact sum_congr rfl fun I _ => by rw [glueDisorder_of_not_disjoint p A ω₀ ω₁ I.val I.property]

end Glue

/-- **The rare event `Ω`** (Talagrand (6.78)) in per-clause form: (a) a clause with two sites in `A`
carries a term, or (b) a clause meeting `A` carries two or more terms, or (c) two different clauses
meeting `A` carry terms and share a site outside `A`. -/
def removedSitesBad (p : ℕ) (A : Finset ι) :
    Set ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
  {ω | (∃ I, (ω I).1 ≠ 0 ∧ 2 ≤ #(I.val ∩ A)) ∨ (∃ I, 2 ≤ (ω I).1 ∧ ¬ Disjoint I.val A) ∨
    ∃ I I', I ≠ I' ∧ (ω I).1 ≠ 0 ∧ (ω I').1 ≠ 0 ∧ ¬ Disjoint I.val A ∧
      ¬ Disjoint I'.val A ∧ ¬ Disjoint (I.val \ A) (I'.val \ A)}

omit [Fintype ι] in
/-- The rare event only depends on the clauses that meet `A`. -/
theorem mem_removedSitesBad_congr (p : ℕ) (A : Finset ι)
    {ω ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)}
    (h : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ω I = ω' I) :
    ω ∈ removedSitesBad p A ↔ ω' ∈ removedSitesBad p A := by
  have hI : ∀ I : {I : Finset ι // I.card = p}, 2 ≤ #(I.val ∩ A) → ¬ Disjoint I.val A :=
      fun I h2 hd => by
    rw [Finset.disjoint_iff_inter_eq_empty] at hd
    simp [hd] at h2
  have key : ∀ ω ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val A → ω I = ω' I) →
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
        {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ω I.val).1) =>
      j.1.val.val.subtype (· ∉ A)) ∧
    ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ω I.val).1),
      (j.1.val.val.subtype (· ∉ A)).card = p - 1 := by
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
        have : a.val ≠ a'.val := fun h => hne (by
          have : a = a' := Fin.ext h
          subst this; rfl)
        have h1 : a.val < (ω I).1 := a.isLt
        have h2 : a'.val < (ω I).1 := a'.isLt
        omega
      exact hI (hb I hr)
    · have hr : (ω I).1 ≠ 0 := by have h1 : a.val < (ω I).1 := a.isLt; omega
      have hr' : (ω I').1 ≠ 0 := by have h1 : a'.val < (ω I').1 := a'.isLt; omega
      have hd := hc I I' hII hr hr' hI hI'
      rw [Finset.disjoint_left] at hd ⊢
      intro x hx hx'
      rw [Finset.mem_subtype] at hx hx'
      exact hd (Finset.mem_sdiff.2 ⟨hx, x.property⟩) (Finset.mem_sdiff.2 ⟨hx', x.property⟩)
  · rintro ⟨⟨I, hI⟩, a⟩
    have hr : (ω I).1 ≠ 0 := by have h1 : a.val < (ω I).1 := a.isLt; omega
    have h2 := ha I hr
    have h1 : 0 < #(I.val ∩ A) := Finset.card_pos.2 (by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      exact hI (Finset.disjoint_iff_inter_eq_empty.2 h))
    have hsub : #(I.val.subtype (· ∉ A)) = #(I.val.filter (· ∉ A)) := Finset.card_subtype _ _
    have hsum := Finset.card_filter_add_card_filter_not (s := I.val) (fun x => x ∈ A)
    rw [Finset.filter_mem_eq_inter] at hsum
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
        dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else R z.1 I) (Tt z.1)
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, z.2)) := by
    intro ρ
    have hC : Measurable fun z : Ω × ({j // ¬ j ∉ A} → ℤˣ) =>
        (fun I : {I : Finset ι // I.card = p} => if Disjoint I.val A then 0 else R z.1 I) := by
      refine measurable_pi_iff.2 fun I => ?_
      by_cases h : Disjoint I.val A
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
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else R ω I) (Tt ω)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := fun ρ =>
    ((hs.comp (measurable_snd (α := Ω))).mul
      (measurable_exp.comp (hE ρ))).stronglyMeasurable.integral_prod_right'.measurable
  have hden : ∀ ρ, Measurable fun ω => ∫ ε,
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else R ω I) (Tt ω)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε)))
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => uniformOn (Set.univ : Set ℤˣ)) := fun ρ =>
    (measurable_exp.comp (hE ρ)).stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_integral_finite μ hμ _ hnum).div (measurable_integral_finite μ hμ _ hden)

end Measurability

omit [Fintype ι] in
/-- The rare event only depends on the counts of the clauses, so it is measurable. -/
theorem measurableSet_removedSitesBad [Finite ι] [MeasurableSpace T] (p : ℕ) (A : Finset ι) :
    MeasurableSet (removedSitesBad (T := T) p A) := by
  have := Fintype.ofFinite ι
  let S : Set ({I : Finset ι // I.card = p} → ℕ) :=
    {c | (∃ I : {I : Finset ι // I.card = p}, c I ≠ 0 ∧ 2 ≤ #(I.val ∩ A)) ∨
      (∃ I : {I : Finset ι // I.card = p}, 2 ≤ c I ∧ ¬ Disjoint I.val A) ∨
      ∃ I I' : {I : Finset ι // I.card = p}, I ≠ I' ∧ c I ≠ 0 ∧ c I' ≠ 0 ∧ ¬ Disjoint I.val A ∧
        ¬ Disjoint I'.val A ∧ ¬ Disjoint (I.val \ A) (I'.val \ A)}
  have hc : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun I => (ω I).1 :=
    measurable_pi_iff.2 fun I => measurable_fst.comp (measurable_pi_apply I)
  exact hc (MeasurableSet.of_discrete (s := S))

omit [Fintype ι] in
/-- The glued disorder depends measurably on its two parts. -/
theorem measurable_glueDisorder {B : Type*} [MeasurableSpace B] (p : ℕ) (A : Finset ι) :
    Measurable fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B) ×
        ({J : Finset {j // j ∉ A} // J.card = p} → B) => glueDisorder p A z.2 z.1 := by
  refine measurable_pi_iff.2 fun I => ?_
  by_cases hI : Disjoint I.val A
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst

omit [Fintype ι] in
/-- Gluing the clause data of the meeting clauses with a constant is measurable. -/
theorem measurable_glueDisorder_const {B : Type*} [MeasurableSpace B] (p : ℕ) (A : Finset ι)
    (d : B) :
    Measurable (glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d)) :=
  (measurable_glueDisorder p A).comp (f := fun ω₁ => (ω₁, fun _ => d))
    (measurable_id.prodMk measurable_const)

omit [Fintype ι] in
/-- A glued disorder is in the rare event iff its meeting-clause part, extended by default values,
is. -/
theorem glueDisorder_mem_removedSitesBad_iff (p : ℕ) (A : Finset ι)
    (d : ℕ × (ℕ → T)) (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :
    glueDisorder p A ω₀ ω₁ ∈ removedSitesBad p A ↔
      glueDisorder p A (fun _ => d) ω₁ ∈ removedSitesBad p A :=
  mem_removedSitesBad_congr p A fun I hI => by
    rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI,
      glueDisorder_of_not_disjoint p A _ ω₁ I hI]

/-- **The rare event for the clauses meeting `A`.** Its probability for the i.i.d. clauses meeting
`A` (extended by default values) equals the probability of the rare event for all clauses. -/
theorem measure_glueDisorder_const_mem_removedSitesBad [MeasurableSpace T] (p : ℕ)
    (A : Finset ι) (μ : Measure (ℕ × (ℕ → T))) [IsProbabilityMeasure μ] (d : ℕ × (ℕ → T)) :
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ)
        ((glueDisorder p A (fun _ => d)) ⁻¹' removedSitesBad p A) =
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) (removedSitesBad p A) := by
  have hm := measurableSet_removedSitesBad (T := T) p A
  have hint : Integrable ((removedSitesBad (T := T) p A).indicator (fun _ => (1 : ℝ)))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) :=
    (integrable_const 1).indicator hm
  have h := integral_pi_clause_eq_integral_integral p A μ hint
  set Bad : Set ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :=
    (glueDisorder p A (fun _ => d)) ⁻¹' removedSitesBad p A with hBad
  have hconst : ∀ (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)),
      ∫ ω₀, (removedSitesBad (T := T) p A).indicator (fun _ => (1 : ℝ)) (fun I =>
        if h : Disjoint I.val A then ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩)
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
    {Bad : Set ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B)}
    (hBad : MeasurableSet Bad) {h : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      B) → ℝ} (hh0 : ∀ ω₁, 0 ≤ h ω₁)
    (hhi : Integrable h (Measure.pi fun _ => μ))
    (hfh : ∀ ω₁ ∉ Bad, ∫ ω₀, F (glueDisorder p A ω₀ ω₁)
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ) ≤ h ω₁) :
    ∫ ω, F ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ) ≤
      ∫ ω₁, h ω₁ ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ)
        + c * (Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ)
          Bad).toReal := by
  have hint : Integrable F (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable c (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact hFc ω
  rw [integral_pi_clause_eq_integral_integral p A μ hint]
  refine integral_integral_le_integral_add_mul_measure
    (Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ))
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ)
    (fun ω₁ ω₀ => F (glueDisorder p A ω₀ ω₁)) (ae_of_all _ fun ω₁ => ae_of_all _ fun ω₀ => hF0 _)
    (ae_of_all _ fun ω₁ => ?_) hBad (measure_ne_top _ _) (ae_of_all _ hh0) hhi (ae_of_all _ hfh)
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
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)) =>
            j.1.val.val.subtype (· ∉ A)) →
        (∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
          (j.1.val.val.subtype (· ∉ A)).card = p - 1) →
        ∫ ω, |cavityRatio p θ A hℓ r t ((Measure.pi fun _ : {j // j ∉ A} =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
            cavityRatio p θ A hℓ r t (Measure.pi fun k : {j // j ∉ A} =>
              ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))).map
                  (fun σ => σ k))|
          ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
            Fin (r I.val)) * (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card {j // j ∉ A} *
            ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              exp (2 * Sθ (t j.1.val j.2)) := by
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

end SpinGlasses

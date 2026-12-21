/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The diluted SK model: the disorder

The disorder of the diluted model is a family of i.i.d. random variables indexed by the clauses
(the `p`-subsets of the sites); in Section 6.2 the variable of a clause is its count and the
sequence of its parameters. This file provides the two facts about the disorder used by the cavity
method.

* Removing a set `A` of sites, the clauses that avoid `A` are the clauses of the remaining sites
  (`restrictClauseEquiv`), so the expectation over the disorder splits into the expectation over
  the clauses of the remaining sites and the expectation over the clauses that meet `A`
  (`integral_pi_clause_eq_integral_integral`).
* Unnormalized Gibbs integrals are measurable functions of the disorder
  (`measurable_integral_mul_exp_dilutedEnergy`).

## Main declarations

* `SpinGlasses.restrictClauseEquiv`
* `SpinGlasses.integral_pi_clause_eq_integral_integral`
* `SpinGlasses.dilutedDisorder`
* `SpinGlasses.measurable_dilutedEnergy_uncurry`, `SpinGlasses.measurable_dilutedEnergy_comp`,
  `SpinGlasses.measurable_dilutedEnergy_prod_disorder`
* `SpinGlasses.measurable_integral_mul_exp_dilutedEnergy`

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {ι : Type*} [LinearOrder ι]

/-- The clauses of the sites outside `A` are the clauses of all sites that avoid `A`. -/
noncomputable def restrictClauseEquiv (p : ℕ) (A : Finset ι) :
    {J : Finset {j // j ∉ A} // J.card = p} ≃
      {I : {I : Finset ι // I.card = p} // Disjoint I.val A} :=
  Equiv.ofBijective
    (fun J => ⟨restrictClause A J, (disjoint_iff_exists_restrictClause A _).2 ⟨J, rfl⟩⟩)
    ⟨fun _ _ h => restrictClause_injective A (congrArg Subtype.val h), fun I => by
      obtain ⟨J, hJ⟩ := (disjoint_iff_exists_restrictClause A I.val).1 I.property
      exact ⟨J, Subtype.ext hJ⟩⟩

theorem restrictClauseEquiv_apply (p : ℕ) (A : Finset ι)
    (J : {J : Finset {j // j ∉ A} // J.card = p}) :
    (restrictClauseEquiv p A J).val = restrictClause A J := rfl

/-- The inverse of `restrictClauseEquiv` on a restricted clause. -/
theorem restrictClauseEquiv_symm_apply (p : ℕ) (A : Finset ι)
    (J : {J : Finset {j // j ∉ A} // J.card = p}) (h : Disjoint (restrictClause A J).val A) :
    (restrictClauseEquiv p A).symm ⟨restrictClause A J, h⟩ = J := by
  rw [Equiv.symm_apply_eq]; rfl

/-- Gluing two disorders and restricting to the clauses avoiding `A` recovers the first. -/
theorem dite_disjoint_restrictClause (p : ℕ) (A : Finset ι) {B : Type*}
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → B)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → B)
    (J : {J : Finset {j // j ∉ A} // J.card = p}) :
    (fun I : {I : Finset ι // I.card = p} => if h : Disjoint I.val A then
      ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩) (restrictClause A J) = ω₀ J := by
  have h := (disjoint_iff_exists_restrictClause A (restrictClause A J)).2 ⟨J, rfl⟩
  simp only [h, ↓reduceDIte, restrictClauseEquiv_symm_apply]

/-- **Splitting the disorder along a set `A` of sites.** For a product measure indexed by the
clauses (i.i.d. random variables when `μ` is a probability measure), integrate first over the
clauses that avoid `A`, relabelled as the clauses of the sites outside `A`, and then over the
clauses that meet `A`. -/
theorem integral_pi_clause_eq_integral_integral [Fintype ι] (p : ℕ) (A : Finset ι) {B : Type*}
    [MeasurableSpace B] (μ : Measure B) [SigmaFinite μ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ({I : Finset ι // I.card = p} → B) → E}
    (hG : Integrable G (Measure.pi fun _ => μ)) :
    ∫ ω, G ω ∂Measure.pi (fun _ => μ) =
      ∫ ω₁, ∫ ω₀, G (fun I => if h : Disjoint I.val A then
          ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩)
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ)
        ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ) := by
  set e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => B)
    (fun I => Disjoint I.val A)
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : {I : Finset ι // I.card = p} => μ)
    (fun I => Disjoint I.val A)
  set e₂ := MeasurableEquiv.piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
    Disjoint I.val A} => B) (restrictClauseEquiv p A)
  have h₂ := measurePreserving_piCongrLeft (fun _ : {I : {I : Finset ι // I.card = p} //
    Disjoint I.val A} => μ) (restrictClauseEquiv p A)
  rw [← h₁.symm.integral_comp' (g := G)]
  have hint : Integrable (fun z => G (e₁.symm z)) _ :=
    (h₁.symm.integrable_comp_emb e₁.symm.measurableEmbedding).2 hG
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun ω₁ => ?_)
  simp only
  rw [← h₂.integral_comp' (g := fun x => G (e₁.symm (x, ω₁)))]
  refine integral_congr_ae (ae_of_all _ fun ω₀ => ?_)
  simp only
  congr 1
  funext I
  by_cases h : Disjoint I.val A
  · simp [e₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  · simp [e₁, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]

/-- The energy is jointly measurable in the counts, the parameters and the configuration. -/
theorem measurable_dilutedEnergy_uncurry [Fintype ι] {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable fun z : ({I : Finset ι // I.card = p} → ℕ) ×
        (({I : Finset ι // I.card = p} → ℕ → T) × (ι → X)) =>
      dilutedEnergy p θ z.1 z.2.1 z.2.2 := by
  refine measurable_from_prod_countable_right fun r => ?_
  simp only [dilutedEnergy]
  refine Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun k _ => ?_
  have hf : Measurable fun y : ({I : Finset ι // I.card = p} → ℕ → T) × (ι → X) =>
      (y.1 I k, y.2 ∘ I.val.orderEmbOfFin I.property) :=
    ((measurable_pi_apply k).comp ((measurable_pi_apply I).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp measurable_snd)
  exact hθ.comp hf

/-- **The law of the disorder of the diluted model** (Exercise 6.2.3): for each `p`-subset `I` of
the sites an independent pair of a `Po(lam)` number of terms and an i.i.d. sequence of term
parameters of law `ν`. -/
noncomputable def dilutedDisorder (ι : Type*) [Fintype ι] (p : ℕ) {T : Type*}
    [MeasurableSpace T] (ν : Measure T) (lam : ℝ≥0) :
    Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
  Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)

theorem dilutedDisorder_def (ι : Type*) [Fintype ι] (p : ℕ) {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (lam : ℝ≥0) :
    dilutedDisorder ι p ν lam =
      Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) :=
  rfl

instance {ι : Type*} [Fintype ι] {T : Type*} [MeasurableSpace T] (p : ℕ) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) : IsProbabilityMeasure (dilutedDisorder ι p ν lam) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))

/-- The energy is measurable in any parameter `z` on which the disorder and the configuration depend
measurably. -/
theorem measurable_dilutedEnergy_comp [Fintype ι] {T X Λ : Type*} [MeasurableSpace T]
    [MeasurableSpace X] [MeasurableSpace Λ] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ))
    {ω : Λ → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)} (hω : Measurable ω)
    {σ : Λ → ι → X} (hσ : Measurable σ) :
    Measurable fun z => dilutedEnergy p θ (fun I => (ω z I).1) (fun I => (ω z I).2) (σ z) := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have h := (measurable_dilutedEnergy_uncurry p hθ).comp
      ((measurable_pi_iff.2 fun I => measurable_fst.comp ((measurable_pi_apply I).comp hω)).prodMk
        ((measurable_pi_iff.2 fun I => measurable_snd.comp ((measurable_pi_apply I).comp hω)).prodMk
          hσ))
  exact h

/-- The energy of the diluted model is jointly measurable in the disorder `ω = (r, t)` and the
configuration. -/
theorem measurable_dilutedEnergy_prod_disorder [Fintype ι] {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) :
    Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → X) =>
      dilutedEnergy p θ (fun I => (z.1 I).1) (fun I => (z.1 I).2) z.2 :=
  measurable_dilutedEnergy_comp p hθ measurable_fst measurable_snd

/-- The unnormalized replica Gibbs integral of a strongly measurable function with values in a real
Banach space (`ℝ` for the book) is a strongly measurable function of the disorder. -/
theorem stronglyMeasurable_integral_smul_exp_dilutedEnergy [Fintype ι] {T X κ E : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {F : (ι → κ → X) → E} (hF : StronglyMeasurable F)
    (μ : Measure (ι → κ → X)) [SFinite μ] :
    StronglyMeasurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, Real.exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) • F σ ∂μ := by
  set Ω := {I : Finset ι // I.card = p} → ℕ × (ℕ → T)
  have hE : StronglyMeasurable fun z : Ω × (ι → κ → X) => Real.exp (∑ l, dilutedEnergy p θ
      (fun I => (z.1 I).1) (fun I => (z.1 I).2) fun j => z.2 j l) • F z.2 :=
    (Real.measurable_exp.comp (Finset.measurable_sum _
      fun l _ => measurable_dilutedEnergy_comp p hθ measurable_fst
        (measurable_pi_iff.2 fun j => (measurable_pi_apply l).comp
          ((measurable_pi_apply j).comp measurable_snd)))).stronglyMeasurable.smul
        (hF.comp_measurable measurable_snd)
  exact hE.integral_prod_right' (ν := μ)

/-- The unnormalized replica Gibbs integral is a measurable function of the disorder. -/
theorem measurable_integral_mul_exp_dilutedEnergy [Fintype ι] {T X κ : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [Fintype κ] (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθ : Measurable (Function.uncurry θ)) {F : (ι → κ → X) → ℝ} (hF : Measurable F)
    (μ : Measure (ι → κ → X)) [SFinite μ] :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ σ, F σ * Real.exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) ∂μ := by
  simpa only [smul_eq_mul, mul_comm] using
    (stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθ hF.stronglyMeasurable μ).measurable

end SpinGlasses

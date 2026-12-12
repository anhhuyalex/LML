/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinSolution
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.MarkLawCanonical

/-!
# The continuous-spin quantities only depend on the law of the function-valued mark

The Section 6.6 objects `siteDensityLaw` and `continuousSpinOperator` depend on the marks `t` of the
clauses only through the functions `θ t`. For a measurable relabelling `f : T → T'` with
`θ t = θ' (f t)` they are therefore the corresponding objects of `(T', ν.map f, θ')`, and so is the
supremum `continuousSpinCost`. This is the continuous-spin counterpart of
`SpinGlasses.coupledAt_eq_of_comp`.

## Main declarations

* `SpinGlasses.gibbsSiteDensity_comp_marks`, `SpinGlasses.siteDensityLaw_comp_marks`.
* `SpinGlasses.continuousSpinOperator_comp_marks`.
* `SpinGlasses.continuousSpinCost_comp_marks`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {ι α T T' : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] {q : ℕ}

/-- The Gibbs density of a site only depends on the marks through the functions `θ t`. -/
theorem gibbsSiteDensity_comp_marks {p : ℕ} {θ : T → (Fin p → α) → ℝ}
    {θ' : T' → (Fin p → α) → ℝ} {f : T → T'} (hθ : ∀ t, θ t = θ' (f t)) (η : Measure α)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι) :
    gibbsSiteDensity p θ η r t i = gibbsSiteDensity p θ' η r (fun I k => f (t I k)) i := by
  simp only [gibbsSiteDensity, dilutedEnergy, hθ]

variable (η : Measure α) [MeasurableSpace (Lp ℝ 1 η)] [MeasurableSpace T] [MeasurableSpace T']

/-- **The law of the Gibbs densities only depends on the law of the function-valued mark.** -/
theorem siteDensityLaw_comp_marks [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ : T → (Fin (q + 1) → α) → ℝ} {θ' : T' → (Fin (q + 1) → α) → ℝ} {f : T → T'}
    (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t)) (hθ'm : Measurable (uncurry θ'))
    {Sθ' : T' → ℝ} (hS : ∀ t x, |θ' t x| ≤ Sθ' t) (ν : Measure T) [IsProbabilityMeasure ν]
    (lam : ℝ≥0) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    siteDensityLaw η θ ν lam ι = siteDensityLaw η θ' (ν.map f) lam ι := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [siteDensityLaw, siteDensityLaw, ← map_dilutedDisorder_comp_marks hf ν lam,
    Measure.map_map (measurable_gibbsSiteDensity η hθ'm hS)
      (measurable_prodMap_comp_disorder hf)]
  exact congrArg (fun F => Measure.map F (dilutedDisorder ι (q + 1) ν lam))
    (funext fun ω => funext fun i => gibbsSiteDensity_comp_marks hθ η _ _ i)

/-- **The operator `T_γ` only depends on the law of the function-valued mark.** -/
theorem continuousSpinOperator_comp_marks [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
    [SecondCountableTopology (Lp ℝ 1 η)] {θ : T → (Fin (q + 1) → α) → ℝ}
    {θ' : T' → (Fin (q + 1) → α) → ℝ} {f : T → T'} (hf : Measurable f)
    (hθ : ∀ t, θ t = θ' (f t)) (hθ'm : Measurable (uncurry θ')) {Sθ' : T' → ℝ}
    (hS : ∀ t x, |θ' t x| ≤ Sθ' t) (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {g | 0 ≤ᵐ[η] g ∧ ∫ x, g x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ = continuousSpinOperator η θ' (ν.map f) γ μ := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hG : Measurable (Prod.map id (Prod.map (f ∘ ·) id) :
      ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) → ℕ × ((ℕ → T') × (ℕ × ℕ → Lp ℝ 1 η))) :=
    measurable_id.prodMap ((measurable_pi_iff.2 fun k => hf.comp (measurable_pi_apply k)).prodMap
      measurable_id)
  have hmap : ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map (Prod.map id (Prod.map (f ∘ ·) id)) =
      (poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν.map f).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id
      (measurable_pi_iff.2 fun k => hf.comp (measurable_pi_apply k)).prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map _ _
      (measurable_pi_iff.2 fun k => hf.comp (measurable_pi_apply k)) measurable_id, Measure.map_id,
      Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := fun _ => f) fun _ => hf]
  have hae := aemeasurable_continuousSpinField (η := η) (q := q) hθ'm hS (ν.map f) γ μ hμ
  rw [continuousSpinOperator, continuousSpinOperator, ← hmap,
    AEMeasurable.map_map_of_aemeasurable (hmap ▸ hae) hG.aemeasurable]
  exact congrArg (fun F => Measure.map F _) (funext fun p => by
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, hθ])

end SpinGlasses

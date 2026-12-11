/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesTermsDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinFixedPoints
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSitesCoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesCountsMixture
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesClauseCount
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostFibres
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums

/-!
# Continuous Proposition 6.4.6: the removed-site densities are close to the cavity operator

For continuous spins, the law of the densities `(w_ℓ)_{ℓ ∈ A}` of the removed sites, for
independent cavity densities of law `μ`, is within transport cost
`4 k² q γ / N + 2 k P(Ω)` of the product of `k` copies of the cavity operator `T_γ μ`
(Talagrand's Proposition 6.4.6, transposed to continuous spins). The proof follows the Ising one
(`transportCost_removedSitesField_le_cavityOperator`): couple the clause counts, couple the fields
on the good fibres through `termsDensityField`, and sum with the Poisson mean coupling.

## Main results

* `SpinGlasses.transportCost_removedSitesDensity_le_pi_operator`: first estimate (cost at most
  `2 |A| P(Ω)` to the product of the operators `T_γ'`),
* `SpinGlasses.transportCost_removedSitesDensity_le_cavityOperator`: the continuous
  Proposition 6.4.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal NNReal SpinGlasses

namespace SpinGlasses

variable {ι T α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] [MeasurableSpace T]
  {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

omit [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] in
/-- The field with clipped cavity densities is the field of the terms `j < r`. -/
theorem fieldAt_clip_eq_termsDensityField (r : ℕ) (t : ℕ → T) (X : ℕ × ℕ → Lp ℝ 1 η) :
    fieldAt[η, θ, q, r, t, fun i => clipDensity η (X i)] =
      termsDensityField η θ (F := Fin r) (fun j => t j) fun i => X (i.1, i.2) := rfl

omit [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] in
/-- The operator `T_γ` is the law of the field with clipped cavity densities. -/
theorem continuousSpinOperator_eq_map_clip
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ] (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        (fun p => fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)]) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ hCm hμ
  rw [continuousSpinOperator]
  refine Measure.map_congr ?_
  filter_upwards [hae] with p hp
  have : ∀ i, clipDensity η (p.2.2 i) = p.2.2 i := fun i => clipDensity_of_mem (hp i)
  simp only [this]

/-- The field with clipped cavity densities is measurable in the counts, marks and densities. -/
theorem measurable_fieldAt_clip (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) :
    Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)] := by
  refine measurable_from_prod_countable_right fun r => ?_
  have h := measurable_termsDensityField η hθm hθ (F := Fin r)
    (Ω := (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) (t := fun z j => z.1 j) (X := fun z i => z.2 (i.1, i.2))
    (by fun_prop) (by fun_prop)
  exact h

/-- **The product of the operators `T_γ` over a finite set of sites as one image.** -/
theorem pi_continuousSpinOperator_eq_map [MeasurableSpace.CountablyGenerated α]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (γ : ℝ≥0) (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) {L : Type*} [Fintype L] :
    Measure.pi (fun _ : L => continuousSpinOperator η θ ν γ μ) =
      ((Measure.pi fun _ : L => poissonMeasure γ).prod
        (Measure.pi fun _ : L => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        (fun z (ℓ : L) => fieldAt[η, θ, q, z.1 ℓ, (z.2 ℓ).1,
          fun i => clipDensity η ((z.2 ℓ).2 i)]) := by
  have hm := measurable_fieldAt_clip η hθm hθ (T := T)
  have hop := continuousSpinOperator_eq_map_clip η (θ := θ) ν γ μ hμ
  simp only [hop]
  have h1 := Measure.pi_map_pi (μ := fun _ : L => (poissonMeasure γ).prod
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
    (f := fun _ => fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)])
    (fun _ => hm.aemeasurable)
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℕ ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) L
    (fun _ => poissonMeasure γ) (fun _ => (Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ))).symm
  have hz : (fun (z : (L → ℕ) × (L → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) (ℓ : L) =>
      fieldAt[η, θ, q, z.1 ℓ, (z.2 ℓ).1, fun i => clipDensity η ((z.2 ℓ).2 i)]) =
      (fun (x : L → ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) (ℓ : L) =>
        fieldAt[η, θ, q, (x ℓ).1, (x ℓ).2.1, fun i => clipDensity η ((x ℓ).2.2 i)]) ∘
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℕ ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) L).symm :=
    rfl
  have hmz : Measurable fun (x : L → ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) (ℓ : L) =>
      fieldAt[η, θ, q, (x ℓ).1, (x ℓ).2.1, fun i => clipDensity η ((x ℓ).2.2 i)] :=
    measurable_pi_iff.2 fun ℓ => hm.comp (measurable_pi_apply ℓ)
  rw [hz, ← Measure.map_map hmz (MeasurableEquiv.measurable _), h2.map_eq]
  exact h1.symm

/-- `w` is a measurable function of the counts, the marks and the means. -/
theorem measurable_removedSitesDensity_counts (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T)) :
    Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} →
      ℕ) × (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) => fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity (q + 1) θ η A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hω : Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) ×
      (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) =>
      (fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        ((p.1 I, fun a => p.2.1 (I, a)) : ℕ × (ℕ → T))) :=
    measurable_pi_iff.2 fun I => ((measurable_pi_apply I).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (I, a)).comp
        (measurable_fst.comp measurable_snd))
  exact measurable_removedSitesDensity η A d hθm hθ hω (measurable_snd.comp measurable_snd) ℓ

/-- **The law of `w` as a mixture over the counts.** With the clause data of the clauses meeting
`A` written as counts `n` and a mark array `τ` indexed by the clause and the term, the law of
`w(z, Y)` under `(⊗_I Po(lam) ⊗ ν^ℕ) ⊗ ρY` is the image of `Po(lam)^⊗ ⊗ (ν^{⊗} ⊗ ρY)`. -/
theorem map_pi_clauses_prod_eq_map_counts_density (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T)) (lam : ℝ≥0)
    (ν : Measure T) [IsProbabilityMeasure ν] (ρY : Measure ({j // j ∉ A} → Lp ℝ 1 η))
    [IsProbabilityMeasure ρY] :
    (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod ρY).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        poissonMeasure lam).prod ((Measure.infinitePi fun _ :
          {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ => ν).prod ρY)).map
        fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ := by
  set P₁ : Measure ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) :=
    Measure.pi fun _ => poissonMeasure lam with hP₁
  set P₂ : Measure ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) :=
    Measure.infinitePi fun _ => ν with hP₂
  set reg : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) ×
      ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) →
      {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T) :=
    fun z I => (z.1 I, fun j => z.2 (I, j)) with hreg
  have hmap : (P₁.prod P₂).map reg = Measure.pi fun _ :
      {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) :=
    Measure.map_pi_prod_infinitePi_curry_general (K := ℕ) (poissonMeasure lam) ν
  have hregm : Measurable reg := by
    refine measurable_pi_iff.2 fun I => ?_
    exact ((measurable_pi_apply I).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun j => (measurable_pi_apply (I, j)).comp measurable_snd)
  have hG : Measurable fun z : (({I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η)) =>
        fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ := by
    refine measurable_pi_iff.2 fun ℓ => ?_
    exact measurable_removedSitesDensity η A d hθm hθ (Ω := ({I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η))
      (ω₁ := fun z => z.1) measurable_fst (X := fun z => z.2) measurable_snd ℓ
  have h1 : (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod ρY =
      ((P₁.prod P₂).prod ρY).map (Prod.map reg id) := by
    rw [← Measure.map_prod_map _ _ hregm measurable_id, Measure.map_id, hmap]
  have h2 := (measurePreserving_prodAssoc P₁ P₂ ρY).map_eq
  have hGm := measurable_removedSitesDensity_counts η hθm hθ A d
  rw [h1, Measure.map_map hG (hregm.prodMap measurable_id), ← h2,
    Measure.map_map hGm (MeasurableEquiv.measurable _)]
  rfl


/-- **The product of the operators as a mixture over the counts.** If every removed site `ℓ` is read
by clauses of total rate `∑_{I ∩ A = {ℓ}} lam = γ'`, the product `T_{γ'}μ ⊗ ⋯ ⊗ T_{γ'}μ` is the
image, under the independent counts `n_I ~ Po(lam)` of the clauses meeting `A`, of the fields with
`∑_{I ∩ A = {ℓ}} n_I` terms and independent arrays (the counts of the groups are independent and
Poisson, and the groups `I ∩ A = {ℓ}` are disjoint). -/
theorem pi_continuousSpinOperator_eq_map_counts [MeasurableSpace.CountablyGenerated α]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι)
    (lam γ' : ℝ≥0)
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, lam = γ')
    (ν : Measure T) [IsProbabilityMeasure ν] (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    Measure.pi (fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        poissonMeasure lam).prod (Measure.pi fun _ : {j // ¬ j ∉ A} =>
          (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        fun p (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q,
          (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, p.1 I), (p.2 ℓ).1,
          fun i => clipDensity η ((p.2 ℓ).2 i)] := by
  set G : {j // ¬ j ∉ A} → Finset {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} :=
    fun ℓ => univ.filter fun I => I.1.1 ∩ A = {ℓ.1} with hG
  have hGd : Pairwise (Function.onFun Disjoint G) := by
    intro ℓ ℓ' hne
    refine Finset.disjoint_left.2 fun I hI hI' => hne ?_
    have h1 : I.1.1 ∩ A = {ℓ.1} := (Finset.mem_filter.1 hI).2
    have h2 : I.1.1 ∩ A = {ℓ'.1} := (Finset.mem_filter.1 hI').2
    exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
  have hcount := map_pi_poissonMeasure_sum_groups (fun _ => lam) G hGd
  have hcount' : (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 A} => poissonMeasure lam).map (fun n ℓ => ∑ I ∈ G ℓ, n I) =
      Measure.pi fun _ : {j // ¬ j ∉ A} => poissonMeasure γ' := by
    rw [hcount]
    exact congrArg Measure.pi (funext fun ℓ => congrArg poissonMeasure (hγ' ℓ))
  have hm : Measurable fun (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ)
      (ℓ : {j // ¬ j ∉ A}) => ∑ I ∈ G ℓ, n I :=
    measurable_pi_iff.2 fun ℓ => Finset.measurable_sum _ fun I _ => measurable_pi_apply I
  have hmp := Measure.map_prod_map (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 A} => poissonMeasure lam) (Measure.pi fun _ : {j // ¬ j ∉ A} =>
        (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)) hm
    (measurable_id (α := {j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)))
  rw [Measure.map_id] at hmp
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  have hmz : Measurable fun (z : ({j // ¬ j ∉ A} → ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) ×
      (ℕ × ℕ → Lp ℝ 1 η))) (ℓ : {j // ¬ j ∉ A}) =>
      fieldAt[η, θ, q, z.1 ℓ, (z.2 ℓ).1, fun i => clipDensity η ((z.2 ℓ).2 i)] :=
    measurable_pi_iff.2 fun ℓ => by
      have hp : Measurable fun z : ({j // ¬ j ∉ A} → ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) ×
          (ℕ × ℕ → Lp ℝ 1 η)) => ((z.1 ℓ, z.2 ℓ) : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) :=
        ((measurable_pi_apply ℓ).comp measurable_fst).prodMk
          ((measurable_pi_apply ℓ).comp measurable_snd)
      exact hfa.comp hp
  rw [pi_continuousSpinOperator_eq_map η hθm hθ ν γ' μ hμ, ← hcount', hmp,
    Measure.map_map hmz (hm.prodMap measurable_id)]
  rfl

variable [SecondCountableTopology (Lp ℝ 1 η)]

omit [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] in
/-- **Two laws of vectors of densities are at transport cost at most `2 k`.** -/
theorem exists_coupling_sum_edist_le_two_of_densities {L : Type*} [Fintype L]
    (m₁ m₂ : Measure (L → Lp ℝ 1 η)) [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (h₁ : ∀ᵐ x ∂m₁, ∀ ℓ, x ℓ ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (h₂ : ∀ᵐ x ∂m₂, ∀ ℓ, x ℓ ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) :
    ∃ Γ : Measure ((L → Lp ℝ 1 η) × (L → Lp ℝ 1 η)), Γ.fst = m₁ ∧ Γ.snd = m₂ ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 2 * Fintype.card L :=
  exists_coupling_pi_sum_edist_le_mul m₁ m₂ (C := {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (c := 2) (fun _ ha _ hb => edist_le_two_of_ae_nonneg_of_integral_eq_one ha.1 ha.2 hb.1 hb.2)
    h₁ h₂

/-- **The law of the fields of the removed sites for fixed counts.** The fields with the given
counts of terms `r_ℓ` and i.i.d. arrays are the fields of `r_ℓ` i.i.d. terms. -/
theorem map_fieldAt_clip_counts_eq (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ] {L : Type*} [Fintype L] (r : L → ℕ) :
    (Measure.pi fun _ : L => (Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun rr (ℓ : L) => fieldAt[η, θ, q, r ℓ, (rr ℓ).1, fun i => clipDensity η ((rr ℓ).2 i)]) =
      Measure.pi fun ℓ : L => (Measure.pi fun _ : Fin (r ℓ) =>
        ν.prod (Measure.pi fun _ : Fin q => μ)).map
        (fun d : Fin (r ℓ) → T × (Fin q → Lp ℝ 1 η) =>
          termsDensityField η θ (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  have hmeas : ∀ ℓ : L, Measurable fun rr : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      fieldAt[η, θ, q, r ℓ, rr.1, fun i => clipDensity η (rr.2 i)] := fun ℓ =>
    hfa.comp (measurable_const.prodMk measurable_id)
  have h := Measure.pi_map_pi (μ := fun _ : L =>
    (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))
    (f := fun ℓ => fun rr : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      fieldAt[η, θ, q, r ℓ, rr.1, fun i => clipDensity η (rr.2 i)]) fun ℓ => (hmeas ℓ).aemeasurable
  refine Eq.trans ?_ (congrArg Measure.pi (funext fun ℓ =>
    map_fieldAt_clip_eq_map_pi_termsDensityField η hθm hθ ν μ (r ℓ)))
  exact h

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- The fields of the removed sites with prescribed counts are measurable in the counts and the
arrays. -/
theorem measurable_fieldAt_clip_counts (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) :
    Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) ×
        ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) => fun ℓ : {j // ¬ j ∉ A} =>
      fieldAt[η, θ, q, (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, p.1 I), (p.2 ℓ).1,
        fun i => clipDensity η ((p.2 ℓ).2 i)] := by
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hp : Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) ×
      ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      ((∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, p.1 I, p.2 ℓ) :
        ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) :=
    (Finset.measurable_sum _ fun I _ => (measurable_pi_apply I).comp measurable_fst).prodMk
      ((measurable_pi_apply ℓ).comp measurable_snd)
  have h := hfa.comp hp
  exact h

omit [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)] in
/-- The field with clipped cavity densities is a probability density. -/
theorem fieldAt_clip_mem (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ)
    (t : ℕ → T) (X : ℕ × ℕ → Lp ℝ 1 η) :
    0 ≤ᵐ[η] fieldAt[η, θ, q, r, t, fun i => clipDensity η (X i)] ∧
      ∫ x, fieldAt[η, θ, q, r, t, fun i => clipDensity η (X i)] x ∂η = 1 :=
  continuousSpinField_mem (η := η) hθm hθ r t (X := fun i => clipDensity η (X i))
    (fun _ => (clipDensity_mem η _).1) fun _ => (clipDensity_mem η _).2

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- For fixed counts, `w` is measurable in the marks and the cavity densities. -/
theorem measurable_removedSitesDensity_fibre (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ) :
    Measurable fun x : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η) => fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity (q + 1) θ η
          A d (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hω : Measurable fun x : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ →
      T) × ({j // j ∉ A} → Lp ℝ 1 η) =>
      (fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        ((n I, fun a => x.1 (I, a)) : ℕ × (ℕ → T))) :=
    measurable_pi_iff.2 fun I => measurable_const.prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (I, a)).comp measurable_fst)
  exact measurable_removedSitesDensity η A d hθm hθ hω measurable_snd ℓ

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- For fixed counts of terms, the fields are measurable in the arrays. -/
theorem measurable_fieldAt_clip_fibre (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {L : Type*} (r : L → ℕ) :
    Measurable fun rr : L → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      fun ℓ : L => fieldAt[η, θ, q, r ℓ, (rr ℓ).1, fun i => clipDensity η ((rr ℓ).2 i)] := by
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hp : Measurable fun rr : L → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      ((r ℓ, rr ℓ) : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) :=
    measurable_const.prodMk (measurable_pi_apply ℓ)
  have h := hfa.comp hp
  exact h

/-- **The fibre coupling, bad counts.** -/
theorem exists_coupling_fibre_removedSitesDensity_bad
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (A : Finset ι) (d : ℕ × (ℕ → T)) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ]
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ)
    (r : {j // ¬ j ∉ A} → ℕ) :
    ∃ Γ : Measure (({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η)),
      Γ.fst = ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ) ∧
      Γ.snd = (Measure.pi fun _ : {j // ¬ j ∉ A} => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun rr (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q, r ℓ, (rr ℓ).1,
          fun i => clipDensity η ((rr ℓ).2 i)]) ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  have hbox : MeasurableSet {x : {j // ¬ j ∉ A} → Lp ℝ 1 η |
      ∀ ℓ, x ℓ ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) hCm
  have hGn' := measurable_removedSitesDensity_fibre η hθm hθ A d n
  have hG'n' := measurable_fieldAt_clip_fibre η hθm hθ (T := T) r
  have h1 := (Measure.isProbabilityMeasure_map_iff hGn'.aemeasurable).2
    (inferInstance : IsProbabilityMeasure ((Measure.infinitePi fun _ : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)))
  have h2 := (Measure.isProbabilityMeasure_map_iff hG'n'.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : {j // ¬ j ∉ A} =>
      (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
  exact exists_coupling_sum_edist_le_two_of_densities η _ _
    ((ae_map_iff hGn'.aemeasurable hbox).2 (Filter.Eventually.of_forall fun x ℓ =>
      removedSitesDensity_mem η A d _ x.2 ℓ hθm' hθ))
    ((ae_map_iff hG'n'.aemeasurable hbox).2 (Filter.Eventually.of_forall fun rr ℓ =>
      fieldAt_clip_mem η hθm' hθ _ _ _))

/-- **The fibre coupling, good counts.** -/
theorem exists_coupling_fibre_removedSitesDensity_good
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (A : Finset ι) (d : ℕ × (ℕ → T)) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ]
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ)
    (r : {j // ¬ j ∉ A} → ℕ)
    (hr : r = fun ℓ => ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, n I)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) :
    ∃ Γ : Measure (({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η)),
      Γ.fst = ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ) ∧
      Γ.snd = (Measure.pi fun _ : {j // ¬ j ∉ A} => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun rr (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q, r ℓ, (rr ℓ).1,
          fun i => clipDensity η ((rr ℓ).2 i)]) ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 0 := by
  have heq := map_removedSitesDensity_fibre_eq η hθm hθ ν hperm A d n hn μ hμ
  have hfib := map_fieldAt_clip_counts_eq η hθm hθ ν μ (L := {j // ¬ j ∉ A}) r
  subst hr
  obtain ⟨Γ, hΓ₁, hΓ₂, hΓ₃⟩ := exists_coupling_pi_sum_edist_eq_zero
    (((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
      (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
        (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ))
  exact ⟨Γ, hΓ₁, hΓ₂.trans (heq.trans hfib.symm), hΓ₃.le⟩

/-- **Proposition 6.4.6, first estimate, for continuous spins.** -/
theorem transportCost_removedSitesDensity_le_pi_operator [MeasurableSpace.CountablyGenerated α]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (lam γ' : ℝ≥0) (A : Finset ι) (d : ℕ × (ℕ → T))
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, lam = γ')
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ) ≤
      2 * Fintype.card {j // ¬ j ∉ A} * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) := by
  rw [map_pi_clauses_prod_eq_map_counts_density η hθm hθ A d lam ν,
    pi_continuousSpinOperator_eq_map_counts η hθm hθ A lam γ' hγ' ν μ hμ,
    measure_removedSitesBad_eq_counts q A d lam ν]
  have hS := Set.Countable.measurableSet (Set.to_countable {n : {I : {I : Finset ι //
    I.card = q + 1} // ¬ Disjoint I.1 A} → ℕ | glueDisorder (q + 1) A (fun _ => d)
      (fun I => (n I, d.2)) ∈ removedSitesBad (q + 1) A})
  have hG := measurable_removedSitesDensity_counts η hθm hθ A d
  have hG' := measurable_fieldAt_clip_counts η hθm hθ A (T := T)
  refine (transportCost_map_prod_le_lintegral_of_fibres
    (c := fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
    (b := {n | glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
      removedSitesBad (q + 1) A}.indicator
      fun _ => 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞))
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
      poissonMeasure lam) _ _ hG hG' fun n => ?_).trans ?_
  · by_cases hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
        removedSitesBad (q + 1) A
    · obtain ⟨Γ, h₁, h₂, h₃⟩ := exists_coupling_fibre_removedSitesDensity_bad η hθm hθ ν A d μ n
        (fun ℓ => ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, n I)
      exact ⟨Γ, h₁, h₂, h₃.trans (by simp [hn])⟩
    · obtain ⟨Γ, h₁, h₂, h₃⟩ := exists_coupling_fibre_removedSitesDensity_good η hθm hθ ν A d μ n
        _ rfl hperm hμ hn
      exact ⟨Γ, h₁, h₂, h₃.trans (by simp [hn])⟩
  · rw [lintegral_indicator_const hS]

/-- **Proposition 6.4.6 for continuous spins.** -/
theorem transportCost_removedSitesDensity_le_cavityOperator
    [MeasurableSpace.CountablyGenerated α]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι) (d : ℕ × (ℕ → T))
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
        2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) := by
  have hcardL : Fintype.card {j // ¬ j ∉ A} = A.card := by
    simp [Fintype.card_subtype]
  have hcardI : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A), Fintype.card_subtype]
    simp
  rcases Nat.eq_zero_or_pos A.card with hk0 | hk
  · have hA0 : ∀ x, x ∉ A := fun x hx => by
      have := Finset.card_pos.2 ⟨x, hx⟩
      omega
    have hL : IsEmpty {j // ¬ j ∉ A} := ⟨fun ℓ => ℓ.2 (hA0 ℓ.1)⟩
    refine (transportCost_removedSitesDensity_le_pi_operator η hθm hθ ν hperm lam γ A d
      (fun ℓ => (hL.false ℓ).elim) μ hμ).trans ?_
    rw [hcardL, hk0]
    simp
  set N := Fintype.card ι with hN
  set k := A.card with hk'
  have hγn : γ = lam * (((N - 1).choose q : ℕ) : ℝ≥0) := by
    apply NNReal.coe_injective
    push_cast
    exact hγ.symm
  set γ' : ℝ≥0 := lam * (((N - k).choose q : ℕ) : ℝ≥0) with hγ'def
  have hγ'sum : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.1 A} => I.1.1 ∩ A = {ℓ.1}, lam = γ' := by
    intro ℓ
    rw [Finset.sum_const, card_filter_inter_eq_singleton q A (not_not.1 ℓ.2), hcardI,
      nsmul_eq_mul, hγ'def, mul_comm]
  have hle : γ' ≤ γ := by
    rw [hγn, hγ'def]
    exact mul_le_mul_right (Nat.cast_le.2 (Nat.choose_le_choose q (by omega))) lam
  set δ : ℝ≥0 := γ - γ' with hδdef
  have hδ : γ = γ' + δ := (add_tsub_cancel_of_le hle).symm
  have h1 := transportCost_removedSitesDensity_le_pi_operator η hθm hθ ν hperm lam γ' A d
    hγ'sum μ hμ
  have h2 : transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μ) ≤
      A.card * (2 * (δ : ℝ≥0∞)) := by
    have := transportCost_pi_le (fun _ : {j // ¬ j ∉ A} => fun x y : Lp ℝ 1 η => edist x y)
      (fun _ => measurable_edist) (fun _ => continuousSpinOperator η θ ν γ' μ)
      (fun _ => continuousSpinOperator η θ ν (γ' + δ) μ)
    rw [← hδ] at this
    refine this.trans ?_
    calc ∑ _ℓ : {j // ¬ j ∉ A}, transportCost (fun x y : Lp ℝ 1 η => edist x y)
          (continuousSpinOperator η θ ν γ' μ) (continuousSpinOperator η θ ν γ μ)
        ≤ ∑ _ℓ : {j // ¬ j ∉ A}, 2 * (δ : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ => by
          rw [hδ]
          exact transportCost_continuousSpinOperator_poisson_le hθm hθ ν γ' δ μ hμ
      _ = A.card * (2 * (δ : ℝ≥0∞)) := by
          rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul]
  have htri := transportCost_sum_edist_triangle
    (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
    (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ)
    (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μ)
  refine htri.trans ?_
  rw [hcardL] at h1
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact_mod_cast (by omega : 0 < N)
  have hrate : (N : ℝ) * δ ≤ 2 * k * q * γ := by
    have hδr : (δ : ℝ) = lam * ((N - 1).choose q : ℝ) - lam * ((N - k).choose q : ℝ) := by
      rw [hδdef, NNReal.coe_sub hle, hγn, hγ'def]
      push_cast
      ring
    have hγr : (γ : ℝ) = lam * ((N - 1).choose q : ℝ) := by rw [hγn]; push_cast; ring
    have := mul_choose_pred_sub_choose_le (N := N) (q := q) (k := k) hk (by omega) (by omega)
    have h0 : (0 : ℝ) ≤ lam := lam.2
    rw [hδr, hγr]
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hreal : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) := by
    have e : (A.card : ℝ≥0∞) * (2 * (δ : ℝ≥0∞)) = ENNReal.ofReal (k * (2 * δ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hNpos]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hrate hk0]
  calc _ ≤ 2 * (A.card : ℝ≥0∞) * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) + A.card * (2 * (δ : ℝ≥0∞)) := add_le_add h1 h2
    _ = A.card * (2 * (δ : ℝ≥0∞)) + 2 * (A.card : ℝ≥0∞) * Measure.pi
          (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A) := add_comm _ _
    _ ≤ _ := add_le_add_left hreal _


end SpinGlasses

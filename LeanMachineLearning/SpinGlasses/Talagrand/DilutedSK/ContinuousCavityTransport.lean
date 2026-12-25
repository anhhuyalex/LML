/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesTermsDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinFixedPoints
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSitesCoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCavityTransport
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostFibres
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPiSumEdist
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

open TauCeti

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
    (ν : Measure T) (γ : ℝ≥0) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ] (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ =
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        (fun p => fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)]) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ hCm hμ
  rw [continuousSpinOperator]
  refine Measure.map_congr ?_
  filter_upwards [hae] with p hp
  have : ∀ i, clipDensity η (p.2.2 i) = p.2.2 i := fun i => clipDensity_of_mem (hp i)
  simp only [this]

/-- The field with clipped cavity densities is measurable in the counts, marks and densities. -/
theorem measurable_fieldAt_clip (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) :
    Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, fun i => clipDensity η (p.2.2 i)] := by
  refine measurable_from_prod_countable_right fun r => ?_
  have h := measurable_termsDensityField η hθm hθ (F := Fin r)
    (Ω := (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) (t := fun z j => z.1 j) (X := fun z i => z.2 (i.1, i.2))
    (by fun_prop) (by fun_prop)
  exact h

/-- `w` is a measurable function of the counts, the marks and the means. -/
theorem measurable_removedSitesDensity_counts (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T)) :
    Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} →
      ℕ) × (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) => fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity (q + 1) θ η A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hω : Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) ×
      (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) =>
      (fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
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
    (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod ρY).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod ((Measure.infinitePi fun _ :
          {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ => ν).prod ρY)).map
        fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ :=
  Measure.map_pi_prod_infinitePi_prod_eq (poissonMeasure lam) ν ρY
    (measurable_pi_iff.2 fun ℓ => measurable_removedSitesDensity η A d hθm hθ
      (Ω := ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) (ω₁ := fun z => z.1) measurable_fst (X := fun z => z.2)
      measurable_snd ℓ)

/-- **The product of the operators as a mixture over the counts.** If every removed site `ℓ` is read
by clauses of total rate `∑_{I ∩ A = {ℓ}} lam = γ'`, the product `T_{γ'}μ ⊗ ⋯ ⊗ T_{γ'}μ` is the
image, under the independent counts `n_I ~ Po(lam)` of the clauses meeting `A`, of the fields with
`∑_{I ∩ A = {ℓ}} n_I` terms and independent arrays (the counts of the groups are independent and
Poisson, and the groups `I ∩ A = {ℓ}` are disjoint). -/
theorem pi_continuousSpinOperator_eq_map_counts
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, θ t x ≤ Sθ t) (A : Finset ι)
    (lam γ' : ℝ≥0)
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (ν : Measure T) [IsProbabilityMeasure ν] (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    Measure.pi (fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod (Measure.pi fun _ : {j // ¬ j ∉ A} =>
          (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        fun p (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q,
          (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I), (p.2 ℓ).1,
          fun i => clipDensity η ((p.2 ℓ).2 i)] := by
  simp only [continuousSpinOperator_eq_map_clip η (θ := θ) ν γ' μ hμ]
  exact pi_map_poissonMeasure_prod_eq_map_removedSites q A lam γ' hγ' _
    (measurable_fieldAt_clip η hθm hθ)

variable [SecondCountableTopology (Lp ℝ 1 η)]

omit [IsProbabilityMeasure η] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)] in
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
    (hθ : ∀ t x, θ t x ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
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
    hfa.comp (f := fun rr : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) => (r ℓ, rr))
      (measurable_const.prodMk measurable_id)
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
    (hθ : ∀ t x, θ t x ≤ Sθ t) (A : Finset ι) :
    Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) ×
        ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) => fun ℓ : {j // ¬ j ∉ A} =>
      fieldAt[η, θ, q, (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I), (p.2 ℓ).1,
        fun i => clipDensity η ((p.2 ℓ).2 i)] := by
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hp : Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) ×
      ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      ((∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I, p.2 ℓ) :
        ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) :=
    (Finset.measurable_sum _ fun I _ => (measurable_pi_apply I).comp measurable_fst).prodMk
      ((measurable_pi_apply ℓ).comp measurable_snd)
  have h := hfa.comp hp
  exact h

omit [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)] in
/-- The field with clipped cavity densities is a probability density. -/
theorem fieldAt_clip_mem (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, θ t x ≤ Sθ t) (r : ℕ)
    (t : ℕ → T) (X : ℕ × ℕ → Lp ℝ 1 η) :
    0 ≤ᵐ[η] fieldAt[η, θ, q, r, t, fun i => clipDensity η (X i)] ∧
      ∫ x, fieldAt[η, θ, q, r, t, fun i => clipDensity η (X i)] x ∂η = 1 :=
  continuousSpinField_mem_of_le (η := η) hθm hθ r t (X := fun i => clipDensity η (X i))
    (fun _ => (clipDensity_mem η _).1) fun _ => (clipDensity_mem η _).2

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- For fixed counts, `w` is measurable in the marks and the cavity densities. -/
theorem measurable_removedSitesDensity_fibre (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) :
    Measurable fun x : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
        ({j // j ∉ A} → Lp ℝ 1 η) => fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity (q + 1) θ η
          A d (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hω : Measurable fun x : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ →
      T) × ({j // j ∉ A} → Lp ℝ 1 η) =>
      (fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        ((n I, fun a => x.1 (I, a)) : ℕ × (ℕ → T))) :=
    measurable_pi_iff.2 fun I => measurable_const.prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (I, a)).comp measurable_fst)
  exact measurable_removedSitesDensity η A d hθm hθ hω measurable_snd ℓ

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- For fixed counts of terms, the fields are measurable in the arrays. -/
theorem measurable_fieldAt_clip_fibre (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, θ t x ≤ Sθ t) {L : Type*} (r : L → ℕ) :
    Measurable fun rr : L → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      fun ℓ : L => fieldAt[η, θ, q, r ℓ, (rr ℓ).1, fun i => clipDensity η ((rr ℓ).2 i)] := by
  have hfa := measurable_fieldAt_clip η hθm hθ (T := T)
  refine measurable_pi_iff.2 fun ℓ => ?_
  have hp : Measurable fun rr : L → (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      ((r ℓ, rr ℓ) : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) :=
    measurable_const.prodMk (measurable_pi_apply ℓ)
  have h := hfa.comp hp
  exact h

omit [SecondCountableTopology (Lp ℝ 1 η)] in
/-- **The fibre coupling, bad counts.** -/
theorem exists_coupling_fibre_removedSitesDensity_bad
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (A : Finset ι) (d : ℕ × (ℕ → T)) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ]
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (r : {j // ¬ j ∉ A} → ℕ) :
    ∃ Γ : Measure (({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η)),
      Γ.fst = ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ) ∧
      Γ.snd = (Measure.pi fun _ : {j // ¬ j ∉ A} => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun rr (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q, r ℓ, (rr ℓ).1,
          fun i => clipDensity η ((rr ℓ).2 i)]) ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hbox : MeasurableSet {x : {j // ¬ j ∉ A} → Lp ℝ 1 η |
      ∀ ℓ, x ℓ ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) hCm
  have hGn' := measurable_removedSitesDensity_fibre η hθm hθ A d n
  have hG'n' := measurable_fieldAt_clip_fibre η hθm (fun t x => le_of_abs_le (hθ t x)) (T := T) r
  have h1 := (Measure.isProbabilityMeasure_map_iff hGn'.aemeasurable).2
    (inferInstance : IsProbabilityMeasure ((Measure.infinitePi fun _ : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)))
  have h2 := (Measure.isProbabilityMeasure_map_iff hG'n'.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (Measure.pi fun _ : {j // ¬ j ∉ A} =>
      (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)))
  exact exists_coupling_sum_edist_le_two_of_densities η _ _
    ((ae_map_iff hGn'.aemeasurable hbox).2 (Filter.Eventually.of_forall fun x ℓ =>
      removedSitesDensity_mem η A d _ x.2 ℓ hθm' hθ))
    ((ae_map_iff hG'n'.aemeasurable hbox).2 (Filter.Eventually.of_forall fun rr ℓ =>
      fieldAt_clip_mem η hθm' (fun t x => le_of_abs_le (hθ t x)) _ _ _))

/-- **The fibre coupling, good counts.** -/
theorem exists_coupling_fibre_removedSitesDensity_good
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν] (A : Finset ι) (d : ℕ × (ℕ → T)) (μ : Measure (Lp ℝ 1 η))
    [IsProbabilityMeasure μ]
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (r : {j // ¬ j ∉ A} → ℕ)
    (hr : r = fun ℓ => ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) :
    ∃ Γ : Measure (({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η)),
      Γ.fst = ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
          (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ) ∧
      Γ.snd = (Measure.pi fun _ : {j // ¬ j ∉ A} => (Measure.infinitePi fun _ : ℕ => ν).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        (fun rr (ℓ : {j // ¬ j ∉ A}) => fieldAt[η, θ, q, r ℓ, (rr ℓ).1,
          fun i => clipDensity η ((rr ℓ).2 i)]) ∧
      ∫⁻ p, ∑ ℓ, edist (p.1 ℓ) (p.2 ℓ) ∂Γ ≤ 0 := by
  have heq := map_removedSitesDensity_fibre_eq η hθm hθ ν hperm A d n hn μ hμ
  have hfib := map_fieldAt_clip_counts_eq η hθm (fun t x => le_of_abs_le (hθ t x)) ν μ
    (L := {j // ¬ j ∉ A}) r
  subst hr
  have hΓ := Measure.isCoupling_diagonalCoupling
    (((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
      (fun x (ℓ : {j // ¬ j ∉ A}) => removedSitesDensity (q + 1) θ η A d
        (fun I => (n I, fun a => x.1 (I, a))) x.2 ℓ))
  exact ⟨_, hΓ.fst_eq, hΓ.snd_eq.trans (heq.trans hfib.symm),
    (lintegral_diagonalCoupling_eq_zero (by simp) _).le⟩

/-- **Proposition 6.4.6, first estimate, for continuous spins.** -/
theorem transportCost_removedSitesDensity_le_pi_operator
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (lam γ' : ℝ≥0) (A : Finset ι) (d : ℕ × (ℕ → T))
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ' μ) ≤
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A) := by
  rw [map_pi_clauses_prod_eq_map_counts_density η hθm hθ A d lam ν,
    pi_continuousSpinOperator_eq_map_counts η hθm (fun t x => le_of_abs_le (hθ t x))
      A lam γ' hγ' ν μ hμ,
    measure_removedSitesBad_eq_counts q A d lam ν]
  have hS := Set.Countable.measurableSet (Set.to_countable {n : {I : {I : Finset ι //
    I.card = q + 1} // ¬ Disjoint I.val A} → ℕ | glueDisorder (q + 1) A (fun _ => d)
      (fun I => (n I, d.2)) ∈ removedSitesBad (q + 1) A})
  have hG := measurable_removedSitesDensity_counts η hθm hθ A d
  have hG' := measurable_fieldAt_clip_counts η hθm (fun t x => le_of_abs_le (hθ t x)) A (T := T)
  refine (transportCost_map_prod_le_lintegral_of_fibres
    (c := fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) =>
      ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ))
    (b := {n | glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
      removedSitesBad (q + 1) A}.indicator
      fun _ => 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞))
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
      poissonMeasure lam) _ _ hG hG' fun n => ?_).trans ?_
  · by_cases hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
        removedSitesBad (q + 1) A
    · obtain ⟨Γ, h₁, h₂, h₃⟩ := exists_coupling_fibre_removedSitesDensity_bad η hθm hθ ν A d μ n
        (fun ℓ => ∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I)
      exact ⟨Γ, h₁, h₂, h₃.trans (by simp [hn])⟩
    · obtain ⟨Γ, h₁, h₂, h₃⟩ := exists_coupling_fibre_removedSitesDensity_good η hθm hθ ν A d μ n
        _ rfl hperm hμ hn
      exact ⟨Γ, h₁, h₂, h₃.trans (by simp [hn])⟩
  · rw [lintegral_indicator_const hS]

/-- **Proposition 6.4.6 for continuous spins.** -/
theorem transportCost_removedSitesDensity_le_cavityOperator
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T)
    [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
      ∀ t s, θ (e t) s = θ t (s ∘ ψ))
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι) (d : ℕ × (ℕ → T))
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
        2 * A.card * dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A) := by
  have hcardL : Fintype.card {j // ¬ j ∉ A} = A.card := by
    simp [Fintype.card_subtype]
  exact transportCost_le_pi_of_rate_removed_sites q A lam γ hγ hA hq
    (Op := fun γ => continuousSpinOperator η θ ν γ μ)
    (fun γ' hγ' => by
      simpa only [hcardL] using transportCost_removedSitesDensity_le_pi_operator η hθm hθ ν hperm
        lam γ' A d hγ' μ hμ)
    fun γ' δ => transportCost_continuousSpinOperator_poisson_le hθm hθ ν γ' δ μ hμ

end SpinGlasses

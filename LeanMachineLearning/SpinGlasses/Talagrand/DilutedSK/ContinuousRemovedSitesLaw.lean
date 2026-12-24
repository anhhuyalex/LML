/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityMarginals
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPiSumEdist

/-!
# The law of the densities of the removed spins and Lemma 6.4.3 (continuous spins)

The vector `v` of Lemma 6.4.3 for continuous spins (the density of each removed spin under the
product of the marginals of the Gibbs measure of the smaller system) is a function of the clause
data of the clauses meeting `A` and of the Gibbs densities of the smaller system:
`v_ℓ = w_ℓ(ω₁, Y)` (`marginalDensity_cavityDensity_marginals_eq`). Since the disorder of all clauses
is the independent pair of these two, the law of `v` is the image of the product law
(`map_pi_clauses_marginalDensity_cavityDensity_eq`): the step before Proposition 6.4.4.

Summing the estimates (6.160) of Proposition 6.6.7 over the removed sites bounds the `ℓ¹(L¹(η))`
transport cost between the laws of the Gibbs densities `(Y_ℓ)_{ℓ ∈ A}` and of the densities `v`
(`exists_transportCost_gibbsSiteDensities_le`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.3, (6.77)-(6.82),
  Proposition 6.6.7.
-/

@[expose] public section

open TauCeti

open Finset Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

section MarginalDensities

variable {ι T α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] {p : ℕ}
  {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]

/-- **The density of a removed spin under the product of the marginals of the smaller system is
`w_ℓ` at the Gibbs densities of the smaller system** ((6.77) and (6.82), continuous spins). -/
theorem marginalDensity_cavityDensity_marginals_eq (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ℓ : {j // ¬ j ∉ A}) :
    marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
      (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ =
      removedSitesDensity p θ η A d (fun I => ω I.val) (fun k =>
        gibbsSiteDensity p θ η (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2) k) ℓ := by
  have hY : ∀ k : {j // j ∉ A}, clipDensity η (gibbsSiteDensity p θ η
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2) k) =
      gibbsSiteDensity p θ η (fun I => (ω (restrictClause A I)).1)
        (fun I => (ω (restrictClause A I)).2) k := fun k =>
    clipDensity_of_mem (gibbsSiteDensity_mem η _ _ hθm (fun t x => le_of_abs_le (hθ t x)) k)
  have hmap : (fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
      (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
        (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) =
      fun k => η.withDensity fun y => ENNReal.ofReal (gibbsSiteDensity p θ η
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2) k y) :=
    funext fun k => map_tilted_dilutedEnergy_eq_withDensity η _ _ hθm
      (fun t x => le_of_abs_le (hθ t x)) k
  simp only [removedSitesDensity, hY]
  rw [hmap]
  rw [cavityDensity_congr A η
      (r' := fun I => (glueDisorder p A (fun _ => d) (fun I => ω I.val) I).1)
    (t' := fun I => (glueDisorder p A (fun _ => d) (fun I => ω I.val) I).2) ?_ ?_]
  · intro I hI
    simp [glueDisorder_of_not_disjoint p A _ _ I hI]
  · intro I hI k _
    simp [glueDisorder_of_not_disjoint p A _ _ I hI]

section Law

variable [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- The densities `v` of the removed spins are measurable in the disorder of all clauses. -/
theorem measurable_marginalDensity_cavityDensity_marginals (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T)) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      fun ℓ : {j // ¬ j ∉ A} => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
        (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hpoint := fun ω => marginalDensity_cavityDensity_marginals_eq η hθm' hθ A d ω
  have hm1 : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      (fun I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => ω I.val) :=
    measurable_pi_iff.2 fun I => measurable_pi_apply _
  have hm2 : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      (fun k : {j // j ∉ A} => gibbsSiteDensity p θ η (fun I => (ω (restrictClause A I)).1)
        (fun I => (ω (restrictClause A I)).2) k) :=
    (measurable_gibbsSiteDensity (ι := {j // j ∉ A}) η hθm (fun t x => le_of_abs_le (hθ t x))).comp
      (measurable_pi_iff.2 fun J => measurable_pi_apply _)
  have hrw : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      fun ℓ : {j // ¬ j ∉ A} => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
        (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ) =
      fun ω ℓ => removedSitesDensity p θ η A d (fun I => ω I.val) (fun k =>
        gibbsSiteDensity p θ η (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2) k) ℓ :=
    funext fun ω => funext fun ℓ => hpoint ω ℓ
  rw [hrw]
  refine measurable_pi_iff.2 fun ℓ => ?_
  exact measurable_removedSitesDensity η A d hθm hθ hm1 hm2 ℓ

/-- **The law of the densities `v` of the removed spins** (6.77)-(6.82), continuous spins. Under
the i.i.d. disorder of all clauses, the vector `ℓ ↦ marginalDensity (cavityDensity ·) ℓ` (the
density
of the removed spin `ℓ` under the product of the marginals of the Gibbs measure of the smaller
system) has the law of `w(ω₁, Y)`, with `ω₁` the clause data of the clauses meeting `A` and `Y`
the vector of Gibbs densities of the smaller system, independent. -/
theorem map_pi_clauses_marginalDensity_cavityDensity_eq (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (μ : Measure (ℕ × (ℕ → T))) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map
        (fun ω ℓ => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
          (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ) =
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} => μ).prod
        ((Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ).map
          fun ω₀ k => gibbsSiteDensity p θ η (fun I => (ω₀ I).1) (fun I => (ω₀ I).2) k)).map
        fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} with hMm
  set Sm := {J : Finset {j // j ∉ A} // J.card = p} with hSm
  set Yf : (Sm → ℕ × (ℕ → T)) → {j // j ∉ A} → Lp ℝ 1 η := fun ω₀ k =>
    gibbsSiteDensity p θ η (fun I => (ω₀ I).1) (fun I => (ω₀ I).2) k with hYf
  set g : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (Mm → ℕ × (ℕ → T)) × (Sm → ℕ × (ℕ → T)) :=
    fun ω => ((fun I : Mm => ω I.val), fun J : Sm => ω (restrictClause A J)) with hg
  have hgm : Measurable g := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun I => measurable_pi_apply _)
      (measurable_pi_iff.2 fun J => measurable_pi_apply _)
  have hYm : Measurable Yf := measurable_gibbsSiteDensity η hθm (fun t x => le_of_abs_le (hθ t x))
  have hfm : Measurable fun z : (Mm → ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η) =>
      fun ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ := by
    refine measurable_pi_iff.2 fun ℓ => ?_
    exact measurable_removedSitesDensity η A d hθm hθ (Ω := (Mm → ℕ × (ℕ → T)) ×
      ({j // j ∉ A} → Lp ℝ 1 η)) (ω₁ := fun z => z.1) measurable_fst
      (X := fun z => z.2) measurable_snd ℓ
  have hpoint := fun ω => marginalDensity_cavityDensity_marginals_eq η hθm' hθ A d ω
  have h1 : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      fun ℓ : {j // ¬ j ∉ A} => removedSitesDensity p θ η A d (g ω).1 (Yf (g ω).2) ℓ) =
      (fun z : (Mm → ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η) =>
        fun ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ) ∘ Prod.map id Yf ∘ g := rfl
  have hsplit : (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map g =
      (Measure.pi fun _ : Mm => μ).prod (Measure.pi fun _ : Sm => μ) := map_pi_clauses_split p A μ
  have hlhs : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => fun ℓ : {j // ¬ j ∉ A} =>
      marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
        (Measure.pi fun k : {j // j ∉ A} =>
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ) =
      fun ω ℓ => removedSitesDensity p θ η A d (g ω).1 (Yf (g ω).2) ℓ :=
    funext fun ω => funext fun ℓ => hpoint ω ℓ
  have hprod : (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ).map (Prod.map id Yf ∘ g) =
      (Measure.pi fun _ : Mm => μ).prod ((Measure.pi fun _ : Sm => μ).map Yf) := by
    rw [← Measure.map_map (measurable_id.prodMap hYm) hgm, hsplit,
      ← Measure.map_prod_map _ _ measurable_id hYm, Measure.map_id]
  rw [hlhs, h1, ← Measure.map_map hfm ((measurable_id.prodMap hYm).comp hgm), hprod]

end Law

end MarginalDensities

section TransportCost

universe u w₁ w₂

/-- **Lemma 6.4.3 (6.80) for continuous spins, as a transport cost.** -/
theorem exists_transportCost_gibbsSiteDensities_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin p → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.val)
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => marginalDensity η (cavityDensity p θ A η (fun I => (ω I).1)
              (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ℓ) ≤
        ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * ((lam : ℝ) *
              ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1))) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_marginal_sub_le.{u, w₁, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ h610 ι _ _ A hkN hpN _ lam hlam
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hUm : Measurable fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (ℓ : {j // ¬ j ∉ A}) =>
      gibbsSiteDensity p θ η (fun I => (ω I).1) (fun I => (ω I).2) ℓ.val := measurable_pi_iff.2
    fun ℓ => (measurable_pi_apply ℓ.val).comp (measurable_gibbsSiteDensity η hθm hθ')
  have hVm := measurable_marginalDensity_cavityDensity_marginals η hθm hθ A (0, fun _ => t₀)
  have hcard : (A.card : ℝ) = Fintype.card {j // ¬ j ∉ A} := by simp
  refine (transportCost_map_sum_edist_le_of_integral_norm_sub_le hUm hVm (fun ℓ => ?_)
    fun ℓ => ?_).trans_eq (by rw [← hcard])
  · -- two probability densities are at distance at most `2`
    refine Integrable.of_bound (((measurable_pi_apply ℓ).comp hUm).sub
      ((measurable_pi_apply ℓ).comp hVm)).aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
    have h1 := gibbsSiteDensity_mem η (fun I => (ω I).1) (fun I => (ω I).2) hθm' hθ' ℓ.val
    rw [marginalDensity_cavityDensity_marginals_eq η hθm' hθ A (0, fun _ => t₀) ω ℓ]
    exact norm_sub_le_two_of_ae_nonneg_of_integral_eq_one h1.1 h1.2
      (removedSitesDensity_mem η A _ _ _ ℓ hθm' hθ).1
      (removedSitesDensity_mem η A _ _ _ ℓ hθm' hθ).2
  · refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_le
      (hK hθm hSm hθ ν hU η h610 A hkN hpN lam hlam ℓ)
    set G := (Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))
    have : IsProbabilityMeasure G :=
      isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
    have := isProbabilityMeasure_pi_map_eval G
    refine Eq.trans ?_ (norm_marginalDensity_sub_eq (integrable_cavityDensity hθm' hθ A η _ _ G)
      (integrable_cavityDensity hθm' hθ A η _ _ _) ℓ)
    rw [gibbsSiteDensity_eq_marginalDensity_cavityDensity η hθm' hθ _ _ A ℓ]
    rfl

end TransportCost

end SpinGlasses

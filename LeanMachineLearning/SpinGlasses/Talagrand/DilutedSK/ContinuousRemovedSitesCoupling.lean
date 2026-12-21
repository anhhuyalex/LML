/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling

/-!
# Replacing the densities of the smaller system by i.i.d. variables (continuous spins)

Talagrand's Proposition 6.4.4 for continuous spins: the laws of `w(ω₁, Y)` and `w(ω₁, X)`,
`w_ℓ = removedSitesDensity`, for the Gibbs densities `Y` of the smaller system and i.i.d. densities
`X ~ μ_-`, are at `ℓ¹(L¹(η))` transport cost at most `2 E[S e^{2S}] E D(J) + 2 k P(Ω)`
(`transportCost_removedSitesDensity_le`), by the mixture coupling over the counts of the clauses
meeting the removed sites; the Lipschitz estimate holds only for densities, which is why the mixture
coupling is used in its version for laws concentrated on a set.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.4,
  Section 6.6.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] [MeasurableSpace T]

/-- **Proposition 6.4.4, mixture coupling for `w(ω₁, ·)`, continuous spins.** -/
theorem transportCost_removedSitesDensity_le (p : ℕ) {θ : T → (Fin p → α) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (η : Measure α) [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    (νY : Measure ({j // j ∉ A} → Lp ℝ 1 η)) [IsProbabilityMeasure νY]
    (hνY : ∀ᵐ x ∂νY, ∀ i, x i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1})
    (μ' : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ']
    (hμ' : μ' {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1)
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → Lp ℝ 1 η) × ({j // j ∉ A} → Lp ℝ 1 η) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i)) νY
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod νY).map
        fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ)
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure η
  have : Nonempty α := ⟨a₀⟩
  have hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  have hFm : Measurable (Function.uncurry fun (ω₁ : {I : {I : Finset ι // I.card = p} //
      ¬ Disjoint I.val A} → ℕ × (ℕ → T)) (x : {j // j ∉ A} → Lp ℝ 1 η) (ℓ : {j // ¬ j ∉ A}) =>
        removedSitesDensity p θ η A d ω₁ x ℓ) :=
    measurable_pi_iff.2 fun ℓ => measurable_removedSitesDensity η A d hθm hθ (ω₁ := Prod.fst)
      measurable_fst (X := Prod.snd) measurable_snd ℓ
  exact transportCost_map_removedSites_le p hSm
    (C := {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1})
    (fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)) ν hint lam A d hFm
    (sum_edist_removedSitesDensity_le_two η A d hθm' hθ)
    (fun ω₁ hω₁ x y hx hy => sum_edist_removedSitesDensity_le η A d hθm' hθ ω₁ hω₁
      (fun i => (hx i).1) (fun i => (hx i).2) (fun i => (hy i).1) fun i => (hy i).2)
    νY hνY μ' (ae_iff.2 ((prob_compl_eq_zero_iff
      (measurableSet_setOf_ae_nonneg_integral_eq_one η)).2 hμ')) hD

end SpinGlasses

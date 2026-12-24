/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityIsing
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensityApproximation
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.IsingSpinDensity

/-!
# The cavity step of Section 6.4 for Ising spins

For the signs with the uniform law the mean of the density of a removed spin is its cavity ratio
(`integral_units_mul_marginalDensity_cavityDensity`), and the magnetization `w_ℓ` of (6.82) is the
mean of the density `w_ℓ` of Section 6.6 (`removedSitesField_eq_integral_removedSitesDensity`).
Taking means does not increase the transport cost, so Lemma 6.4.3, Proposition 6.4.4 and
Proposition 6.4.6 for the magnetizations follow from their forms for a general spin law.

## Main declarations

* `SpinGlasses.exists_transportCost_magnetizations_le`: Lemma 6.4.3, (6.80).
* `SpinGlasses.transportCost_removedSitesField_le`, `SpinGlasses.transportCost_cavityRatio_le`:
  Proposition 6.4.4, (6.83).
* `SpinGlasses.transportCost_removedSitesField_le_cavityOperator`: Proposition 6.4.6.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Sections 6.4 and 6.6.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal SpinDensity

namespace SpinGlasses

universe u w₂

local notation "η₀" => (uniformOn (Set.univ : Set ℤˣ))

/-- The mean of a family of functions in `L¹`. -/
local notation "𝔪" => (fun f i => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f i s ∂η₀)

section Bridge

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} {θ : T → (Fin p → ℤˣ) → ℝ} {Sθ : T → ℝ}

/-- **The mean of the density of a removed spin is its cavity ratio (6.77).** -/
theorem integral_units_mul_marginalDensity_cavityDensity (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (A : Finset ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (μ : Measure ({j // j ∉ A} → ℤˣ))
    [IsProbabilityMeasure μ] (ℓ : {j // ¬ j ∉ A}) :
    ∫ s : ℤˣ, ((s : ℤ) : ℝ) * marginalDensity η₀ (cavityDensity p θ A η₀ r t μ) ℓ s ∂η₀ =
      cavityRatio p θ A (not_not.1 ℓ.property) r t μ :=
  (integral_mul_marginalDensity (integrable_cavityDensity (fun _ => measurable_of_finite _) hθ A
    η₀ r t μ) (measurable_of_finite _) (M := 1) (fun _ => Int.abs_units_cast_le_one _) ℓ).trans
    (cavityRatio_eq_integral_mul_cavityDensity p hθ A _ r t μ).symm

/-- The density of the mean `x` clamped to `[-1, 1]` is a probability density. -/
theorem spinDensity_clamp_mem (x : ℝ) : 0 ≤ᵐ[η₀] spinDensity (max (-1) (min 1 x)) ∧
    ∫ s, spinDensity (max (-1) (min 1 x)) s ∂η₀ = 1 :=
  spinDensity_mem (abs_max_neg_min_left_le zero_le_one x)

/-- **The magnetization `w_ℓ` of (6.82) is the mean of the density `w_ℓ` of Section 6.6**, for the
densities of the clamped means. -/
theorem removedSitesField_eq_integral_removedSitesDensity (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}) :
    removedSitesField p θ A d ω₁ x ℓ = ∫ s : ℤˣ, ((s : ℤ) : ℝ) * removedSitesDensity p θ η₀ A d ω₁
      (fun i => spinDensity (max (-1) (min 1 (x i)))) ℓ s ∂η₀ := by
  simp only [removedSitesDensity, clipDensity_of_mem (spinDensity_clamp_mem _),
    withDensity_spinDensity (abs_max_neg_min_left_le zero_le_one _)]
  have := fun i => isProbabilityMeasure_spinLaw (abs_max_neg_min_left_le zero_le_one (x i))
  exact (integral_units_mul_marginalDensity_cavityDensity hθ A _ _ _ ℓ).symm

/-- The density of the clamped mean is a `1`-Lipschitz function of the mean. -/
theorem lipschitzWith_spinDensity_clamp :
    LipschitzWith 1 fun x : ℝ => spinDensity (max (-1) (min 1 x)) := by
  have h := isometry_spinDensity.lipschitzWith.comp ((LipschitzWith.id.const_min 1).const_max (-1))
  rwa [one_mul] at h

variable [MeasurableSpace T]

/-- The law of the magnetizations `w` is the law of the means of the densities `w`. -/
theorem map_removedSitesField_eq_map_removedSitesDensity (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (P : Measure ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)))
    (νY : Measure ({j // j ∉ A} → ℝ)) [IsProbabilityMeasure νY] :
    (P.prod νY).map (fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) =
      ((P.prod (νY.map fun x i => spinDensity (max (-1) (min 1 (x i))))).map
        fun z ℓ => removedSitesDensity p θ η₀ A d z.1 z.2 ℓ).map 𝔪 := by
  have hc : Measurable fun (x : {j // j ∉ A} → ℝ) i => spinDensity (max (-1) (min 1 (x i))) :=
    measurable_pi_iff.2 fun i =>
      lipschitzWith_spinDensity_clamp.continuous.measurable.comp (measurable_pi_apply i)
  have hF : Measurable fun (z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η₀)) ℓ => removedSitesDensity p θ η₀ A d z.1 z.2 ℓ :=
    measurable_pi_iff.2 fun ℓ =>
      measurable_removedSitesDensity η₀ A d hθm hθ measurable_fst measurable_snd ℓ
  have hP := Measure.map_prod_map P νY measurable_id hc
  rw [Measure.map_id] at hP
  rw [hP, Measure.map_map hF (measurable_id.prodMap hc),
    Measure.map_map measurable_integral_units_mul_apply (hF.comp (measurable_id.prodMap hc))]
  exact congrArg (fun F => Measure.map F _) (funext fun z => funext fun ℓ =>
    removedSitesField_eq_integral_removedSitesDensity hθ A d z.1 z.2 ℓ)

/-- The images of product measures of means are product measures of densities. -/
theorem map_pi_spinDensity_clamp {κ : Type*} [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : κ => μ).map (fun x i => spinDensity (max (-1) (min 1 (x i)))) =
      Measure.pi fun _ : κ => μ.map fun x => spinDensity (max (-1) (min 1 x)) := by
  have hm := lipschitzWith_spinDensity_clamp.continuous.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
  exact Measure.pi_map_pi (μ := fun _ : κ => μ) (f := fun _ x => spinDensity (max (-1) (min 1 x)))
    fun _ => hm.aemeasurable

end Bridge

/-- **Lemma 6.4.3, (6.80).** For `2 ≤ p < N` and `k = |A| < N`, under (6.10) and with rate
`γ = lam C(N - 1, p - 1) ≤ γ₀`, the `ℓ¹` transport cost between the laws of
`u = (⟨σ_ℓ⟩)_{ℓ ∈ A}` and of `v` is at most `k` times the per-site bound of
`exists_integral_abs_tilted_sub_cavityRatio_le`. -/
theorem exists_transportCost_magnetizations_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin p → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * γ₀ * p * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        p < Fintype.card ι → ∀ (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => ∫ σ, ((σ ℓ.val : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
              uniformOn (Set.univ : Set ℤˣ)).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))
          ((dilutedDisorder ι p ν lam).map
            fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.property) (fun I => (ω I).1)
                (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} =>
                ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
                  (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                    (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))) ≤
        ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * ((lam : ℝ) *
              ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, Real.exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1))) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_gibbsSiteDensities_le.{u, 0, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 ι _ _ A hkN hpN lam hlam
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hθm' : ∀ t, Measurable (θ t) := fun _ => measurable_of_finite _
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  have hUm : Measurable fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (ℓ : {j // ¬ j ∉ A}) => gibbsSiteDensity p θ η₀ (fun I => (ω I).1) (fun I => (ω I).2) ℓ.val :=
    measurable_pi_iff.2 fun ℓ =>
      (measurable_pi_apply ℓ.val).comp (measurable_gibbsSiteDensity η₀ hθm hθ')
  have hVm := measurable_marginalDensity_cavityDensity_marginals η₀ hθm hθ A (0, fun _ => t₀)
  refine (congrArg₂ (transportCost _) ?_ ?_).trans_le
    ((transportCost_map_integral_units_mul_le univ _ _).trans
      (hK hθm hSm hθ ν hU η₀ h610 A hkN hpN lam hlam))
  · rw [Measure.map_map measurable_integral_units_mul_apply hUm]
    exact congrArg (fun F => Measure.map F _) (funext fun ω => funext fun ℓ =>
      (integral_mul_gibbsSiteDensity η₀ _ _ hθm' hθ'
        (measurable_of_finite fun s : ℤˣ => ((s : ℤ) : ℝ)) Int.abs_units_cast_le_one ℓ.val).symm)
  · rw [Measure.map_map measurable_integral_units_mul_apply hVm]
    refine congrArg (fun F => Measure.map F _) (funext fun ω => funext fun ℓ => ?_)
    have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η₀ ω
    have : ∀ k : {j // j ∉ A}, IsProbabilityMeasure (((Measure.pi fun _ : {j // j ∉ A} =>
        η₀).tilted (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
    exact (integral_units_mul_marginalDensity_cavityDensity hθ A _ _ _ ℓ).symm

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- **Proposition 6.4.4, mixture coupling for `w(ω₁, ·)`.** Let `ν` be the law of the marks, with
`|θ_t| ≤ S(t)` and `S e^{2S}` integrable, `ω₁ ~ ⊗_{I meeting A} (Po(lam) ⊗ ν^ℕ)` the clause data
of the clauses meeting `A`, `νY` a probability measure on the means of the sites outside `A` (the
law of `Y = (⟨σ_i⟩_-)`) and `μ'` the law `μ_-`. If `D s` bounds the `ℓ¹` transport cost between
`νY` and `μ'^{⊗}` on the coordinates in `s`, the laws of `w(ω₁, Y)` and `w(ω₁, X)`,
`X ~ μ'^{⊗}`, are at `ℓ¹` transport cost at most `2 E[S e^{2S}] E D(J) + 2 k P(Ω)`, `J` the union
of the blocks. -/
theorem transportCost_removedSitesField_le (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (νY : Measure ({j // j ∉ A} → ℝ))
    [IsProbabilityMeasure νY] (μ' : Measure ℝ) [IsProbabilityMeasure μ']
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → ℝ) × ({j // j ∉ A} → ℝ) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i)) νY
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod νY).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ)
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  have hm := lipschitzWith_spinDensity_clamp.continuous.measurable
  have hc : Measurable fun (x : {j // j ∉ A} → ℝ) i => spinDensity (max (-1) (min 1 (x i))) :=
    measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have := (Measure.isProbabilityMeasure_map_iff (μ := νY) hc.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ') hm.aemeasurable).2 inferInstance
  have hS := measurableSet_setOf_ae_nonneg_integral_eq_one η₀
  rw [map_removedSitesField_eq_map_removedSitesDensity hθm hθ,
    map_removedSitesField_eq_map_removedSitesDensity hθm hθ, map_pi_spinDensity_clamp]
  refine (transportCost_map_integral_units_mul_le univ _ _).trans
    (transportCost_removedSitesDensity_le p hθm hSm hθ ν hint lam A d η₀ _ ?_ _ ?_ fun s => ?_)
  · exact ae_all_iff.2 fun i => (ae_map_iff hc.aemeasurable (measurable_pi_apply i hS)).2
      (ae_of_all _ fun x => spinDensity_clamp_mem (x i))
  · rw [Measure.map_apply hm hS]
    exact (congrArg μ' (Set.eq_univ_of_forall spinDensity_clamp_mem)).trans measure_univ
  · rw [← map_pi_spinDensity_clamp]
    refine ((transportCost_map_le hc hc (by fun_prop) _ _).trans (transportCost_mono fun z =>
      sum_le_sum fun i _ => ?_)).trans (hD s)
    simpa using lipschitzWith_spinDensity_clamp (z.1 i) (z.2 i)

/-- **Proposition 6.4.4 (6.83), for the law of `v` over the disorder of all clauses.** Let the
clauses be i.i.d. `Po(lam) ⊗ ν^ℕ`, `v_ℓ` the ratio (6.77) under the product of the marginals of
the Gibbs measure of the smaller system (the vector `v` of Lemma 6.4.3) and `w` the same ratio under
the product measure with the independent means `X_i ~ μ'`. If `D s` bounds the `ℓ¹` transport cost
between the law of the magnetizations `Y = (⟨σ_i⟩_-)` of the smaller system and `μ'^{⊗}` on the
coordinates in `s`, then
`d(L(v), L(w)) ≤ 2 E[S e^{2S}] E D(J) + 2 k P(Ω)`, `J = ⋃_j I_j`. -/
theorem transportCost_cavityRatio_le (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (μ' : Measure ℝ) [IsProbabilityMeasure μ']
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → ℝ) × ({j // j ∉ A} → ℝ) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i))
      ((Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        fun ω₀ k => ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)))
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      ((dilutedDisorder ι p ν lam).map
        (fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.property) (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  rw [dilutedDisorder, map_pi_clauses_cavityRatio_eq p hθm A d]
  have hYm : Measurable fun ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T) =>
      fun k : {j // j ∉ A} => ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) :=
    measurable_pi_iff.2 fun k => measurable_integral_tilted_dilutedEnergy (ι := {j // j ∉ A}) p hθm
      (f := fun σ => ((σ k : ℤ) : ℝ)) (measurable_of_finite _) _
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ :
    {J : Finset {j // j ∉ A} // J.card = p} => (poissonMeasure lam).prod
      (Measure.infinitePi fun _ : ℕ => ν)) hYm.aemeasurable).2 inferInstance
  exact transportCost_removedSitesField_le p hθm hSm hθ ν hint lam A d _ μ' hD

/-- The law of the densities `w` depends on the marks only through the functions `θ t`. -/
theorem map_removedSitesDensity_comp_marks {T' α : Type*} [MeasurableSpace T'] [MeasurableSpace α]
    {p : ℕ} (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
    [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ' : T' → (Fin p → α) → ℝ} (hθ'm : Measurable (Function.uncurry θ')) {Sθ' : T' → ℝ}
    (hθ' : ∀ t x, |θ' t x| ≤ Sθ' t) {f : T → T'} (hf : Measurable f) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) (A : Finset ι) (d : ℕ × (ℕ → T))
    (μ : Measure ({j // j ∉ A} → Lp ℝ 1 η)) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod μ).map
        (fun z ℓ => removedSitesDensity p (fun t => θ' (f t)) η A d z.1 z.2 ℓ) =
    ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν.map f)).prod μ).map
        (fun z ℓ => removedSitesDensity p θ' η A (d.1, f ∘ d.2) z.1 z.2 ℓ) := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hg : Measurable (Prod.map id (f ∘ ·) : ℕ × (ℕ → T) → ℕ × (ℕ → T')) := by fun_prop
  have hG : Measurable fun (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      ℕ × (ℕ → T)) I => Prod.map id (f ∘ ·) (ω₁ I) :=
    measurable_pi_iff.2 fun I => hg.comp (measurable_pi_apply I)
  have hP := Measure.pi_map_pi (μ := fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.val A} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (f := fun _ => Prod.map id (f ∘ ·)) fun _ => hg.aemeasurable
  rw [Measure.map_prod_infinitePi_comp _ _ hf] at hP
  have hF : Measurable fun (z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      ℕ × (ℕ → T')) × ({j // j ∉ A} → Lp ℝ 1 η)) ℓ =>
        removedSitesDensity p θ' η A (d.1, f ∘ d.2) z.1 z.2 ℓ :=
    measurable_pi_iff.2 fun ℓ =>
      measurable_removedSitesDensity η A _ hθ'm hθ' measurable_fst measurable_snd ℓ
  have hprod := Measure.map_prod_map (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.val A} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) μ hG
    measurable_id
  rw [Measure.map_id] at hprod
  rw [← hP, hprod, Measure.map_map hF (hG.prodMap measurable_id)]
  refine congrArg (fun F => Measure.map F _) (funext fun z => funext fun ℓ => ?_)
  have hglue : ∀ I, glueDisorder p A (fun _ => (d.1, f ∘ d.2))
      (fun I => Prod.map id (f ∘ ·) (z.1 I)) I =
        Prod.map id (f ∘ ·) (glueDisorder p A (fun _ => d) z.1 I) := fun I => by
    simp only [glueDisorder]; split <;> rfl
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, removedSitesDensity, hglue]
  rfl

/-- **Proposition 6.4.6.** -/
theorem transportCost_removedSitesField_le_cavityOperator (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (A : Finset ι) (lam γ : ℝ≥0) (hγ : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ)
    (hA : A.card < Fintype.card ι) (hq : q + 1 < Fintype.card ι) (d : ℕ × (ℕ → T))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μ) ≤
      ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
        2 * A.card * dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A) := by
  have hθ0 : Measurable θ :=
    measurable_pi_iff.2 fun x => hθm.comp (measurable_id.prodMk measurable_const)
  have : IsProbabilityMeasure (ν.map θ) :=
    (Measure.isProbabilityMeasure_map_iff hθ0.aemeasurable).2 inferInstance
  have hem : Measurable (Function.uncurry fun g : (Fin (q + 1) → ℤˣ) → ℝ => g) :=
    measurable_from_prod_countable_left fun x => measurable_pi_apply x
  have heb : ∀ (g : (Fin (q + 1) → ℤˣ) → ℝ) x, |g x| ≤ ∑ y, |g y| := fun g x =>
    single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) (mem_univ x)
  have hd := isometry_spinDensity.continuous.measurable
  have hclamp : μ.map (fun x => spinDensity (max (-1) (min 1 x))) = μ.map spinDensity :=
    Measure.map_congr <| by
      filter_upwards [(mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ] with x hx
      rw [min_eq_right hx.2, max_eq_right hx.1]
  have hμ' := map_spinDensity_mem hμ
  have key := transportCost_removedSitesDensity_le_cavityOperator η₀ hem heb (ν.map θ)
    (fun ψ => ⟨fun g s => g (s ∘ ψ), by fun_prop, by
      rw [Measure.map_map (by fun_prop) hθ0]; exact hperm ψ, fun _ _ => rfl⟩)
    A lam γ hγ hA hq (d.1, θ ∘ d.2) (μ.map spinDensity) hμ'
  have hbad : dilutedDisorder ι (q + 1) (ν.map θ) lam (removedSitesBad (q + 1) A) =
      dilutedDisorder ι (q + 1) ν lam (removedSitesBad (q + 1) A) := by
    rw [← map_dilutedDisorder_comp_marks hθ0 ν lam,
      Measure.map_apply (measurable_prodMap_comp_disorder hθ0) (measurableSet_removedSitesBad _ A)]
    rfl
  rw [hbad, ← continuousSpinOperator_comp_marks η₀ hθ0 (fun _ => rfl) hem
      (fun g x => le_of_abs_le (heb g x)) ν γ _ hμ',
    ← map_removedSitesDensity_comp_marks η₀ hem heb hθ0 ν lam A d,
    continuousSpinOperator_map_spinDensity hθm hθ ν γ hμ] at key
  rw [map_removedSitesField_eq_map_removedSitesDensity hθm hθ, map_pi_spinDensity_clamp, hclamp,
    ← map_pi_map_spinDensity (dilutedFieldOperator θ ν γ μ)]
  exact (transportCost_map_integral_units_mul_le univ _ _).trans key

end SpinGlasses

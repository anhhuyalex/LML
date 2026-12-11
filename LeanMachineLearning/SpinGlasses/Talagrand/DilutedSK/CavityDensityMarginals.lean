/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField

/-!
# Marginals of the cavity density of the removed spins

The disorder-averaged `L¹` distance between the cavity density of the removed spins under the
Gibbs measure and the product of its one-site marginals
(`exists_integral_integral_abs_cavityDensity_sub_prod_marginals_le`), and the `L¹` distance of
each one-site marginal to the one-site marginal under the product of the marginals of the Gibbs
measure (`exists_integral_integral_abs_marginal_sub_le`): the two estimates of Talagrand's
Proposition 6.6.7, with the explicit constants of the approximation by a product measure
(`exists_integral_integral_abs_cavityDensity_sub_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

section PerDisorder

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X] {p : ℕ}
  {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}

omit [MeasurableSpace X] in
/-- A probability measure for the Gibbs measure of the system outside `A`. -/
theorem isProbabilityMeasure_tilted_dilutedEnergy_restrictClause [MeasurableSpace X]
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable
    (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
    (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))

/-- Off the rare event, the `L¹` distance of the cavity density under the Gibbs measure to the
product of its marginals is at most `1 + k` times its distance to the cavity density under the
product of the marginals of the Gibbs measure. -/
theorem integral_abs_cavityDensity_sub_prod_marginals_le_of_not_mem_bad
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] {ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)}
    (hω : ω ∉ removedSitesBad p A) :
    ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
        ∏ ℓ : {j // ¬ j ∉ A}, ∫ ε', cavityDensity p θ A η (fun I => (ω I).1)
          (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))) (Function.update ε' ℓ (ε ℓ))
            ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ≤
      (1 + Fintype.card {j // ¬ j ∉ A}) * ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1)
          (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
        cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ A η ω
  obtain ⟨lab, hlab⟩ := exists_label_of_not_mem_removedSitesBad p A hω
  obtain ⟨hJ, -⟩ := removedSitesBad_blocks p A hω
  exact integral_abs_cavityDensity_sub_prod_integral_update_le p hθm hθ A η (fun I => (ω I).1)
    (fun I => (ω I).2) lab hlab (fun j j' h => hJ (fun hjj => h (hjj ▸ rfl))) _

/-- On the rare event the distance is at most `2` (two probability densities). -/
theorem integral_abs_cavityDensity_sub_prod_marginals_le_two
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
        ∏ ℓ : {j // ¬ j ∉ A}, ∫ ε', cavityDensity p θ A η (fun I => (ω I).1)
          (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
              (fun I => (ω (restrictClause A I)).2))) (Function.update ε' ℓ (ε ℓ))
            ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ≤ 2 := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ A η ω
  exact integral_abs_sub_prod_integral_update_le_two η (cavityDensity_nonneg A η _ _ _)
    (integrable_cavityDensity hθm hθ A η _ _ _) (integral_cavityDensity hθm hθ A η _ _ _)

end PerDisorder

/-- **Distance of the cavity density to the product of its marginals (6.159).** Averaged over the
disorder, the `L¹(η^{⊗ A})` distance of the cavity density of the removed spins under the Gibbs
measure to the product of its one-site marginals is at most `1 + |A|` times the bound of
`exists_integral_integral_abs_cavityDensity_sub_le`, plus `2` times the bound on the probability of
the rare event of a clause meeting `A` twice or two removed sites sharing a term. -/
theorem exists_integral_integral_abs_cavityDensity_sub_prod_marginals_le (p : ℕ) (hp : 2 ≤ p)
    (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι),
        A.card < Fintype.card ι → p < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∫ ω, ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
              ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
                (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
            ∏ ℓ : {j // ¬ j ∉ A}, ∫ ε', cavityDensity p θ A η (fun I => (ω I).1)
              (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                  (fun I => (ω (restrictClause A I)).2))) (Function.update ε' ℓ (ε ℓ))
                ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)|
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          (1 + A.card) * (K * ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1)) + ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1))) ^ 2) / (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
            2 * ((A.card : ℝ) ^ 2 * (p - 1) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1)) + A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
              (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1)) ^ 2) / (Fintype.card ι - 1)) +
          2 * (((A.card : ℝ) ^ 2 * (p - 1) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1)) + A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
              (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose
              (p - 1)) ^ 2) / (Fintype.card ι - 1)) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_cavityDensity_sub_le.{u, w₁, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro X T _ _ θ hθm Sθ hSm hθ ν _ hUi η _ h610 ι _ _ A hkN hpN _ lam hlam
  have h65 := hK hθm hSm hθ ν hUi η h610 A hkN hpN lam hlam
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set P := Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hP
  have hcard : Fintype.card {j // ¬ j ∉ A} = A.card := by simp
  have hFint := integrable_integral_abs_cavityDensity_sub hθm hθ A η P
  have hΩ := measurableSet_removedSitesBad (T := T) p A
  set γ : ℝ := (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) with hγ
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (p : ℝ) < Fintype.card ι := by exact_mod_cast hpN
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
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
  have hPb2 : Pb ≤ ((A.card : ℝ) ^ 2 * (p - 1) * γ + A.card * γ ^ 2 +
      (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * γ ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]; linarith
  have hk0 : (0 : ℝ) ≤ 1 + A.card := by positivity
  -- the pointwise bound `H ≤ (1 + k) F + 2 · 1_Ω`
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun ε =>
    abs_nonneg _) (g := fun ω => (1 + A.card) * ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1)
      (fun I => (ω I).2) ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
      cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
        (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) +
      2 * (removedSitesBad p A).indicator (fun _ => (1 : ℝ)) ω)
    ((hFint.const_mul _).add (((integrable_const (1 : ℝ)).indicator hΩ).const_mul 2))
    (ae_of_all _ fun ω => ?_)) ?_
  · simp only
    by_cases hω : ω ∈ removedSitesBad p A
    · have h2 := integral_abs_cavityDensity_sub_prod_marginals_le_two hθm' hθ A η ω
      have hF0 : 0 ≤ ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
          ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
            (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
          cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
            (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
        integral_nonneg fun _ => abs_nonneg _
      rw [Set.indicator_of_mem hω]
      have := mul_nonneg hk0 hF0
      linarith
    · have h1 := integral_abs_cavityDensity_sub_prod_marginals_le_of_not_mem_bad hθm' hθ A η hω
      rw [Set.indicator_of_notMem hω]
      rw [hcard] at h1
      linarith
  · rw [integral_add (hFint.const_mul _) (((integrable_const (1 : ℝ)).indicator hΩ).const_mul 2),
      integral_const_mul, integral_const_mul, integral_indicator hΩ]
    simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      smul_eq_mul, mul_one, Measure.real]
    have h4 := mul_le_mul_of_nonneg_left h65 hk0
    have h3 := mul_le_mul_of_nonneg_left hPb2 (by norm_num : (0 : ℝ) ≤ 2)
    have h5 : Pb = (P (removedSitesBad p A)).toReal := rfl
    linarith

/-- **Distance of the one-site marginals to those under the product of the marginals (6.160).**
Averaged over the disorder, the `L¹(η)` distance between the one-site marginal of the removed spin
`ℓ` of the cavity density under the Gibbs measure and the one under the product of the one-site
marginals of the Gibbs measure is at most the bound of
`exists_integral_integral_abs_cavityDensity_sub_le`: integrating out the other removed spins is a
contraction of `L¹` (`integral_abs_integral_update_sub_le`). -/
theorem exists_integral_integral_abs_marginal_sub_le (p : ℕ) (hp : 2 ≤ p)
    (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι),
        A.card < Fintype.card ι → p < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∀ (ℓ : {j // ¬ j ∉ A}),
        ∫ ω, ∫ y, |∫ ε', cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
              ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
                (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2)))
                (Function.update ε' ℓ y) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) -
            ∫ ε', cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                  (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))
                (Function.update ε' ℓ y) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)| ∂η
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
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_cavityDensity_sub_le.{u, w₁, w₂} p hp γ₀
  refine ⟨K, hK0, ?_⟩
  intro X T _ _ θ hθm Sθ hSm hθ ν _ hUi η _ h610 ι _ _ A hkN hpN _ lam hlam ℓ
  have h65 := hK hθm hSm hθ ν hUi η h610 A hkN hpN lam hlam
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun y =>
    abs_nonneg _) (integrable_integral_abs_cavityDensity_sub hθm hθ A η _)
    (ae_of_all _ fun ω => ?_)) h65
  have hGp := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
  have hPp : IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
      ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                  (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) := by
    have : ∀ k, IsProbabilityMeasure (((Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2))).map (fun σ : {j // j ∉ A} → X => σ k)) :=
      fun k => (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2
        inferInstance
    infer_instance
  exact integral_abs_integral_update_sub_le (fun _ : {j // ¬ j ∉ A} => η) ℓ
    (integrable_cavityDensity hθm' hθ A η _ _ _) (integrable_cavityDensity hθm' hθ A η _ _ _)

end SpinGlasses

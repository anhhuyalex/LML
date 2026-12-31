/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.CountablyGeneratedPi
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityStep
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricRecursion
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment

/-!
# The recursion (6.97) for the cost of Theorem 6.6.8

The cavity step of `ContinuousCavityStep` assembled with the rare event bound (6.79), the number of
terms (a Poisson count) and the elementary arithmetic of `ReplicaSymmetricRecursion` (shared, the
arithmetic does not involve the spins) gives the recursion hypothesis of
`cost_le_of_poisson_recursion` for `continuousSpinCost`, conditional on the estimate `h646` of the
law of `w` by `T_γ(μ_-)^{⊗ A}` (the analogue of Proposition 6.4.6).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.97)-(6.103), Section 6.6.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

/-- **One cavity step in real form, for continuous spins.** For a system of `N ≥ 2 (q + 1) k²`
sites and a set `A` of `k ≥ 1` sites, the cost is at most `k³ A₀ / N + B E D(N - k, q r)` with `r`
a Poisson count of mean `k γ` (the estimate (6.97)), where `D` bounds the cost of every set of
sites of the smaller systems, given the estimate `h646` (the analogue of Proposition 6.4.6) on the
law of the densities `w`. -/
theorem exists_toReal_transportCost_le_continuous (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μs],
        μs {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 →
        transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * dilutedDisorder ι (q + 1) ν lam
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ Dm : ℕ → ℝ, (∀ n, 0 ≤ Dm n) → (∀ n, Dm n ≤ 2 * n) → Monotone Dm →
      ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → 1 ≤ k →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = N → ∀ lam γ : ℝ≥0,
      (lam : ℝ) * (N - 1).choose q = γ → γ ≤ γ₀ →
      (∀ γ' : ℝ≥0, γ' ≤ γ₀ → ∀ n, continuousSpinCost η θ ν γ' (N - k) n ≤ Dm n) →
      ∀ A : Finset ι, A.card = k → ∀ {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ],
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 → continuousSpinOperator η θ ν γ μ = μ →
      (transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) *
        ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_siteDensityLaw_le_chain.{w₁, w₂} q hq (γ₀ : ℝ)
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono
    N k
    hNk hk1 ι _ _ hN lam γ hlam hγ hDmc A hAk μ _ hμ hfix
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  obtain ⟨hkk, hpN, γs, hγsγ, hrate, h652⟩ :=
    exists_rate_removed_sites hNk hq hk1 hlam hγ hS0 hU h610
  have hAcard : A.card < Fintype.card ι := by rw [hAk, hN]; exact hkk
  have hpcard : q + 1 < Fintype.card ι := by rw [hN]; exact hpN
  have hcard : Fintype.card {j // j ∉ A} = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hAk, hN]
  have hγs' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose q = γs := by
    rw [hcard]; exact hrate
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU
  obtain ⟨μs, ⟨⟨hμsp, hμs⟩, hfixs⟩, -⟩ :=
    existsUnique_continuousSpinOperator_fixedPoint (η := η) hθm hθ hSm ν γs hint2 h652
  have hD : ∀ s : Finset {j // j ∉ A},
      transportCost (fun z : ({j // j ∉ A} → Lp ℝ 1 η) × ({j // j ∉ A} → Lp ℝ 1 η) => ∑ i ∈ s,
          edist (z.1 i) (z.2 i))
        (siteDensityLaw η θ ν lam {j // j ∉ A}) (Measure.pi fun _ => μs) ≤
        ENNReal.ofReal (Dm s.card) := by
    intro s
    have h1 := toReal_transportCost_le_continuousSpinCost (η := η) (ι := {j // j ∉ A}) hθm hθ
      hcard hrate
      (le_refl s.card) hμs hfixs
    have h2 : continuousSpinCost η θ ν γs (N - k) s.card ≤ Dm s.card :=
      hDmc γs (hγsγ.trans hγ) _
    have hfin := ne_top_of_le_ne_top (by finiteness)
      (transportCost_siteDensityLaw_le (η := η) hθm hθ' ν lam {j // j ∉ A} s μs hμs)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  let _ : MeasurableSpace (Finset {j // j ∉ A}) := ⊤
  have : MeasurableSingletonClass (Finset {j // j ∉ A}) := ⟨fun _ => trivial⟩
  exact toReal_cost_le_of_cavity_chain hq hk1 hNk hN hAk hlam hγ hpN ν hK0
    (integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le)
    (integral_nonneg fun t => (Real.exp_pos _).le) hA₀ hA₀' hDm0 hDm2 hDmmono
    (hK hθm hSm hθ ν hU η h610 A hAcard hpcard lam γ γs (hN ▸ hlam) hγ hγs'
      (0, fun _ => t₀) hμ hμs hfix hfixs hD (h646 A lam γ (hN ▸ hlam) hγ hAcard hpcard
        (0, fun _ => t₀) hμs))

/-- **The recursion hypothesis (6.97) of `cost_le_of_poisson_recursion`**, for the cost
`continuousSpinCost`, conditional on the estimate `h646` (the analogue of Proposition 6.4.6). -/
theorem exists_continuousSpinCost_recursion (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μs],
        μs {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 →
        transportCost (fun z : ({j // ¬ j ∉ A} → Lp ℝ 1 η) × ({j // ¬ j ∉ A} → Lp ℝ 1 η) => ∑ ℓ,
            edist (z.1 ℓ) (z.2 ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * dilutedDisorder ι (q + 1) ν lam
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ γ ≤ γ₀, ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧
        continuousSpinCost η θ ν γ N k ≤ k ^ 3 * A₀ / N +
          4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * ∫ r : ℕ,
            (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, continuousSpinCost η θ ν γ' (N - k) (r * (q + 1 - 1)))
              ∂poissonMeasure m := by
  obtain ⟨K, hK0, hK⟩ := exists_toReal_transportCost_le_continuous.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ h610 h646 A₀ hA₀ hA₀' γ hγ N k hNk
  have hθ' : ∀ t x, θ t x ≤ Sθ t := fun t x => le_of_abs_le (hθ t x)
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  set E : ℝ := ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν with hE
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  refine exists_poisson_recursion_of_step (c := continuousSpinCost η θ ν)
    (fun γ N k => continuousSpinCost_nonneg γ N k) (fun γ N k => continuousSpinCost_le hθm hθ γ N k)
    (fun γ N _ _ h => continuousSpinCost_mono hθm hθ γ N h) hγ fun Dm hDm0 hDm2 hDmmono hDmc => ?_
  have hInt0 : 0 ≤ ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) :=
    integral_nonneg fun r => hDm0 _
  have hRHS0 : 0 ≤ (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
      ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    have : (0 : ℝ) ≤ A₀ := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    positivity
  refine Real.sSup_le ?_ hRHS0
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  have hkN : k ≤ N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · calc k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
        _ ≤ 2 * (q + 1) * k ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ N := hNk
  have hmain : ∀ A : Finset ι, A.card = k →
      (transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
        ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    intro A hAk
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have h := transportCost_siteDensityLaw_le (η := η) hθm hθ' ν lam ι A μ hμ
      rw [hAk, hk0] at h
      have h0 : transportCost (fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => ∑ i ∈ A,
          edist (z.1 i) (z.2 i))
          (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ) = 0 := by
        simpa using h
      rw [h0]
      simpa using hRHS0
    exact hK hθm hSm hθ ν hU η h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono N k hNk hk1 hN lam γ
      hlam hγ hDmc A hAk hμ hfix
  obtain ⟨A', hAA', hA'k⟩ := Finset.exists_superset_card_eq hA (hN ▸ hkN : k ≤ Fintype.card ι)
  refine le_trans ?_ (hmain A' hA'k)
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (transportCost_siteDensityLaw_le (η := η) hθm hθ' ν lam ι A' μ hμ)
  exact ENNReal.toReal_mono hfin (transportCost_mono fun _ =>
    Finset.sum_le_sum_of_subset hAA')


end SpinGlasses

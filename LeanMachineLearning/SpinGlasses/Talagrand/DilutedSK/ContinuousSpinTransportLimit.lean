/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentLimitClosed
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityTestFunctions
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ExpLipschitzDensityCompact
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Monotone
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensityLaw

/-!
# Theorem 6.7.13 for the continuous-spin operator

The set `𝒟 = 𝒟[η]` of probability densities is a complete separable metric space of diameter at
most `2`, and `T = continuousSpinOperator` is Lipschitz for the transport cost on measures
concentrated on `𝒟` (`transportCost_continuousSpinOperator_le`). The functions
`Y ↦ ∫ f Y dη`, `f` a continuous function with `|f| ≤ 1`, are `1`-Lipschitz on `𝒟`, bounded by `1`
and separate its points. The abstract theorem `tendsto_transportCost_of_moments` therefore gives
Talagrand's Theorem 6.7.13 (6.220) for a tight sequence of laws `μ N` on `𝒟` whose moments
`∫ ∏_s ∫ f_s Y dη dμ N` are asymptotically invariant under `T` (the conclusion (6.204) of
Theorem 6.7.9).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  {T : Type*} [MeasurableSpace T] {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}

/-- **Theorem 6.7.13 for the continuous-spin operator (6.220).** Let `μ N` be probability measures
on `L¹(η)` concentrated on the probability densities `𝒟`, forming a tight sequence (the hypothesis
(6.221) via Lemmas 6.7.15-6.7.16), whose moments
`∫ ∏_s ∫ f_s Y dη dμ N` (`f_s` continuous with `|f_s| ≤ 1`) are asymptotically equal to those of
`T (μ N)`, `T = continuousSpinOperator` (this is the conclusion (6.204) of Theorem 6.7.9, the
hypothesis `h679`). Then the transport cost between `μ N` and `T (μ N)` tends to `0`. -/
theorem tendsto_transportCost_continuousSpinOperator_of_moments (η : Measure α)
    [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞)
    (μ : ℕ → Measure (Lp ℝ 1 η)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμC : ∀ N, μ N {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (Lp ℝ 1 η), IsCompact K ∧ ∀ N, μ N Kᶜ ≤ ε)
    (h679 : ∀ l : List {f : α →ᵇ ℝ // ‖f‖ ≤ 1}, Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂μ N -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂(continuousSpinOperator η θ ν γ (μ N)))
      atTop (𝓝 0)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 η => edist a b) (μ N)
      (continuousSpinOperator η θ ν γ (μ N))) atTop (𝓝 0) := by
  have hCc := isClosed_setOf_ae_nonneg_integral_eq_one η
  have hTle := fun (ρ ρ' : Measure (Lp ℝ 1 η)) (_ : IsProbabilityMeasure ρ)
    (_ : IsProbabilityMeasure ρ') (h₁ : ρ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (h₂ : ρ' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) =>
    transportCost_continuousSpinOperator_le (ν := ν) (γ := γ) hθm hθ hSm hA ρ ρ' h₁ h₂
  have hbd : ∀ f : {f : α →ᵇ ℝ // ‖f‖ ≤ 1}, ∀ x, |f.1 x| ≤ 1 := fun f x => by
    simpa using (f.1.norm_coe_le_norm x).trans f.2
  refine tendsto_transportCost_of_moments_of_isClosed_of_lipschitz hCc
    (by obtain ⟨f, hf⟩ := exists_ae_nonneg_integral_eq_one (η := η); exact ⟨f, hf⟩)
    (D := 2) (fun f hf g hg => edist_le_two_of_ae_nonneg_of_integral_eq_one hf.1 hf.2 hg.1 hg.2)
    ENNReal.ofNat_ne_top (continuousSpinOperator η θ ν γ)
    (fun ρ _ hρ => ⟨inferInstance, continuousSpinOperator_densities ν γ ρ hθm hθ hρ⟩)
    (Λ := γ * q * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)) hA)
    hTle
    (fun (f : {f : α →ᵇ ℝ // ‖f‖ ≤ 1}) (Y : Lp ℝ 1 η) => ∫ x, f.1 x * Y x ∂η) ?_ ?_ ?_ μ hμC
    htight h679
  · intro f Y hY
    exact abs_integral_mul_le_one f.1.continuous.aestronglyMeasurable (hbd f) hY.1 hY.2
  · intro f
    refine LipschitzOnWith.of_dist_le_mul fun Y _ Y' _ => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_integral_mul_sub_le f.1.continuous.aestronglyMeasurable (hbd f) Y Y'
  · intro Y hY Y' hY' hne
    obtain ⟨f, hf1, hf⟩ := exists_integral_mul_ne_of_ne hY.1 hY'.1 hne
    exact ⟨⟨f, hf1⟩, hf⟩

universe u

/-- **Theorem 6.7.13 for the diluted continuous-spin model (6.220).** Let `ι N` be the sites of the
`N`-th system, `i N` a site, `θ` non positive and `A`-Lipschitz (Lemma 6.7.4), bounded by `Sθ`,
`η` a probability on `ℝ` with all exponential moments, and `μ N` the law, under the disorder, of
the density `Y N ω ∈ L¹(η)` of the spin `σ (i N)` under the Gibbs measure: the measure `μ_N` of
Section 6.7. If the mean number `lam N * #{clauses through i N}` of terms through the site is
bounded by `γ₀`, then `μ_N` is tight (Lemmas 6.7.15 and 6.7.16), and if the moments of `μ_N` are
asymptotically invariant under `T = continuousSpinOperator` (the conclusion (6.204) of
Theorem 6.7.9, here the hypothesis `h679`), then the transport cost between `μ_N` and `T μ_N`
tends to `0`. -/
theorem tendsto_transportCost_continuousSpinOperator_of_gibbs_moments
    {ι : ℕ → Type u} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    {T : Type*} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℝ) → ℝ} {Sθ : T → ℝ} {A : ℝ≥0}
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : ∀ c : ℝ, Integrable (fun x => exp (c * |x|)) η)
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hint : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞)
    (lam : ℕ → ℝ≥0) (γ₀ : ℝ≥0)
    (hlam : ∀ N, lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1} ≤ γ₀)
    (Y : ∀ N, ({I : Finset (ι N) // I.card = q + 1} → ℕ × (ℕ → T)) → Lp ℝ 1 η)
    (hY0 : ∀ N ω, 0 ≤ᵐ[η] Y N ω)
    (hYlaw : ∀ N ω, ((Measure.pi fun _ : ι N => η).tilted
        (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2))).map (fun σ => σ (i N)) =
      η.withDensity fun x => ENNReal.ofReal (Y N ω x))
    (μ : ℕ → Measure (Lp ℝ 1 η))
    (hμ : ∀ N, μ N = (dilutedDisorder (ι N) (q + 1) ν (lam N)).map (Y N))
    (h679 : ∀ l : List {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1}, Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂μ N -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂(continuousSpinOperator η θ ν γ (μ N)))
      atTop (𝓝 0)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 η => edist a b) (μ N)
      (continuousSpinOperator η θ ν γ (μ N))) atTop (𝓝 0) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  -- the canonical site density class, and the bound (6.221), for each `N`
  have key : ∀ N, ∃ Yc : ({I : Finset (ι N) // I.card = q + 1} → ℕ × (ℕ → T)) → Lp ℝ 1 η,
      Measurable Yc ∧ (∀ ω, 0 ≤ᵐ[η] Yc ω ∧ ∫ x, Yc ω x ∂η = 1) ∧ Yc = Y N ∧
      ∀ k : ℕ, poissonMeasure (lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1})
        {n | n ≤ k} ≤ (dilutedDisorder (ι N) (q + 1) ν (lam N)).map Yc
          {D | 0 ≤ᵐ[η] D ∧ ∫ x, D x ∂η = 1 ∧
            ∃ f : ℝ → ℝ, f =ᵐ[η] D ∧ ∀ x y, f y ≤ f x * exp (k * A * |y - x|)} := by
    intro N
    obtain ⟨Yc, hm, h1, hl, hp⟩ := exists_measurable_gibbsSiteDensityClass (ι := ι N) (q + 1) hθm
      hA hθ0 η ν (lam N) (i N)
    refine ⟨Yc, hm, h1, funext fun ω => eq_of_withDensity_ofReal_eq (h1 ω).1 (hY0 N ω)
      ((hl ω).symm.trans (hYlaw N ω)), fun k => ?_⟩
    simpa only [Real.dist_eq] using hp k
  choose Yc hYcm hYc1 hYcY hYcpo using key
  have hμY : ∀ N, μ N = (dilutedDisorder (ι N) (q + 1) ν (lam N)).map (Yc N) := fun N => by
    rw [hμ, hYcY N]
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N => by rw [hμ N]; infer_instance
  have hμC : ∀ N, μ N {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 := fun N => by
    rw [hμY N, Measure.map_apply (hYcm N) hCm]
    have : (Yc N) ⁻¹' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = Set.univ :=
      Set.eq_univ_of_forall fun ω => hYc1 N ω
    rw [this, measure_univ]
  refine tendsto_transportCost_continuousSpinOperator_of_moments η hθm hθ hSm ν γ hint μ hμC ?_
    h679
  intro ε hε
  obtain ⟨k, hk⟩ := exists_poissonMeasure_Ioi_le γ₀ hε
  set K : Set (Lp ℝ 1 η) := {D | 0 ≤ᵐ[η] D ∧ ∫ x, D x ∂η = 1 ∧
    ∃ f : ℝ → ℝ, f =ᵐ[η] D ∧ ∀ x y, f y ≤ f x * exp (k * A * |y - x|)} with hK
  have hKc : IsCompact K :=
    isCompact_exp_lipschitz_densities η hη (B := (k : ℝ) * A) (by positivity)
  refine ⟨K, hKc, fun N => ?_⟩
  have hle : μ N K ≥ poissonMeasure (lam N * #{I : {I : Finset (ι N) // I.card = q + 1} |
      i N ∈ I.1}) {n | n ≤ k} := by
    rw [hμY N]
    exact hYcpo N k
  calc μ N Kᶜ = 1 - μ N K := prob_compl_eq_one_sub hKc.isClosed.measurableSet
    _ ≤ 1 - poissonMeasure (lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1})
        {n | n ≤ k} := tsub_le_tsub_left hle 1
    _ = poissonMeasure (lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1})
        (Set.Ioi k) := by
      rw [← prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
      congr 1
      ext n
      simp
    _ ≤ ε := hk _ (hlam N)

end SpinGlasses

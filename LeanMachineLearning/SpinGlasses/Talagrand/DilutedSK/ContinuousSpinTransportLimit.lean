/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentLimitClosed
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityTestFunctions
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ExpLipschitzDensityCompact
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Monotone
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensityLaw

/-!
# Theorem 6.7.13 for the continuous-spin operator

The set `𝒟 = 𝒟[η]` of probability densities is a complete separable metric space of diameter at
most `2`, and `T = continuousSpinOperator` is continuous for the transport cost on measures
concentrated on `𝒟` when the marks are bounded above
(`tendsto_transportCost_continuousSpinOperator_of_le`). The functions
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
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, θ s x ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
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
  have hbd : ∀ f : {f : α →ᵇ ℝ // ‖f‖ ≤ 1}, ∀ x, |f.1 x| ≤ 1 := fun f x => by
    simpa using (f.1.norm_coe_le_norm x).trans f.2
  refine tendsto_transportCost_of_moments_of_isClosed hCc
    (by obtain ⟨f, hf⟩ := exists_ae_nonneg_integral_eq_one (η := η); exact ⟨f, hf⟩)
    (D := 2) (fun f hf g hg => edist_le_two_of_ae_nonneg_of_integral_eq_one hf.1 hf.2 hg.1 hg.2)
    ENNReal.ofNat_ne_top (continuousSpinOperator η θ ν γ)
    (fun ρ _ hρ => ⟨inferInstance, continuousSpinOperator_densities_of_le ν γ ρ hθm hθ hρ⟩)
    (fun ρs ρ hPs hP hCs hC hlim => by
      have : ∀ n, IsProbabilityMeasure (ρs n) := hPs
      have : IsProbabilityMeasure ρ := hP
      exact tendsto_transportCost_continuousSpinOperator_of_le ν γ ρ hθm hθ hSm ρs hCs hC hlim)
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

/-- Any transport cluster point of asymptotically invariant density laws is a fixed point
of the continuous-spin operator. Apply this to a convergent subsequence by reindexing the laws. -/
theorem continuousSpinOperator_eq_of_tendsto_transportCost (η : Measure α)
    [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, θ s x ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (μ : ℕ → Measure (Lp ℝ 1 η)) [∀ n, IsProbabilityMeasure (μ n)]
    {ρ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure ρ]
    (hμ : ∀ n, μ n {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hρ : ρ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hlim : Tendsto (fun n => transportCost edist (μ n) ρ) atTop (𝓝 0))
    (hfix : Tendsto (fun n => transportCost edist (μ n)
      (continuousSpinOperator η θ ν γ (μ n))) atTop (𝓝 0)) :
    continuousSpinOperator η θ ν γ ρ = ρ :=
  eq_of_tendsto_transportCost_and_tendsto_image hlim
    (tendsto_transportCost_continuousSpinOperator_of_le ν γ ρ hθm hθ hSm μ hμ hρ hlim) hfix

universe u

/-- **The law `μ_N` of the site density (Section 6.7).** For the diluted model with clause terms
`θ`, spin law `η`, clause parameter law `ν` and Poisson parameter `lam`, `siteLaw[η, θ, ν, lam, i]`
is the image under the disorder measure of the density class in `L¹(η)` of the spin `σ i` under the
Gibbs measure (`gibbsSiteDensity`). It is a notation, not a definition. -/
scoped notation "siteLaw[" η "," θ "," ν "," lam "," i "]" =>
  Measure.map
    (fun ω => gibbsSiteDensity _ θ η (fun I => Prod.fst (ω I)) (fun I => Prod.snd (ω I)) i)
    (dilutedDisorder _ _ ν lam)

/-- **Theorem 6.7.13 for the diluted continuous-spin model (6.220).** Let `ι N` be the sites of the
`N`-th system, `i N` a site, `θ` non positive and `A`-Lipschitz (Lemma 6.7.4), `η` a probability
on `ℝ` with all exponential moments, and `μ_N = siteLaw[η, θ, ν, lam N, i N]` the law, under the
disorder, of the density in `L¹(η)` of the spin `σ (i N)` under the Gibbs measure: the measure
`μ_N` of Section 6.7. If the mean number `lam N * #{clauses through i N}` of terms through the site
is bounded by `γ₀`, then `μ_N` is tight (Lemmas 6.7.15 and 6.7.16), and if the moments of `μ_N`
are asymptotically invariant under `T = continuousSpinOperator` (the conclusion (6.204) of
Theorem 6.7.9, here the hypothesis `h679`), then the transport cost between `μ_N` and `T μ_N`
tends to `0`. The density of `σ (i N)` is the canonical class `gibbsSiteDensity`; its measurability
in the disorder and the bound (6.221) come from Lemmas 6.7.4 and 6.7.16
(`exists_measurable_gibbsSiteDensityClass`), so that no density map is assumed. -/
theorem tendsto_transportCost_continuousSpinOperator_of_gibbs_moments
    {ι : ℕ → Type u} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    {T : Type*} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : ∀ c : ℝ, Integrable (fun x => exp (c * |x|)) η)
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (lam : ℕ → ℝ≥0) (γ₀ : ℝ≥0)
    (hlam : ∀ N, lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1} ≤ γ₀)
    (h679 : ∀ l : List {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1}, Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂siteLaw[η, θ, ν, lam N, i N] -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod
        ∂(continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam N, i N]))
      atTop (𝓝 0)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 η => edist a b)
      siteLaw[η, θ, ν, lam N, i N]
      (continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  -- the canonical site density class, and the bound (6.221), for each `N`
  have hS0 : ∀ t x, θ t x ≤ 0 := hθ0
  have key : ∀ N, ∃ Yc : ({I : Finset (ι N) // I.card = q + 1} → ℕ × (ℕ → T)) → Lp ℝ 1 η,
      Measurable Yc ∧ (∀ ω, 0 ≤ᵐ[η] Yc ω ∧ ∫ x, Yc ω x ∂η = 1) ∧
      (fun ω => gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) (i N)) = Yc ∧
      ∀ k : ℕ, poissonMeasure (lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1})
        {n | n ≤ k} ≤ (dilutedDisorder (ι N) (q + 1) ν (lam N)).map Yc
          {D | 0 ≤ᵐ[η] D ∧ ∫ x, D x ∂η = 1 ∧
            ∃ f : ℝ → ℝ, f =ᵐ[η] D ∧ ∀ x y, f y ≤ f x * exp (k * A * |y - x|)} := by
    intro N
    obtain ⟨Yc, hm, h1, hl, hp⟩ := exists_measurable_gibbsSiteDensityClass (ι := ι N) (q + 1) hθm
      hA hθ0 η ν (lam N) (i N)
    refine ⟨Yc, hm, h1, funext fun ω => eq_of_withDensity_ofReal_eq
      (gibbsSiteDensity_mem η _ _ hθm' hS0 (i N)).1 (h1 ω).1
      ((map_tilted_dilutedEnergy_eq_withDensity η _ _ hθm' hS0 (i N)).symm.trans (hl ω)),
      fun k => ?_⟩
    simpa only [Real.dist_eq] using hp k
  choose Yc hYcm hYc1 hYcY hYcpo using key
  set μ : ℕ → Measure (Lp ℝ 1 η) := fun N => siteLaw[η, θ, ν, lam N, i N] with hμdef
  have hμY : ∀ N, μ N = (dilutedDisorder (ι N) (q + 1) ν (lam N)).map (Yc N) := fun N => by
    simp only [hμdef]
    rw [← hYcY N]
  have : ∀ N, IsProbabilityMeasure (μ N) := fun N => by rw [hμY N]; exact
    (Measure.isProbabilityMeasure_map_iff (hYcm N).aemeasurable).2 inferInstance
  have hμC : ∀ N, μ N {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 := fun N => by
    rw [hμY N, Measure.map_apply (hYcm N) hCm]
    have : (Yc N) ⁻¹' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = Set.univ :=
      Set.eq_univ_of_forall fun ω => hYc1 N ω
    rw [this, measure_univ]
  refine tendsto_transportCost_continuousSpinOperator_of_moments η hθm hθ0 measurable_const
    ν γ μ hμC ?_ h679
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

/-- **Theorem 6.7.13 for the diluted continuous-spin model with Gaussian spin law.** The case of
`tendsto_transportCost_continuousSpinOperator_of_gibbs_moments` of the book's Section 6.7 where
the reference measure `η` of the spins is a Gaussian law `gaussianReal m v` (the book takes the
standard Gaussian). A Gaussian law has all exponential moments
(`integrable_exp_mul_abs_gaussianReal`), so the hypothesis `hη` of the general theorem is
dropped. For a centred Gaussian law and concave marks with a permutation-invariant law, the
moment hypothesis `h679` is Theorem 6.7.9, and the unconditional statement is
`MarkLawSymmetric.tendsto_transportCost_continuousSpinOperator_siteLaw`. -/
theorem tendsto_transportCost_continuousSpinOperator_of_gibbs_moments_gaussianReal
    {ι : ℕ → Type u} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] (i : ∀ N, ι N) {q : ℕ}
    {T : Type*} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0}
    (η : Measure ℝ) {m : ℝ} {v : ℝ≥0} (hη : η = gaussianReal m v)
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
    (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (lam : ℕ → ℝ≥0) (γ₀ : ℝ≥0)
    (hlam : ∀ N, lam N * #{I : {I : Finset (ι N) // I.card = q + 1} | i N ∈ I.1} ≤ γ₀)
    (h679 : ∀ l : List {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1}, Tendsto (fun N =>
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod ∂siteLaw[η, θ, ν, lam N, i N] -
      ∫ Y, (l.map fun f => ∫ x, f.1 x * Y x ∂η).prod
        ∂(continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam N, i N]))
      atTop (𝓝 0)) :
    Tendsto (fun N => transportCost (fun a b : Lp ℝ 1 η => edist a b)
      siteLaw[η, θ, ν, lam N, i N]
      (continuousSpinOperator η θ ν γ siteLaw[η, θ, ν, lam N, i N])) atTop (𝓝 0) := by
  have : IsProbabilityMeasure η := by rw [hη]; infer_instance
  exact tendsto_transportCost_continuousSpinOperator_of_gibbs_moments i η
    (fun c => by rw [hη]; exact integrable_exp_mul_abs_gaussianReal c) hθm hA hθ0 ν γ lam γ₀ hlam
    h679

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable

/-!
# Transport cost between Poisson mixtures with different means

The operators `T_γ` of Talagrand's Sections 6.3 and 6.6 send a law `μ` to the law of a random
element `F (r, ω)`, `r ~ Po(γ)`. Increasing the mean from `γ` to `γ + δ` changes `r` with
probability at most `δ`, so `T_γ` and `T_{γ + δ}` are at transport cost at most `c δ` when the
random element has diameter `c` (`MeasureTheory.transportCost_map_poissonMeasure_prod_le`); this is
(6.61), model-free.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory
open Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [PseudoEMetricSpace Y]
  [OpensMeasurableSpace Y] [SecondCountableTopology Y]

/-- **Increasing the Poisson mean of the number of clauses.** Let `F (n, ω)` be a random element
depending on a number `n` and on independent randomness `ω ~ R`. If `F (n, ω)` and
`F (n + m, ω)` are at distance at most `c` for `m ≠ 0`, the laws of `F (n, ω)` for `n ~ Po(γ)`
and for `n ~ Po(γ + δ)` are at transport cost at most `c δ`: couple `Po(γ)` with `Po(γ) + Po(δ)`,
which differ with probability at most `δ` (Talagrand's (6.61)). -/
theorem transportCost_map_poissonMeasure_prod_le (R : Measure Ω) [IsProbabilityMeasure R]
    (F : ℕ × Ω → Y) (γ δ : ℝ≥0) {c : ℝ≥0∞}
    (h₁ : AEMeasurable F ((poissonMeasure γ).prod R))
    (h₂ : AEMeasurable F ((poissonMeasure (γ + δ)).prod R))
    (hF : ∀ᵐ z ∂((poissonMeasure γ).prod R), ∀ n m : ℕ, m ≠ 0 →
      edist (F (n, z.2)) (F (n + m, z.2)) ≤ c) :
    transportCost (fun z : Y × Y => edist z.1 z.2) (((poissonMeasure γ).prod R).map F)
      (((poissonMeasure (γ + δ)).prod R).map F) ≤ c * δ := by
  set Q := ((poissonMeasure γ).prod (poissonMeasure δ)).prod R with hQ
  set G₁ : (ℕ × ℕ) × Ω → ℕ × Ω := fun ω => (ω.1.1, ω.2) with hG₁
  set G₂ : (ℕ × ℕ) × Ω → ℕ × Ω := fun ω => (ω.1.1 + ω.1.2, ω.2) with hG₂
  have hG₁m : Measurable G₁ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hk : Measurable fun x : ℕ × ℕ => x.1 + x.2 := by fun_prop
  have hG₂m : Measurable G₂ := ((hk.comp measurable_fst)).prodMk measurable_snd
  have hmap : ∀ k : ℕ × ℕ → ℕ, Measurable k →
      Q.map (fun ω : (ℕ × ℕ) × Ω => (k ω.1, ω.2)) =
        (((poissonMeasure γ).prod (poissonMeasure δ)).map k).prod R := fun k hk => by
    have := Measure.map_prod_map ((poissonMeasure γ).prod (poissonMeasure δ)) R hk
      (measurable_id (α := Ω))
    rw [Measure.map_id] at this
    rw [this]
    rfl
  have e₁ : Q.map G₁ = (poissonMeasure γ).prod R := by
    have h1 : ((poissonMeasure γ).prod (poissonMeasure δ)).map Prod.fst = poissonMeasure γ :=
      Measure.fst_prod
    have := hmap Prod.fst measurable_fst
    rw [h1] at this
    exact this
  have e₂ : Q.map G₂ = (poissonMeasure (γ + δ)).prod R := by
    have h1 : ((poissonMeasure γ).prod (poissonMeasure δ)).map (fun x : ℕ × ℕ => x.1 + x.2) =
        poissonMeasure (γ + δ) := poissonMeasure_conv_poissonMeasure γ δ
    have := hmap (fun x => x.1 + x.2) hk
    rw [h1] at this
    exact this
  have hF₁ : AEMeasurable (F ∘ G₁) Q := by
    refine AEMeasurable.comp_aemeasurable ?_ hG₁m.aemeasurable
    rwa [e₁]
  have hF₂ : AEMeasurable (F ∘ G₂) Q := by
    refine AEMeasurable.comp_aemeasurable ?_ hG₂m.aemeasurable
    rwa [e₂]
  have hm₁ : ((poissonMeasure γ).prod R).map F = Q.map (F ∘ G₁) := by
    rw [← e₁]
    exact (AEMeasurable.map_map_of_aemeasurable (by rwa [e₁]) hG₁m.aemeasurable)
  have hm₂ : ((poissonMeasure (γ + δ)).prod R).map F = Q.map (F ∘ G₂) := by
    rw [← e₂]
    exact (AEMeasurable.map_map_of_aemeasurable (by rwa [e₂]) hG₂m.aemeasurable)
  rw [hm₁, hm₂]
  set Γ : Measure (Y × Y) := Q.map fun ω => ((F ∘ G₁) ω, (F ∘ G₂) ω) with hΓ
  have hΓ₁ : Γ.fst = Q.map (F ∘ G₁) := by
    rw [hΓ, Measure.fst_map_prodMk₀ hF₁ hF₂]
  have hΓ₂ : Γ.snd = Q.map (F ∘ G₂) := by
    rw [hΓ, Measure.snd_map_prodMk₀ hF₁ hF₂]
  have : IsProbabilityMeasure (Q.map (F ∘ G₁)) :=
    (Measure.isProbabilityMeasure_map_iff hF₁).2 inferInstance
  refine (transportCost_le_lintegral ⟨hΓ₁, hΓ₂⟩ _).trans ?_
  rw [hΓ, lintegral_map' (f := fun p : Y × Y => edist p.1 p.2) measurable_edist.aemeasurable
    (hF₁.prodMk hF₂)]
  have hae : ∀ᵐ ω ∂Q, ∀ n m : ℕ, m ≠ 0 → edist (F (n, ω.2)) (F (n + m, ω.2)) ≤ c := by
    exact ae_of_ae_map hG₁m.aemeasurable (by rw [e₁]; exact hF)
  have hpt : ∀ᵐ ω ∂Q, edist ((F ∘ G₁) ω) ((F ∘ G₂) ω) ≤
      ({0}ᶜ : Set ℕ).indicator (fun _ => c) ω.1.2 := by
    filter_upwards [hae] with ω hω
    by_cases h0 : ω.1.2 = 0
    · simp [h0, hG₁, hG₂, Function.comp]
    · rw [Set.indicator_of_mem (by simpa using h0)]
      exact hω ω.1.1 ω.1.2 h0
  have hmp : MeasurePreserving (fun ω : (ℕ × ℕ) × Ω => ω.1.2) Q (poissonMeasure δ) :=
    (measurePreserving_snd (μ := poissonMeasure γ) (ν := poissonMeasure δ)).comp
      (measurePreserving_fst (μ := (poissonMeasure γ).prod (poissonMeasure δ)) (ν := R))
  calc ∫⁻ ω, edist ((F ∘ G₁) ω) ((F ∘ G₂) ω) ∂Q
      ≤ ∫⁻ ω, ({0}ᶜ : Set ℕ).indicator (fun _ => c) ω.1.2 ∂Q := lintegral_mono_ae hpt
    _ = ∫⁻ n, ({0}ᶜ : Set ℕ).indicator (fun _ => c) n ∂poissonMeasure δ :=
        hmp.lintegral_comp (Measurable.of_discrete)
    _ = c * poissonMeasure δ {0}ᶜ := lintegral_indicator_const (MeasurableSet.of_discrete) _
    _ ≤ c * δ := mul_le_mul' le_rfl (poissonMeasure_ne_zero_le δ)

/-- For a fixed mark law and a bounded range at each mark, the Poisson mixture is Lipschitz in
its mean for the transport cost. -/
theorem transportCost_map_poissonMeasure_prod_le_abs_sub (R : Measure Ω) [IsProbabilityMeasure R]
    {F : ℕ × Ω → Y} (hF : Measurable F) {c : ℝ≥0∞}
    (hdiam : ∀ ω n m, edist (F (n, ω)) (F (m, ω)) ≤ c) (a b : ℝ≥0) :
    transportCost (fun z => edist z.1 z.2) (((poissonMeasure a).prod R).map F)
        (((poissonMeasure b).prod R).map F) ≤
      c * ENNReal.ofReal |(a : ℝ) - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [transportCost_edist_comm, abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have h := transportCost_map_poissonMeasure_prod_le R F a (b - a)
    hF.aemeasurable hF.aemeasurable (ae_of_all _ fun z n m _ => hdiam z.2 n (n + m))
  rw [add_tsub_cancel_of_le hab] at h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab)),
    ← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]
  exact h

/-- A convergent sequence of Poisson means gives transport convergence of the associated
mixtures when the possible counts have a uniformly bounded effect. -/
theorem tendsto_transportCost_map_poissonMeasure_prod (R : Measure Ω) [IsProbabilityMeasure R]
    {F : ℕ × Ω → Y} (hF : Measurable F) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hdiam : ∀ ω n m, edist (F (n, ω)) (F (m, ω)) ≤ c) {κ : Type*} {l : Filter κ}
    {r : κ → ℝ≥0} {a : ℝ≥0} (hr : Tendsto r l (𝓝 a)) :
    Tendsto (fun n => transportCost (fun z => edist z.1 z.2) (((poissonMeasure (r n)).prod R).map F)
      (((poissonMeasure a).prod R).map F)) l (𝓝 0) := by
  have hrate : Tendsto (fun n => (r n : ℝ)) l (𝓝 (a : ℝ)) :=
    (NNReal.continuous_coe.tendsto a).comp hr
  have habs : Tendsto (fun n => |(r n : ℝ) - a|) l (𝓝 0) := by
    simpa using (hrate.sub (tendsto_const_nhds (x := (a : ℝ)))).abs
  have hu : Tendsto (fun n => c * ENNReal.ofReal |(r n : ℝ) - a|) l (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp habs
    simpa using ENNReal.Tendsto.const_mul h (a := c) (Or.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    (fun n => transportCost_map_poissonMeasure_prod_le_abs_sub R hF hdiam (r n) a)

end MeasureTheory

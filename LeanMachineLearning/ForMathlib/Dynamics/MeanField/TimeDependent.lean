/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Dynamics.MeanField.PropagationOfChaos
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import LeanMachineLearning.ForMathlib.Dynamics.MeanField.Flow
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos

/-!
# Propagation of chaos for drifts which depend on time

A drift `b t x μ` which is Lipschitz in time, position and law is an autonomous drift for particles
in `ℝ × E`: the first coordinate is the time, with velocity `1`. So the theorems on autonomous
mean-field equations apply, and no flow for time-dependent vector fields is needed.

## Main definitions

* `MeasureTheory.spaceTimeDrift`: the autonomous drift on `ℝ × E`.

## Main statements

* `MeasureTheory.isKacChaotic_of_hasDerivAt_timeDependent`: propagation of chaos.
-/

@[expose] public section

open Filter ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {p : ℝ≥0∞}
  {b : ℝ → E → WassersteinSpace p E → E} {L₁ L₂ : ℝ≥0}

/-- The autonomous drift on `ℝ × E` of a drift `b` on `E` which depends on time. The first
coordinate is the time and moves with velocity `1`. The law on `ℝ × E` enters through its second
marginal. -/
noncomputable def spaceTimeDrift (b : ℝ → E → WassersteinSpace p E → E) (z : ℝ × E)
    (μ : WassersteinSpace p (ℝ × E)) : ℝ × E :=
  (1, b z.1 z.2 (μ.map Prod.snd (fun _ => by fun_prop) measurable_snd LipschitzWith.prod_snd))

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem spaceTimeDrift_apply (z : ℝ × E) (μ : WassersteinSpace p (ℝ × E)) :
    spaceTimeDrift b z μ =
      (1, b z.1 z.2 (μ.map Prod.snd (fun _ => by fun_prop) measurable_snd
        LipschitzWith.prod_snd)) := rfl

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem lipschitzWith_spaceTimeDrift_left
    (hb₁ : ∀ μ, LipschitzWith L₁ fun z : ℝ × E => b z.1 z.2 μ)
    (μ : WassersteinSpace p (ℝ × E)) : LipschitzWith L₁ fun z => spaceTimeDrift b z μ := by
  simpa [spaceTimeDrift_apply] using (LipschitzWith.const (1 : ℝ)).prodMk (hb₁ _)

omit [NormedSpace ℝ E] in
theorem lipschitzWith_spaceTimeDrift_right [CompleteSpace E] [Fact (1 ≤ p)]
    (hb₂ : ∀ t x, LipschitzWith L₂ (b t x)) (z : ℝ × E) :
    LipschitzWith L₂ (spaceTimeDrift b z) := by
  have h : LipschitzWith 1 fun μ : WassersteinSpace p (ℝ × E) =>
      μ.map Prod.snd (fun _ => by fun_prop) measurable_snd LipschitzWith.prod_snd := fun μ ν => by
    simp only [WassersteinSpace.edist_def, WassersteinSpace.coe_map,
      ProbabilityMeasure.toMeasure_map]
    exact wassersteinEDist_map_le_mul (by fun_prop) measurable_snd LipschitzWith.prod_snd _ _
  rw [show spaceTimeDrift b z = fun μ => _ from funext fun μ => spaceTimeDrift_apply z μ]
  simpa [Function.comp_def] using (LipschitzWith.const (1 : ℝ)).prodMk ((hb₂ z.1 z.2).comp h)

omit [NormedSpace ℝ E] in
/-- The image of an empirical measure is the empirical measure of the images. -/
theorem _root_.TauCeti.WassersteinSpace.map_empirical {κ E' : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    {f : E → E'} {L : ℝ≥0} (hd : ∀ y : E', Measurable fun z : E' => edist y z) (hf : Measurable f)
    (hL : LipschitzWith L f) (x : κ → E) :
    (WassersteinSpace.empirical p x).map f hd hf hL = WassersteinSpace.empirical p (f ∘ x) := by
  refine WassersteinSpace.ext ?_
  rw [WassersteinSpace.coe_map, WassersteinSpace.coe_empirical, WassersteinSpace.coe_empirical,
    map_empiricalMeasureOfFintype hf]

variable [CompleteSpace E] [Fact (1 ≤ p)] {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  [∀ i, Nonempty (κ i)] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {x : ∀ i, Ω i → ℝ → κ i → E}

/-- **Propagation of chaos for a drift which depends on time.** Consider systems of particles which
solve `x_k' = b t x_k μ_t`, with `μ_t` their empirical measure and `b` Lipschitz in time and
position and in the law. Suppose that the initial positions are exchangeable, that the number of
particles tends to infinity and that the initial empirical measures converge in probability to `μ`,
in a Wasserstein distance. Then at every time `t` the particles are chaotic. Their limit law is the
second marginal of the mean-field flow on `ℝ × E`, from the image of `μ` under `y ↦ (0, y)`. -/
theorem isKacChaotic_of_hasDerivAt_timeDependent
    (hb₁ : ∀ μ, LipschitzWith L₁ fun z : ℝ × E => b z.1 z.2 μ)
    (hb₂ : ∀ t x, LipschitzWith L₂ (b t x))
    (hx : ∀ i ω t k, HasDerivAt (fun t => x i ω t k)
      (b t (x i ω t k) (WassersteinSpace.empirical p (x i ω t))) t)
    (hx0 : ∀ i k, AEMeasurable (fun ω => x i ω 0 k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) fun k ω => x i ω 0 k)
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) {μ : WassersteinSpace p E}
    (hμ : ∀ ε > 0, Tendsto
      (fun i => P i {ω | ε ≤ edist (WassersteinSpace.empirical p (x i ω 0)) μ}) l (𝓝 0)) (t : ℝ) :
    IsKacChaotic P (fun i k ω => x i ω t k) l
      ((meanFieldFlow (spaceTimeDrift b) (lipschitzWith_spaceTimeDrift_left hb₁)
        (lipschitzWith_spaceTimeDrift_right hb₂) t
        (μ.map (Prod.mk 0) (fun _ => by fun_prop) measurable_prodMk_left
          (LipschitzWith.prodMk_left 0)) : ProbabilityMeasure (ℝ × E)).map Prod.snd) := by
  refine (isKacChaotic_of_hasDerivAt (x := fun i ω t k => (t, x i ω t k))
    (lipschitzWith_spaceTimeDrift_left hb₁) (lipschitzWith_spaceTimeDrift_right hb₂)
    (fun i ω t k => ?_) (fun i k => by have := hx0 i k; fun_prop) (fun i => ?_) hcard
    (fun ε hε => ?_) t).continuous_comp continuous_snd
  · rw [spaceTimeDrift_apply, WassersteinSpace.map_empirical]
    exact (hasDerivAt_id t).prodMk (hx i ω t k)
  · exact (hexch i).comp_equivariant (hx0 i) (Φ := fun y k => ((0 : ℝ), y k)) (by fun_prop)
      fun _ _ => rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hμ ε hε)
      (fun i => zero_le) fun i => measure_mono fun ω hω => ?_
    have h := wassersteinEDist_map_le_mul (p := p) (by fun_prop) measurable_prodMk_left
      (LipschitzWith.prodMk_left (0 : ℝ))
      ((WassersteinSpace.empirical p (x i ω 0) : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E)
    have he := WassersteinSpace.map_empirical (p := p) (fun _ => by fun_prop)
      measurable_prodMk_left (LipschitzWith.prodMk_left (0 : ℝ)) (x i ω 0)
    refine le_trans (Set.mem_ofPred_eq ▸ hω) ?_
    simp only [Function.comp_def] at he
    rw [← he]
    simpa [WassersteinSpace.edist_def] using h

end MeasureTheory

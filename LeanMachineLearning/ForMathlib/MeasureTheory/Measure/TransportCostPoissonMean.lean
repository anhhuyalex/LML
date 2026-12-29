/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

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
  have p₁ : MeasurePreserving (fun ω : (ℕ × ℕ) × Ω => (ω.1.1, ω.2)) Q ((poissonMeasure γ).prod R) :=
    measurePreserving_fst.prod (.id R)
  have p₂ : MeasurePreserving (fun ω : (ℕ × ℕ) × Ω => (ω.1.1 + ω.1.2, ω.2)) Q
      ((poissonMeasure (γ + δ)).prod R) :=
    MeasurePreserving.prod (f := fun x : ℕ × ℕ => x.1 + x.2)
      ⟨by fun_prop, poissonMeasure_conv_poissonMeasure γ δ⟩ (.id R)
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw ((hasLaw_map h₁).comp p₁.hasLaw)
    ((hasLaw_map h₂).comp p₂.hasLaw) measurable_edist).trans ?_
  have hpt : ∀ᵐ ω ∂Q, edist (F (ω.1.1, ω.2)) (F (ω.1.1 + ω.1.2, ω.2)) ≤
      ({0}ᶜ : Set ℕ).indicator (fun _ => c) ω.1.2 := by
    filter_upwards [p₁.quasiMeasurePreserving.ae hF] with ω hω
    by_cases h0 : ω.1.2 = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by simpa using h0)]
      exact hω ω.1.1 ω.1.2 h0
  have hmp : MeasurePreserving (fun ω : (ℕ × ℕ) × Ω => ω.1.2) Q (poissonMeasure δ) :=
    measurePreserving_snd.comp measurePreserving_fst
  calc _ ≤ ∫⁻ ω, ({0}ᶜ : Set ℕ).indicator (fun _ => c) ω.1.2 ∂Q := lintegral_mono_ae hpt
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

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Almost sure limits of identically distributed families

If `Y` and `Y'` have the same law and the functionals `F n (Y)` and `F n (Y')` converge almost
surely, then the two limits have the same law.

## Main declarations

* `ProbabilityTheory.IdentDistrib.of_ae_tendsto_comp`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

/-- **Limits of functionals of identically distributed random elements are identically
distributed.**  The limits `L`, `L'` are not assumed to be measurable; the proof writes both as the
same measurable function of `Y` and of `Y'`. -/
theorem IdentDistrib.of_ae_tendsto_comp {Ω Ω' E G κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Countable κ] [Nonempty κ] {l : Filter κ} [l.NeBot]
    [l.IsCountablyGenerated] {μ : Measure Ω} {μ' : Measure Ω'} {Y : Ω → E} {Y' : Ω' → E}
    (h : IdentDistrib Y Y' μ μ') {F : κ → E → G} (hF : ∀ n, Measurable (F n)) {L : Ω → G}
    {L' : Ω' → G} (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => F n (Y ω)) l (𝓝 (L ω)))
    (hL' : ∀ᵐ ω ∂μ', Tendsto (fun n => F n (Y' ω)) l (𝓝 (L' ω))) : IdentDistrib L L' μ μ' := by
  have hC : ∀ᵐ y ∂μ.map Y, ∃ c, Tendsto (fun n => F n y) l (𝓝 c) :=
    (ae_map_iff h.aemeasurable_fst (measurableSet_exists_tendsto hF)).2
      (hL.mono fun ω hω => ⟨_, hω⟩)
  obtain ⟨G', hG'm, hG'⟩ :=
    measurable_limit_of_tendsto_metrizable_ae (fun n => (hF n).aemeasurable) hC
  have h1 : G' ∘ Y =ᵐ[μ] L := by
    filter_upwards [ae_of_ae_map h.aemeasurable_fst hG', hL] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have h2 : G' ∘ Y' =ᵐ[μ'] L' := by
    filter_upwards [ae_of_ae_map h.aemeasurable_snd (h.map_eq ▸ hG'), hL'] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  exact (IdentDistrib.of_ae_eq (hG'm.comp_aemeasurable h.aemeasurable_fst) h1).symm.trans
    ((h.comp hG'm).trans (IdentDistrib.of_ae_eq (hG'm.comp_aemeasurable h.aemeasurable_snd) h2))

end ProbabilityTheory

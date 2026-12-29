/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# The transport cost is invariant under a cost-preserving measurable embedding

If `e : A → B` is a measurable embedding with `cB (e x) (e y) = c x y`, the transport costs of
`c` between `μ, ν` and of `cB` between `e_* μ, e_* ν` agree: a coupling of the images is carried by
the product of the range with itself and is pulled back by `e × e`; conversely couplings are pushed
forward. For `e` the inclusion of a measurable subset of a metric space this identifies the
transport cost of the distance on the subset with that on the ambient space (used for the space
`𝒟` of probability densities in `L¹(η)`, Section 6.7).

## Main declarations

* `MeasureTheory.transportCost_map_embedding`.
-/

@[expose] public section

open TauCeti

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- **Invariance of the transport cost under a cost-preserving measurable embedding.** -/
theorem transportCost_map_embedding {c : A × A → ℝ≥0∞} {cB : B × B → ℝ≥0∞} {e : A → B}
    (he : MeasurableEmbedding e) (hc : ∀ x y, cB (e x, e y) = c (x, y))
    (μ ν : Measure A) :
    transportCost cB (μ.map e) (ν.map e) = transportCost c μ ν := by
  have hee : MeasurableEmbedding (Prod.map e e) := he.prodMap he
  refine le_antisymm ?_ ?_
  · refine le_transportCost fun π hπ => ?_
    refine (transportCost_le_lintegral (π := π.map (Prod.map e e)) ⟨?_, ?_⟩ _).trans_eq ?_
    · rw [Measure.fst, Measure.map_map measurable_fst hee.measurable, ← hπ.fst_eq]
      exact (Measure.map_map he.measurable measurable_fst).symm
    · rw [Measure.snd, Measure.map_map measurable_snd hee.measurable, ← hπ.snd_eq]
      exact (Measure.map_map he.measurable measurable_snd).symm
    · rw [hee.lintegral_map]
      simp only [Prod.map, hc, Prod.mk.eta]
  · refine le_transportCost fun Γ hΓ => ?_
    have hnull : Γ (range (Prod.map e e))ᶜ = 0 := by
      have h1 : Γ (Prod.fst ⁻¹' (range e)ᶜ) = 0 := by
        have := congrArg (fun ρ : Measure B => ρ (range e)ᶜ) hΓ.fst_eq
        simp only [Measure.fst_apply he.measurableSet_range.compl, he.map_apply] at this
        simpa using this
      have h2 : Γ (Prod.snd ⁻¹' (range e)ᶜ) = 0 := by
        have := congrArg (fun ρ : Measure B => ρ (range e)ᶜ) hΓ.snd_eq
        simp only [Measure.snd_apply he.measurableSet_range.compl, he.map_apply] at this
        simpa using this
      refine measure_mono_null (fun p hp => ?_) (measure_union_null h1 h2)
      simp only [mem_compl_iff, Set.range_prodMap, mem_prod, not_and_or] at hp
      rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr h
    set π : Measure (A × A) := Γ.comap (Prod.map e e) with hπ
    have hmap : π.map (Prod.map e e) = Γ := by
      rw [hπ, hee.map_comap, Measure.restrict_eq_self_of_ae_mem]
      exact measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun p hp => by simpa using hp
    have hinj : ∀ μ₁ μ₂ : Measure A, μ₁.map e = μ₂.map e → μ₁ = μ₂ := fun μ₁ μ₂ h => by
      ext s hs
      have := congrArg (fun ρ : Measure B => ρ (e '' s)) h
      simpa [he.map_apply, he.injective.preimage_image] using this
    have hfst : π.fst = μ := by
      refine hinj _ _ ?_
      calc π.fst.map e = π.map (e ∘ Prod.fst) := Measure.map_map he.measurable measurable_fst
        _ = (π.map (Prod.map e e)).fst := (Measure.map_map measurable_fst hee.measurable).symm
        _ = _ := by rw [hmap, hΓ.fst_eq]
    have hsnd : π.snd = ν := by
      refine hinj _ _ ?_
      calc π.snd.map e = π.map (e ∘ Prod.snd) := Measure.map_map he.measurable measurable_snd
        _ = (π.map (Prod.map e e)).snd := (Measure.map_map measurable_snd hee.measurable).symm
        _ = _ := by rw [hmap, hΓ.snd_eq]
    refine (transportCost_le_lintegral ⟨hfst, hsnd⟩ _).trans_eq ?_
    rw [← hmap, hee.lintegral_map]
    simp only [Prod.map, hc, Prod.mk.eta]

end MeasureTheory

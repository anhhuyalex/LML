/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentLimit

/-!
# Theorem 6.7.13 on a closed subset of a Polish metric space

`MeasureTheory.tendsto_transportCost_of_moments` is stated for a complete separable metric space.
In applications (the set `𝒟` of probability densities in `L¹(η)`, Section 6.7) the measures live
on a closed subset `C` of a Polish space `Y`, and the operator `T` is only controlled on measures
concentrated on `C`. This file transfers the theorem to the subtype `↥C`: measures on `Y`
concentrated on `C` correspond to measures on `↥C` by `Measure.comap Subtype.val`, and the
transport cost of the distance is the same on both sides
(`MeasureTheory.transportCost_map_embedding`).

## Main declarations

* `MeasureTheory.tendsto_transportCost_of_moments_of_isClosed`: for a sequentially continuous `T`.
* `MeasureTheory.tendsto_transportCost_of_moments_of_isClosed_of_lipschitz`: the Lipschitz case.
-/

@[expose] public section

open TauCeti

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {𝔉 : Type*}

/-- **Theorem 6.7.13 for measures concentrated on a closed set `C`.** Let `C` be a nonempty closed
subset of a complete separable metric space of finite diameter, `T` an operator on measures which
maps probability measures concentrated on `C` to such measures and is sequentially continuous for
the transport cost of the distance on them, `g f` a family of functions that are `1`-Lipschitz,
bounded by `1` on `C` and separate its points, and `μ n` a tight sequence of probability measures
concentrated on `C` whose moments `∫ ∏ g (f s) dμ n` are asymptotically those of `T (μ n)`. Then
`W (μ n, T (μ n)) → 0`. -/
theorem tendsto_transportCost_of_moments_of_isClosed {C : Set Y} (hC : IsClosed C)
    (hCne : C.Nonempty) {D : ℝ≥0∞} (hD : ∀ x ∈ C, ∀ y ∈ C, edist x y ≤ D) (hDt : D ≠ ⊤)
    (T : Measure Y → Measure Y)
    (hT : ∀ ρ : Measure Y, IsProbabilityMeasure ρ → ρ C = 1 →
      IsProbabilityMeasure (T ρ) ∧ T ρ C = 1)
    (hTc : ∀ (ρs : ℕ → Measure Y) (ρ : Measure Y), (∀ k, IsProbabilityMeasure (ρs k)) →
      IsProbabilityMeasure ρ → (∀ k, ρs k C = 1) → ρ C = 1 →
      Tendsto (fun k => transportCost (fun z : Y × Y => edist z.1 z.2) (ρs k) ρ) atTop (𝓝 0) →
      Tendsto (fun k => transportCost (fun z : Y × Y => edist z.1 z.2) (T (ρs k)) (T ρ)) atTop
          (𝓝 0))
    (g : 𝔉 → Y → ℝ) (hg : ∀ f, ∀ y ∈ C, |g f y| ≤ 1) (hg1 : ∀ f, LipschitzOnWith 1 (g f) C)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ f, g f x ≠ g f y) (μ : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] (hμC : ∀ n, μ n C = 1)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, μ n Kᶜ ≤ ε)
    (hmom : ∀ l : List 𝔉, Tendsto (fun n => ∫ y, (l.map fun f => g f y).prod ∂(μ n) -
      ∫ y, (l.map fun f => g f y).prod ∂(T (μ n))) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun z : Y × Y => edist z.1 z.2) (μ n) (T (μ n))) atTop
      (𝓝 0) := by
  have hCm : MeasurableSet C := hC.measurableSet
  have he : MeasurableEmbedding ((↑) : C → Y) := MeasurableEmbedding.subtypeVal hCm
  have : PolishSpace Y := inferInstance
  have : PolishSpace C := hC.polishSpace
  have : Nonempty C := hCne.to_subtype
  have hcm : Measurable fun z : Y × Y => edist z.1 z.2 :=
    measurable_fst.edist measurable_snd
  -- measures concentrated on `C` are recovered from their comaps
  have hback : ∀ ν : Measure Y, ν C = 1 → IsProbabilityMeasure ν →
      (ν.comap ((↑) : C → Y)).map ((↑) : C → Y) = ν := fun ν h1 _ => by
    rw [map_comap_subtypeVal hCm, Measure.restrict_eq_self_of_ae_mem]
    exact (prob_compl_eq_zero_iff hCm).2 h1 |> measure_eq_zero_iff_ae_notMem.1 |>.mono
      fun x hx => by simpa using hx
  have hprob : ∀ ν : Measure Y, ν C = 1 → IsProbabilityMeasure (ν.comap ((↑) : C → Y)) :=
    fun ν h1 => ⟨by rw [he.comap_apply, image_univ, Subtype.range_coe]; exact h1⟩
  have hcomapC : ∀ ρ : Measure C, IsProbabilityMeasure ρ →
      (ρ.map ((↑) : C → Y)) C = 1 := fun ρ _ => by
    rw [Measure.map_apply measurable_subtypeVal hCm]; simp
  have hW : ∀ ρ ρ' : Measure C, transportCost (fun z : Y × Y => edist z.1 z.2) (ρ.map ((↑) : C → Y))
      (ρ'.map ((↑) : C → Y)) = transportCost (fun z : C × C => edist z.1 z.2) ρ ρ' := fun ρ ρ' =>
    transportCost_map_embedding (c := fun z : C × C => edist z.1 z.2) he (fun _ _ => rfl) ρ ρ'
  let T' : Measure C → Measure C := fun ρ => (T (ρ.map ((↑) : C → Y))).comap ((↑) : C → Y)
  have hmapT' : ∀ ρ : Measure C, IsProbabilityMeasure ρ →
      (T' ρ).map ((↑) : C → Y) = T (ρ.map ((↑) : C → Y)) := fun ρ hρ => by
    obtain ⟨h1, h2⟩ := hT _ inferInstance (hcomapC ρ hρ)
    exact hback _ h2 h1
  let ρ : ℕ → ProbabilityMeasure C := fun n =>
    ⟨(μ n).comap ((↑) : C → Y), hprob _ (hμC n)⟩
  have hρmap : ∀ n, (ρ n : Measure C).map ((↑) : C → Y) = μ n := fun n =>
    hback _ (hμC n) inferInstance
  have key := tendsto_transportCost_of_moments (Y := C) (𝔉 := 𝔉)
    (D := D) (fun x y => hD x x.property y y.property) hDt T' ?_ ?_
    (fun f => ⟨fun y => g f y, (hg1 f).continuousOn.domRestrict⟩) (fun f y => hg f y y.property)
    (fun f => ?_) ?_ ρ ?_ ?_
  · refine key.congr fun n => ?_
    rw [← hW, hρmap, hmapT' _ inferInstance, hρmap]
  · intro ν hν
    obtain ⟨h1, h2⟩ := hT _ inferInstance
      (hcomapC ν hν)
    exact hprob _ h2
  · intro ρs ρ hρs hρ h
    have hmaps : ∀ k, (ρs k).map ((↑) : C → Y) C = 1 := fun k => hcomapC _ (hρs k)
    have := hTc (fun k => (ρs k).map ((↑) : C → Y)) (ρ.map ((↑) : C → Y))
      (fun k => inferInstance)
      inferInstance hmaps (hcomapC ρ hρ) (by simpa only [← hW] using h)
    simp only [← hW, hmapT' _ hρ, hmapT' _ (hρs _)]
    exact this
  · exact (hg1 f).to_restrict
  · intro x y hxy
    obtain ⟨f, hf⟩ := hsep x x.property y y.property (fun h => hxy (Subtype.ext h))
    exact ⟨f, hf⟩
  · intro ε hε
    obtain ⟨K, hK, hKε⟩ := htight ε hε
    refine ⟨((↑) : C → Y) ⁻¹' K, ?_, fun n => ?_⟩
    · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact hK.inter_left hC
    · change (μ n).comap ((↑) : C → Y) _ ≤ ε
      rw [he.comap_apply]
      refine le_trans (measure_mono ?_) (hKε n)
      rintro _ ⟨x, hx, rfl⟩
      exact hx
  · intro l
    refine (hmom l).congr fun n => ?_
    have h1 := he.integral_map (μ := (ρ n : Measure C))
      (fun y => (l.map fun f => g f y).prod)
    have h2 := he.integral_map (μ := T' (ρ n)) (fun y => (l.map fun f => g f y).prod)
    rw [hρmap] at h1
    rw [hmapT' _ inferInstance, hρmap] at h2
    rw [h1, h2]
    rfl

/-- **Theorem 6.7.13 on a closed set, for a Lipschitz operator.** The case of
`tendsto_transportCost_of_moments_of_isClosed` in which `T` is `Λ`-Lipschitz for the transport
cost on probability measures concentrated on `C`. -/
theorem tendsto_transportCost_of_moments_of_isClosed_of_lipschitz {C : Set Y} (hC : IsClosed C)
    (hCne : C.Nonempty) {D : ℝ≥0∞} (hD : ∀ x ∈ C, ∀ y ∈ C, edist x y ≤ D) (hDt : D ≠ ⊤)
    (T : Measure Y → Measure Y)
    (hT : ∀ ρ : Measure Y, IsProbabilityMeasure ρ → ρ C = 1 →
      IsProbabilityMeasure (T ρ) ∧ T ρ C = 1) {Λ : ℝ≥0∞} (hΛ : Λ ≠ ⊤)
    (hTΛ : ∀ ρ ρ' : Measure Y, IsProbabilityMeasure ρ → IsProbabilityMeasure ρ' → ρ C = 1 →
      ρ' C = 1 → transportCost (fun z : Y × Y => edist z.1 z.2) (T ρ) (T ρ') ≤
        Λ * transportCost (fun z : Y × Y => edist z.1 z.2) ρ ρ')
    (g : 𝔉 → Y → ℝ) (hg : ∀ f, ∀ y ∈ C, |g f y| ≤ 1) (hg1 : ∀ f, LipschitzOnWith 1 (g f) C)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ f, g f x ≠ g f y) (μ : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] (hμC : ∀ n, μ n C = 1)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, μ n Kᶜ ≤ ε)
    (hmom : ∀ l : List 𝔉, Tendsto (fun n => ∫ y, (l.map fun f => g f y).prod ∂(μ n) -
      ∫ y, (l.map fun f => g f y).prod ∂(T (μ n))) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun z : Y × Y => edist z.1 z.2) (μ n) (T (μ n))) atTop
      (𝓝 0) :=
  tendsto_transportCost_of_moments_of_isClosed hC hCne hD hDt T hT
    (fun ρs ρ hρs hρ hC1 hC2 h =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by have := ENNReal.Tendsto.const_mul (a := Λ) h (Or.inr hΛ)
            rwa [mul_zero] at this) (fun _ => zero_le) fun k => hTΛ _ _ (hρs k) hρ (hC1 k) hC2)
    g hg hg1 hsep μ hμC htight hmom

end MeasureTheory

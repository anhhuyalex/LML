/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

/-!
# Changing one coordinate of an infinite product measure

Let `x` be a sample from the product `⨂ i, μ i` of a family of probability measures, with an
arbitrary index type, and let `t` be an independent sample from `ν`. The law of `update x j t` is
the product in which `μ j` is replaced by `ν` (`map_update_prod_infinitePi`). For `ν = μ j` the law
does not change (`measurePreserving_update_infinitePi`), which allows to integrate out the
coordinate `j` (`integral_infinitePi_apply_coord`).

The file `PiUpdate.lean` has the same results for finite products, where the other factors can be
σ-finite.
-/

@[expose] public section

open ProbabilityTheory Function

namespace MeasureTheory

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι)

/-- If the coordinate `j` of a sample from `⨂ i, μ i` is replaced by an independent sample from
`ν`, the new law is the product in which `μ j` is replaced by `ν`. -/
theorem map_update_prod_infinitePi (ν : Measure (X j)) [IsProbabilityMeasure ν]
    [∀ i, IsProbabilityMeasure (update μ j ν i)] :
    ((Measure.infinitePi μ).prod ν).map (fun p : (∀ i, X i) × X j => update p.1 j p.2) =
      Measure.infinitePi (update μ j ν) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : (∀ i, X i) × X j => update p.1 j p.2) ⁻¹' (s : Set ι).pi t =
      ((s.erase j : Finset ι) : Set ι).pi t ×ˢ (if j ∈ s then t j else Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun h => ⟨fun i hi => by simpa [hi.1] using h i hi.2, ?_⟩, fun h i hi => ?_⟩
    · split_ifs with hj
      · simpa using h j hj
      · trivial
    · rcases eq_or_ne i j with rfl | hij
      · simpa [hi] using h.2
      · simpa [hij] using h.1 i ⟨hij, hi⟩
  rw [Measure.map_apply measurable_update' (.pi s.countable_toSet ht), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i hi => ht i (Finset.mem_of_mem_erase hi)]
  have h : ∏ i ∈ s.erase j, μ i (t i) = ∏ i ∈ s.erase j, update μ j ν i (t i) :=
    (Finset.prod_erase_apply_update s (fun i (ρ : Measure (X i)) => ρ (t i)) μ ν).symm
  rw [h]
  split_ifs with hj
  · rw [← Finset.prod_erase_mul _ _ hj, update_self]
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hj]

/-- **Resampling a coordinate** of an infinite product of probability measures does not change the
law. -/
theorem measurePreserving_update_infinitePi :
    MeasurePreserving (fun p : (∀ i, X i) × X j => update p.1 j p.2)
      ((Measure.infinitePi μ).prod (μ j)) (Measure.infinitePi μ) := by
  have : ∀ i, IsProbabilityMeasure (update μ j (μ j) i) := by simpa
  exact ⟨measurable_update', by simpa using map_update_prod_infinitePi μ j (μ j)⟩

/-- **Integrating out a coordinate of an infinite product.**  If `Φ x t` does not depend on the
coordinate `x j`, then the averages of `Φ x (x j)` and of `∫ Φ x t ∂μ j` agree. -/
theorem integral_infinitePi_apply_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (∀ i, X i) → X j → E) (hΦ : ∀ x s t, Φ (update x j s) t = Φ x t)
    (hf : Integrable (fun x => Φ x (x j)) (Measure.infinitePi μ)) :
    ∫ x, Φ x (x j) ∂Measure.infinitePi μ = ∫ x, ∫ t, Φ x t ∂μ j ∂Measure.infinitePi μ := by
  have h := measurePreserving_update_infinitePi μ j
  have h1 := h.integrable_comp_of_integrable hf
  simp only [comp_def, update_self, hΦ] at h1
  rw [← integral_prod _ h1, ← h.hasLaw.integral_comp hf.aestronglyMeasurable]
  simp only [comp_def, update_self, hΦ]

end MeasureTheory

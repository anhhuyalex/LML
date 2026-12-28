/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The normalized product average only sees the selected coordinates

If the weight of `normalizedProductAverage` depends on the configuration only through an injective
selection `σ ∘ β` of coordinates, the unselected densities integrate out (they are probability
densities), and the normalized average is the one of the selected densities.

## Main results

* `MeasureTheory.normalizedProductAverage_comp_injective`.
* `MeasureTheory.normalizedProductAverage_of_isEmpty`: with no coordinates the densities play no
  role.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsProbabilityMeasure η]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [IsProbabilityMeasure η] in
/-- **The normalized average only sees the selected coordinates.** If a weight depends on the
configuration only through its restriction `σ ∘ β` to an injective selection `β : κ → ι` of
coordinates, the normalized average over the densities `X` is the normalized average of the
restricted weight over the selected densities `X ∘ β`: the unselected coordinates integrate out
as they are probability densities. -/
theorem normalizedProductAverage_comp_injective {β : κ → ι} (hβ : Injective β)
    (W : (κ → α) → α → ℝ) (X : ι → Lp ℝ 1 η) (hX0 : ∀ i, 0 ≤ᵐ[η] X i)
    (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (hW : Measurable fun p : (κ → α) × α => W p.1 p.2) :
    normalizedProductAverage η (fun σ ε => W (σ ∘ β) ε) X =
      normalizedProductAverage η W (fun k => X (β k)) := by
  have hm : ∀ i, IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (X i x)) :=
    fun i => TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (hX0 i) (hX1 i)
  have hmap := Measure.pi_map_comp_of_injective
    (fun i => η.withDensity fun x => ENNReal.ofReal (X i x)) hβ
  have hβm : Measurable fun (ω : ι → α) (a : κ) => ω (β a) := by fun_prop
  have hint : ∀ ε, ∫ σ, W (σ ∘ β) ε ∂(Measure.pi fun i => η.withDensity fun x =>
      ENNReal.ofReal (X i x)) = ∫ τ, W τ ε ∂(Measure.pi fun k => η.withDensity fun x =>
        ENNReal.ofReal (X (β k) x)) := fun ε => by
    rw [← hmap]
    exact (integral_map hβm.aemeasurable
      (hW.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
  have e : (fun ε => (∫ σ, W (σ ∘ β) ε ∂(Measure.pi fun i => η.withDensity fun x =>
      ENNReal.ofReal (X i x))) / ∫ ε', ∫ σ, W (σ ∘ β) ε' ∂(Measure.pi fun i =>
        η.withDensity fun x => ENNReal.ofReal (X i x)) ∂η) =
      fun ε => (∫ τ, W τ ε ∂(Measure.pi fun k => η.withDensity fun x =>
        ENNReal.ofReal (X (β k) x))) / ∫ ε', ∫ τ, W τ ε' ∂(Measure.pi fun k =>
          η.withDensity fun x => ENNReal.ofReal (X (β k) x)) ∂η :=
    funext fun ε => by simp only [hint]
  have key : ∀ f g : α → ℝ, f = g → (open scoped Classical in
      if h : MemLp f 1 η then h.toLp f else (0 : Lp ℝ 1 η)) =
      (open scoped Classical in if h : MemLp g 1 η then h.toLp g else (0 : Lp ℝ 1 η)) := by
    rintro f g rfl
    rfl
  simp only [normalizedProductAverage]
  exact key _ _ e

omit [IsProbabilityMeasure η] [Fintype κ] in
/-- **With no coordinates the normalized average does not depend on the densities**: the product of
the measures indexed by the empty type is the Dirac mass at the empty configuration. -/
theorem normalizedProductAverage_of_isEmpty [IsEmpty ι] (W : (ι → α) → α → ℝ)
    (X X' : ι → Lp ℝ 1 η) : normalizedProductAverage η W X = normalizedProductAverage η W X' := by
  have h : (Measure.pi fun i => η.withDensity fun x => ENNReal.ofReal (X i x)) =
      Measure.pi fun i => η.withDensity fun x => ENNReal.ofReal (X' i x) := by
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  simp only [normalizedProductAverage]
  rw [h]

end MeasureTheory

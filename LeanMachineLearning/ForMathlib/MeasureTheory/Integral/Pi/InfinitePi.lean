/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relabelling the coordinates of an infinite i.i.d. configuration

* `MeasureTheory.integral_infinitePi_comp_equiv`: for an equivalence `e : ι ≃ ι'` of index types,
  integrating `G` against `μ^ι` is integrating `σ ↦ G (σ ∘ e)` against `μ^ι'`. This is the
  infinite-index version of `MeasureTheory.integral_pi_comp_equiv` (finite index types); with
  `e = Equiv.swap i j` it says that an i.i.d. sequence is exchangeable.
* `MeasureTheory.measurePreserving_infinitePi_comp_injective`: finitely many coordinates of an
  independent family have the product law.
* `MeasureTheory.integral_infinitePi_mul_of_ne`: two distinct coordinates of an i.i.d. family are
  independent, the infinite-index version of `MeasureTheory.integral_pi_mul_of_ne`.
-/

@[expose] public section

open MeasureTheory Measure

namespace MeasureTheory

/-- **Relabelling the coordinates of an infinite i.i.d. configuration.** For an equivalence
`e : ι ≃ ι'` of index types, integrating `G` against `μ^ι` is integrating `G (σ ∘ e)` against
`μ^ι'`. -/
theorem integral_infinitePi_comp_equiv {ι ι' X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : ι ≃ ι') (G : (ι → X) → V) :
    ∫ τ, G τ ∂infinitePi (fun _ : ι => μ) =
      ∫ σ : ι' → X, G (fun i => σ (e i)) ∂infinitePi (fun _ : ι' => μ) := by
  have h := infinitePi_map_piCongrLeft (X := fun _ : ι => X) (fun _ => μ) e.symm
  conv_lhs => rw [← h]
  rw [integral_map_equiv]
  refine integral_congr_ae (.of_forall fun σ => congrArg G (funext fun i => ?_))
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- **Finitely many coordinates of an independent family** are independent. The index set of the
family may be infinite. -/
theorem measurePreserving_infinitePi_comp_injective {ι κ : Type*} [Fintype κ] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {e : κ → ι} (he : Function.Injective e) :
    MeasurePreserving (fun (x : ∀ i, X i) k => x (e k)) (infinitePi μ)
      (Measure.pi fun k => μ (e k)) :=
  ⟨by fun_prop, (map_infinitePi_infinitePi_of_inj he).trans (infinitePi_eq_pi _)⟩

/-- **Two distinct coordinates of an independent family are independent.** For almost everywhere
strongly measurable observables valued in an `RCLike` field; the coordinates may have different
laws. -/
theorem integral_infinitePi_mul_of_ne {ι 𝕜 : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [RCLike 𝕜] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j)
    {g : X i → 𝕜} {g' : X j → 𝕜} (hg : AEStronglyMeasurable g (μ i))
    (hg' : AEStronglyMeasurable g' (μ j)) :
    ∫ x, g (x i) * g' (x j) ∂infinitePi μ = (∫ y, g y ∂μ i) * ∫ y, g' y ∂μ j := by
  have hmp : MeasurePreserving (fun x : ∀ k, X k => (x i, x j)) (infinitePi μ)
      ((μ i).prod (μ j)) := ⟨by fun_prop, infinitePi_map_eval_prod hij⟩
  rw [hmp.integral_comp_of_aestronglyMeasurable
    (g := fun p : X i × X j => g p.1 * g' p.2) (hg.comp_fst.mul hg'.comp_snd), integral_prod_mul]

end MeasureTheory

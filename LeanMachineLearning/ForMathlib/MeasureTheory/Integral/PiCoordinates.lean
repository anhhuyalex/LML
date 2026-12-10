/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Integrals over a product measure of functions of two or three coordinates

* `MeasureTheory.measurePreserving_pi_eval_pair`: for distinct `i ≠ j`, the map `a ↦ (a i, a j)`
  sends `Measure.pi ν` to `(ν i).prod (ν j)` (the factors may differ from coordinate to
  coordinate);
* `MeasureTheory.integral_pi_two_coordinates`: the resulting Fubini formula for an integrable
  function of two coordinates;
* `MeasureTheory.integral_pi_three_coordinates`: the same for three distinct coordinates of an
  i.i.d. vector.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

/-- **Two distinct coordinates of a product measure are independent.** The pair `(a i, a j)`
has the law `(ν i).prod (ν j)`; the factors `ν k` may depend on the coordinate. -/
theorem measurePreserving_pi_eval_pair {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun a : ι → X => (a i, a j)) (Measure.pi ν) ((ν i).prod (ν j)) := by
  classical
  have hm : Measurable (fun a : ι → X => (a i, a j)) := by fun_prop
  refine ⟨hm, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun a : ι → X => (a i, a j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k => if k = i then s else if k = j then t else Set.univ) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h1
      · by_cases hk' : k = j
        · subst hk'; simpa [hk] using h2
        · simp [hk, hk']
    · intro h
      refine ⟨by simpa using h i, by simpa [hij.symm] using h j⟩
  rw [hpre, Measure.pi_pi, Fintype.prod_eq_mul i j hij]
  · simp [hij.symm]
  · intro k hk
    simp [hk.1, hk.2]

/-- **Fubini for two distinct coordinates of a product measure** (non-identical factors): an
integrable function of `(a i, a j)` integrates as the iterated integral against `ν i` and
`ν j`. -/
theorem integral_pi_two_coordinates {ι X E : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {i j : ι} (hij : i ≠ j)
    {g : X → X → E} (hg : Integrable (fun p : X × X => g p.1 p.2) ((ν i).prod (ν j))) :
    ∫ a, g (a i) (a j) ∂Measure.pi ν = ∫ x, ∫ y, g x y ∂ν j ∂ν i := by
  have hmp := measurePreserving_pi_eval_pair ν hij
  have h := integral_map (f := fun p : X × X => g p.1 p.2) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  rw [integral_prod _ hg] at h
  exact h.symm

/-- **Fubini for three distinct coordinates of an i.i.d. vector**: an integrable function of
`(a i, a j, a k)` integrates as the triple iterated integral against `μ`. -/
theorem integral_pi_three_coordinates {ι X E : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {f : X → X → X → E}
    (hf : Integrable (fun p : X × X × X => f p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ))) :
    ∫ a, f (a i) (a j) (a k) ∂(Measure.pi fun _ : ι => μ) =
      ∫ x, ∫ y, ∫ z, f x y z ∂μ ∂μ ∂μ := by
  have hinj : Function.Injective (![i, j, k] : Fin 3 → ι) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hmp := (measurePreserving_finThreeArrow μ).comp
    (measurePreserving_pi_comp_injective μ hinj)
  have h := integral_map (f := fun p : X × X × X => f p.1 p.2.1 p.2.2)
    hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  have h2 : ∫ a, f (a i) (a j) (a k) ∂(Measure.pi fun _ : ι => μ) =
      ∫ p : X × X × X, f p.1 p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) := by
    exact h.symm
  rw [h2, integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]

end MeasureTheory

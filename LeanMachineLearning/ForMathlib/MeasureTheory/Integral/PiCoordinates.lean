/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry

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
    MeasurePreserving (fun a : ι → X => (a i, a j)) (Measure.pi ν) ((ν i).prod (ν j)) :=
  measurePreserving_eval_pair ν hij

/-- **Fubini for two distinct coordinates of a product measure** (non-identical factors): an
integrable function of `(a i, a j)` integrates as the iterated integral against `ν i` and
`ν j`. -/
theorem integral_pi_two_coordinates {ι X E : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {i j : ι} (hij : i ≠ j)
    {g : X → X → E} (hg : Integrable (fun p : X × X => g p.1 p.2) ((ν i).prod (ν j))) :
    ∫ a, g (a i) (a j) ∂Measure.pi ν = ∫ x, ∫ y, g x y ∂ν j ∂ν i := by
  rw [(measurePreserving_eval_pair ν hij).integral_comp_of_aestronglyMeasurable
    hg.aestronglyMeasurable, integral_prod _ hg]

/-- Integrating a two-coordinate observable summed over the ordered distinct pairs of a finite
set gives the number of pairs times its integral under two independent draws. The observable
may be vector-valued and the coordinates need only have a common probability law. -/
theorem integral_sum_sum_erase_pi_pair {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    (ν : Measure X) [IsProbabilityMeasure ν] {f : X × X → E}
    (hf : Integrable f (ν.prod ν)) :
    (∫ a : ι → X, ∑ i ∈ s, ∑ j ∈ s.erase i, f (a i, a j)
      ∂(Measure.pi fun _ : ι => ν)) =
      (s.card * (s.card - 1)) • ∫ x, f x ∂(ν.prod ν) := by
  have hpair (i j : ι) (hij : j ≠ i) :
      MeasurePreserving (fun a : ι → X => (a i, a j)) (Measure.pi fun _ : ι => ν)
        (ν.prod ν) := measurePreserving_eval_pair (fun _ : ι => ν) hij.symm
  have hInt (i j : ι) (hj : j ∈ s.erase i) :
      Integrable (fun a : ι → X => f (a i, a j)) (Measure.pi fun _ : ι => ν) :=
    (hpair i j (Finset.ne_of_mem_erase hj)).integrable_comp_of_integrable hf
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum (s.erase i) (hInt i))]
  calc
    _ = ∑ i ∈ s, (s.card - 1) • ∫ x, f x ∂(ν.prod ν) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum (s.erase i) (hInt i)]
      calc
        _ = ∑ _j ∈ s.erase i, ∫ x, f x ∂(ν.prod ν) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact (hpair i j (Finset.ne_of_mem_erase hj)).integral_comp_of_aestronglyMeasurable
            hf.aestronglyMeasurable
        _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem hi]
    _ = _ := by rw [Finset.sum_const, mul_smul]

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

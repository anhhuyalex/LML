/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Independent uniform group elements multiplied by a pivot

Let `G` be a group with a measure `u` giving the same mass to every point (the uniform law on a
finite group), and let `c : J → J` be idempotent (`c (c j) = c j`). The map
`x ↦ (j ↦ if c j = j then x j else (x (c j))⁻¹ * x j)` is a bijection of `J → G` whose inverse
multiplies by `x (c j)`, so it preserves the product measure `Measure.pi fun _ => u`.

* `measurePreserving_of_forall_measure_singleton_eq`: a bijection of a countable discrete space
  preserves a measure that is constant on points.
* `measurePreserving_pivotMul`: the pivot map preserves the product of equal-mass measures.
* `iIndepFun.hasLaw_pivotMul`: independent uniform variables stay independent and uniform after
  being multiplied by the inverse of the pivot variable `X (c j)`; pivot variables are unchanged.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- Points of the group of units are measurable when points of the monoid are. -/
instance Units.instMeasurableSingletonClass {M : Type*} [Monoid M] [MeasurableSpace M]
    [MeasurableSingletonClass M] : MeasurableSingletonClass Mˣ :=
  ⟨fun g => ⟨{(g : M)}, measurableSet_singleton _, by ext x; simp [Units.ext_iff]⟩⟩

/-- A bijection of a countable space with measurable singletons preserves every measure that is
constant on points. -/
theorem measurePreserving_of_forall_measure_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (e : α ≃ α) (μ : Measure α)
    (h : ∀ x, μ {e x} = μ {x}) : MeasurePreserving e μ μ := by
  have he : Measurable e := measurable_of_countable e
  refine ⟨he, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply he (measurableSet_singleton a)]
  have : e ⁻¹' {a} = {e.symm a} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [this, ← h (e.symm a), Equiv.apply_symm_apply]

variable {G J : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype J]
  [DecidableEq J]

/-- **Pivot multiplication preserves product measures with equal point masses.** If every point of
`G` has the same `u`-mass, then `x ↦ (j ↦ if c j = j then x j else (x (c j))⁻¹ * x j)` preserves
`Measure.pi fun _ => u` for an idempotent `c`. -/
theorem measurePreserving_pivotMul [Countable G] (u : Measure G) [SigmaFinite u]
    (hu : ∀ g, u {g} = u {1}) (c : J → J) (hc : ∀ j, c (c j) = c j) :
    MeasurePreserving (fun (x : J → G) j => if c j = j then x j else (x (c j))⁻¹ * x j)
      (Measure.pi fun _ : J => u) (Measure.pi fun _ : J => u) := by
  let e : (J → G) ≃ (J → G) :=
    { toFun := fun x j => if c j = j then x j else (x (c j))⁻¹ * x j
      invFun := fun x j => if c j = j then x j else x (c j) * x j
      left_inv := fun x => by
        funext j
        by_cases hj : c j = j
        · simp [hj]
        · simp [hj, hc j]
      right_inv := fun x => by
        funext j
        by_cases hj : c j = j
        · simp [hj]
        · simp [hj, hc j] }
  exact measurePreserving_of_forall_measure_singleton_eq e _ fun x => by
    simp only [Measure.pi_singleton, hu]

end MeasureTheory

namespace ProbabilityTheory

variable {G J Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [Finite J] [DecidableEq J] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Independent uniform variables multiplied by the inverse of a pivot.** Let `X j` be independent
with the same law `u`, which gives equal mass to every point of `G`, and let `c` be idempotent. Then
`Y j = if c j = j then X j else (X (c j))⁻¹ * X j` are independent with law `u` as well. In
particular the pivot variables `X j` with `c j = j` are independent of the others. -/
theorem iIndepFun.hasLaw_pivotMul [IsProbabilityMeasure P] {u : Measure G} [IsProbabilityMeasure u]
    (hu : ∀ g, u {g} = u {1}) (c : J → J) (hc : ∀ j, c (c j) = c j) {X : J → Ω → G}
    (hX : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) u P) :
    iIndepFun (fun j ω => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) P ∧
      ∀ j, HasLaw (fun ω => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) u P := by
  have := Fintype.ofFinite J
  have hmeas : ∀ j, AEMeasurable (X j) P := fun j => (hlaw j).aemeasurable
  have hXv : AEMeasurable (fun ω j => X j ω) P := AEMeasurable.of_eval hmeas
  have hmap : P.map (fun ω j => X j ω) = Measure.pi fun _ : J => u := by
    rw [hX.map_fun_eq_pi_map hmeas]
    exact congrArg Measure.pi (funext fun j => (hlaw j).map_eq)
  have hT := measurePreserving_pivotMul u hu c hc
  have hY : P.map (fun ω j => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) =
      Measure.pi fun _ : J => u := by
    calc P.map (fun ω j => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω)
        = (P.map fun ω j => X j ω).map
            (fun (x : J → G) j => if c j = j then x j else (x (c j))⁻¹ * x j) :=
          (AEMeasurable.map_map_of_aemeasurable hT.measurable.aemeasurable hXv).symm
      _ = Measure.pi fun _ : J => u := by rw [hmap, hT.map_eq]
  have hYv : AEMeasurable
      (fun ω j => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) P :=
    hT.measurable.comp_aemeasurable hXv
  have hlawY : ∀ j, HasLaw (fun ω => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) u P :=
    fun j => ⟨(measurable_pi_apply j).comp_aemeasurable hYv, by
      rw [show (fun ω => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω) =
          (fun x : J → G => x j) ∘ fun ω j => if c j = j then X j ω else (X (c j) ω)⁻¹ * X j ω
        from rfl, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hYv,
        hY]
      exact (measurePreserving_eval (fun _ : J => u) j).map_eq⟩
  refine ⟨?_, hlawY⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (hlawY j).aemeasurable, hY]
  exact congrArg Measure.pi (funext fun j => (hlawY j).map_eq.symm)

end ProbabilityTheory

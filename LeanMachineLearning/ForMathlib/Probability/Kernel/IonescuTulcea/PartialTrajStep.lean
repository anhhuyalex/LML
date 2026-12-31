/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
public import TauCeti.Probability.Kernel.IonescuTulcea.Maps
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# One step of a trajectory

Let `κ n` be the law of the coordinate `n + 1` given the coordinates up to the time `n`. Mathlib's
`ProbabilityTheory.Kernel.partialTraj κ n T x` is the law of the trajectory up to the time `T` that
starts with `x`. This file describes one step: the coordinate `n + 1` is appended to `x`. It follows
that the conditional expectations of a function of the trajectory satisfy a recursion.

## Main results

* `ProbabilityTheory.Kernel.partialTraj_succ_self_apply`: the law of the trajectory after one step.
* `ProbabilityTheory.Kernel.integral_partialTraj_eq_integral_succ`: the recursion for conditional
  expectations.
-/

public section

open Finset MeasureTheory Preorder ProbabilityTheory

namespace ProbabilityTheory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))}

/-- Appending a coordinate does not change the earlier coordinates. -/
theorem _root_.MeasurableEquiv.IicProdSucc_apply_of_ne {n : ℕ} (p : ((i : Iic n) → X i) × X (n + 1))
    (i : Iic (n + 1)) (hi : (i : ℕ) ≠ n + 1) :
    MeasurableEquiv.IicProdSucc (X := X) n p i =
      p.1 ⟨i, mem_Iic.2 (Nat.le_of_lt_succ ((mem_Iic.1 i.property).lt_of_ne hi))⟩ :=
  congrFun (MeasurableEquiv.frestrictLe₂_IicProdSucc (X := X) n p) ⟨i, _⟩

/-- If two prefixes agree except at the time `i`, then they still do after the same coordinate is
appended. -/
theorem _root_.MeasurableEquiv.IicProdSucc_apply_congr {n i : ℕ} {x x' : (j : Iic n) → X j}
    (hx : ∀ j : Iic n, (j : ℕ) ≠ i → x j = x' j) (y : X (n + 1)) (j : Iic (n + 1))
    (hj : (j : ℕ) ≠ i) :
    MeasurableEquiv.IicProdSucc (X := X) n (x, y) j =
      MeasurableEquiv.IicProdSucc (X := X) n (x', y) j := by
  by_cases h : (j : ℕ) = n + 1
  · obtain ⟨j, hj'⟩ := j
    obtain rfl : j = n + 1 := h
    rw [MeasurableEquiv.IicProdSucc_apply_last, MeasurableEquiv.IicProdSucc_apply_last]
  · simp only [MeasurableEquiv.IicProdSucc_apply_of_ne _ _ h]
    exact hx _ hj

/-- One step of the trajectory appends a coordinate with the law `κ n x`. -/
theorem Kernel.partialTraj_succ_self_apply (n : ℕ) [IsSFiniteKernel (κ n)] (x : (i : Iic n) → X i) :
    Kernel.partialTraj κ n (n + 1) x =
      (κ n x).map fun y ↦ MeasurableEquiv.IicProdSucc (X := X) n (x, y) := by
  have he : Measurable (MeasurableEquiv.piSingleton (X := X) n) := MeasurableEquiv.measurable _
  rw [partialTraj_succ_self, map_apply _ measurable_IicProdIoc, prod_apply]
  rw [id_apply, map_apply _ he, Measure.dirac_prod, Measure.map_map (by fun_prop) he]
  rw [Measure.map_map measurable_IicProdIoc (by fun_prop), MeasurableEquiv.coe_IicProdSucc]
  rfl

/-- The conditional expectation of `F` given the first coordinates, up to the time `n`, is the mean
over the next coordinate of the conditional expectation given the coordinates up to `n + 1`. -/
theorem Kernel.integral_partialTraj_eq_integral_succ [∀ n, IsMarkovKernel (κ n)] {T n : ℕ}
    (hn : n < T) {F : ((i : Iic T) → X i) → ℝ} {x : (i : Iic n) → X i}
    (hF : Integrable F (Kernel.partialTraj κ n T x)) :
    ∫ z, F z ∂Kernel.partialTraj κ n T x =
      ∫ y, ∫ z, F z ∂Kernel.partialTraj κ (n + 1) T (MeasurableEquiv.IicProdSucc (X := X) n (x, y))
        ∂κ n x := by
  have he : Measurable fun y ↦ MeasurableEquiv.IicProdSucc (X := X) n (x, y) := by fun_prop
  rw [← partialTraj_comp_partialTraj n.le_succ hn] at hF ⊢
  rw [Kernel.integral_comp hF, partialTraj_succ_self_apply, integral_map he.aemeasurable]
  have h := hF.integral_comp
  rw [partialTraj_succ_self_apply] at h
  exact h.aestronglyMeasurable

/-- The conditional expectation of an integrable function given the coordinates up to the time
`n + 1` is integrable in the last of these coordinates. -/
theorem Kernel.integrable_integral_partialTraj_succ [∀ n, IsMarkovKernel (κ n)] {T n : ℕ}
    (hn : n < T) {F : ((i : Iic T) → X i) → ℝ} {x : (i : Iic n) → X i}
    (hF : Integrable F (Kernel.partialTraj κ n T x)) :
    Integrable (fun y ↦ ∫ z, F z ∂Kernel.partialTraj κ (n + 1) T
      (MeasurableEquiv.IicProdSucc (X := X) n (x, y))) (κ n x) := by
  have he : Measurable fun y ↦ MeasurableEquiv.IicProdSucc (X := X) n (x, y) := by fun_prop
  rw [← partialTraj_comp_partialTraj n.le_succ hn] at hF
  have h := hF.integral_comp
  rw [partialTraj_succ_self_apply] at h
  exact h.comp_measurable he

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Jensen's inequality in some of the coordinates

Let `x = (x i)` have independent coordinates. If some of the coordinates are replaced by their
means, then the mean of a convex function of `x` does not increase. This is Jensen's inequality for
the replaced coordinates, for fixed values of the others.

## Main results

* `ConvexOn.integral_pi_piecewise_le`: the inequality.
-/

public section

open MeasureTheory

/-- **Jensen's inequality in some of the coordinates.** Let `x` have independent integrable
coordinates with the laws `μ i`, and let `f` be convex and continuous. If the coordinates outside
the set `S` are replaced by their means, then the mean of `f` does not increase. -/
theorem ConvexOn.integral_pi_piecewise_le {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, E i) → ℝ} (hf : ConvexOn ℝ Set.univ f) (hc : Continuous f)
    (hμ : ∀ i, Integrable (fun x => x) (μ i)) (hi : Integrable f (Measure.pi μ)) (S : Set ι)
    [DecidablePred (· ∈ S)]
    (hS : Integrable (fun x => f (S.piecewise x fun i => ∫ y, y ∂μ i)) (Measure.pi μ)) :
    ∫ x, f (S.piecewise x fun i => ∫ y, y ∂μ i) ∂Measure.pi μ ≤ ∫ x, f x ∂Measure.pi μ := by
  have hmp : MeasurePreserving (fun p : (∀ i, E i) × (∀ i, E i) => S.piecewise p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
    simpa only [Set.piecewise_compl] using TauCeti.measurePreserving_piecewise μ Sᶜ
  have h2 : Integrable (fun p : (∀ i, E i) × (∀ i, E i) => f (S.piecewise p.1 p.2))
      ((Measure.pi μ).prod (Measure.pi μ)) := hmp.integrable_comp_of_integrable hi
  have h3 : ∫ x, f x ∂Measure.pi μ =
      ∫ x, ∫ y, f (S.piecewise x y) ∂Measure.pi μ ∂Measure.pi μ := by
    rw [← integral_prod _ h2]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable)
  rw [h3]
  refine integral_mono_ae hS h2.integral_prod_left ?_
  filter_upwards [h2.prod_right_ae] with x hx
  have hcoord (i : ι) : Integrable (fun y : ∀ i, E i => S.piecewise x y i) (Measure.pi μ) := by
    by_cases h : i ∈ S
    · simp [h]
    · simpa [h] using integrable_comp_eval (μ := μ) (i := i) (hμ i)
  have hmean : ∫ y, S.piecewise x y ∂Measure.pi μ = S.piecewise x fun i => ∫ y, y ∂μ i := by
    ext i
    rw [eval_integral fun i => hcoord i]
    by_cases h : i ∈ S
    · simp [h]
    · simpa [h] using integral_comp_eval (μ := μ) (i := i) (hμ i).aestronglyMeasurable
  rw [← hmean]
  exact hf.map_integral_le hc.continuousOn isClosed_univ (.of_forall fun _ => Set.mem_univ _)
    (Integrable.of_eval hcoord) hx

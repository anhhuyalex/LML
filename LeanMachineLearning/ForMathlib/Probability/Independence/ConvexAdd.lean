/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent centered summands increase the mean of a convex function

* `ProbabilityTheory.IndepFun.integral_comp_le_integral_comp_add`: `𝔼 Φ(X) ≤ 𝔼 Φ(X + Y)` for convex
  `Φ` and independent random vectors `X` and `Y` with `𝔼 Y = 0`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Φ : E → ℝ}

/-- **An independent centered summand increases the mean of a convex function**: this is Jensen's
inequality for the conditional law of `X + Y` given `X`. -/
theorem IndepFun.integral_comp_le_integral_comp_add {X Y : Ω → E} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : Integrable Y P) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hΦ : ConvexOn ℝ Set.univ Φ) (hc : Continuous Φ) (hΦX : Integrable (fun ω ↦ Φ (X ω)) P)
    (hΦXY : Integrable (fun ω ↦ Φ (X ω + Y ω)) P) :
    ∫ ω, Φ (X ω) ∂P ≤ ∫ ω, Φ (X ω + Y ω) ∂P := by
  have hXY := hX.prodMk hY.aemeasurable
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hX hY.aemeasurable).1 h
  have hc2 : Continuous fun p : E × E ↦ Φ (p.1 + p.2) := by fun_prop
  have hi : Integrable (fun p : E × E ↦ Φ (p.1 + p.2)) ((P.map X).prod (P.map Y)) := by
    rw [← hlaw]
    exact (integrable_map_measure hc2.aestronglyMeasurable hXY).2 hΦXY
  have hYi : Integrable (fun y ↦ y) (P.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).2 hY
  have hY0' : ∫ y, y ∂P.map Y = 0 :=
    (integral_map (f := fun y ↦ y) hY.aemeasurable continuous_id.aestronglyMeasurable).trans hY0
  calc ∫ ω, Φ (X ω) ∂P = ∫ x, Φ x ∂P.map X :=
        (integral_map hX hc.aestronglyMeasurable).symm
    _ ≤ ∫ x, ∫ y, Φ (x + y) ∂P.map Y ∂P.map X := by
        refine integral_mono_ae ((integrable_map_measure hc.aestronglyMeasurable hX).2 hΦX)
          hi.integral_prod_left ?_
        filter_upwards [hi.prod_right_ae] with x hx
        have hmean : ∫ y, x + y ∂P.map Y = x := by
          rw [integral_add (integrable_const x) hYi, hY0']
          simp
        have h1 := hΦ.map_integral_le (μ := P.map Y) (f := fun y ↦ x + y) hc.continuousOn
          isClosed_univ (by simp) ((integrable_const x).add hYi) hx
        rwa [hmean] at h1
    _ = ∫ p, Φ (p.1 + p.2) ∂(P.map X).prod (P.map Y) := (integral_prod _ hi).symm
    _ = ∫ ω, Φ (X ω + Y ω) ∂P := by
        rw [← hlaw, integral_map hXY hc2.aestronglyMeasurable]

end ProbabilityTheory

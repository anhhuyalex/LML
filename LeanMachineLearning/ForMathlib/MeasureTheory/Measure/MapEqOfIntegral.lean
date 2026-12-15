/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Equality of two laws from the equality of all expectations

If `E G(g) = E G(h)` for every function `G`, then `g` and `h` have the same law. The test functions
are the indicators of the measurable sets, so no integrability is needed. The two random variables
may live on different finite measure spaces.
-/

public section

namespace MeasureTheory

/-- If `∫ G (g ω) dP = ∫ G (h ω) dQ` for every function `G`, then `g` and `h` have the same law. -/
theorem map_eq_map_of_forall_integral_comp_eq {Ω Ω' Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Y] {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {g : Ω → Y} {h : Ω' → Y} (hg : AEMeasurable g P) (hh : AEMeasurable h Q)
    (hG : ∀ G : Y → ℝ, ∫ ω, G (g ω) ∂P = ∫ ω, G (h ω) ∂Q) : P.map g = Q.map h := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs]
  have hI : Measurable (s.indicator (1 : Y → ℝ)) := measurable_one.indicator hs
  rw [integral_map hg hI.aestronglyMeasurable, integral_map hh hI.aestronglyMeasurable]
  exact hG _

end MeasureTheory

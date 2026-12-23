/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Splitting one coordinate off an independent family

`MeasurableEquiv.piFinSuccAbove` separates the coordinate `k` of a family indexed by `Fin (m + 1)`.
This file gives the version for a product with a further factor, in the order used for models with
rows of disorder: the remaining rows and the further factor first, the row `k` last.
-/

public section

namespace MeasureTheory

/-- Split the coordinate `k` of an independent family, keeping a separate factor with the other
coordinates. -/
theorem measurePreserving_piSuccAbove_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SFinite ν] {m : ℕ} (k : Fin (m + 1)) :
    MeasurePreserving
      (fun p : (Fin (m + 1) → X) × Y => (((fun i => p.1 (k.succAbove i)), p.2), p.1 k))
      ((Measure.pi fun _ : Fin (m + 1) => μ).prod ν)
      (((Measure.pi fun _ : Fin m => μ).prod ν).prod μ) := by
  have h₀ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) k).prod
    (MeasurePreserving.id ν)
  have h₁ := measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin m => μ) ν
  have h₂ := Measure.measurePreserving_swap (μ := μ) (ν := (Measure.pi fun _ : Fin m => μ).prod ν)
  exact h₂.comp (h₁.comp h₀)

end MeasureTheory

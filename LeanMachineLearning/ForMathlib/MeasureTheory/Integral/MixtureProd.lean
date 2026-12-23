/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals against the product of a finite mixture with a measure
-/

public section

open scoped NNReal

namespace MeasureTheory

/-- The integral against the product of a finite mixture `∑ j, c j • ν j` with `ρ` is the mixture
of the integrals. -/
theorem integral_sum_smul_prod {α β E J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] (c : J → ℝ≥0) (ν : J → Measure α)
    (ρ : Measure β) [SFinite ρ] {F : α × β → E}
    (hF : ∀ j, Integrable F ((ν j).prod ρ)) :
    ∫ y, F y ∂((∑ j, c j • ν j).prod ρ) = ∑ j, c j • ∫ y, F y ∂((ν j).prod ρ) := by
  have h : (∑ j, c j • ν j).prod ρ = ∑ j, c j • (ν j).prod ρ := by
    rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]
    exact Finset.sum_congr rfl fun j _ => Measure.prod_smul_left _
  rw [h, integral_finsetSum_measure fun j _ => (hF j).smul_measure_nnreal]
  exact Finset.sum_congr rfl fun j _ => integral_smul_nnreal_measure _ _

end MeasureTheory

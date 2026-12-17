/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean absolute deviation on a product space

The mean absolute deviation of a function of two independent variables is at most the mean of its
deviation for a fixed first variable plus the deviation of the conditional mean.
-/

@[expose] public section

namespace MeasureTheory

/-- **The mean absolute deviation on a product space** is at most the mean of the deviations of the
sections plus the deviation of the means of the sections. -/
theorem integral_abs_sub_integral_prod_le {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure S} {ν : Measure Ω} [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {f : S × Ω → ℝ}
    (hf : Integrable f (μ.prod ν)) (c : ℝ) :
    ∫ x, |f x - c| ∂(μ.prod ν) ≤
      ∫ s, ∫ ω, |f (s, ω) - ∫ ω', f (s, ω') ∂ν| ∂ν ∂μ + ∫ s, |∫ ω, f (s, ω) ∂ν - c| ∂μ := by
  have h1 : Integrable (fun x : S × Ω => f x - ∫ ω', f (x.1, ω') ∂ν) (μ.prod ν) :=
    hf.sub (hf.integral_prod_left.comp_fst ν)
  have h2 : Integrable (fun s => ∫ ω, f (s, ω) ∂ν - c) μ :=
    hf.integral_prod_left.sub (integrable_const c)
  rw [← integral_prod (fun x : S × Ω => |f x - ∫ ω', f (x.1, ω') ∂ν|) h1.abs,
    show ∫ s, |∫ ω, f (s, ω) ∂ν - c| ∂μ = ∫ x : S × Ω, |∫ ω, f (x.1, ω) ∂ν - c| ∂(μ.prod ν) by
      simpa using (integral_fun_fst (μ := μ) (ν := ν) fun s => |∫ ω, f (s, ω) ∂ν - c|).symm,
    ← integral_add h1.abs (h2.abs.comp_fst ν)]
  exact integral_mono (hf.sub (integrable_const c)).abs (h1.abs.add (h2.abs.comp_fst ν))
    fun x => abs_sub_le _ _ _

end MeasureTheory

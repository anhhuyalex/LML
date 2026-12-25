/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Real densities are determined by their measures

`MeasureTheory.Integrable.ae_eq_of_withDensity_ofReal_eq`: a nonnegative integrable density is
determined almost everywhere by its measure. This is the real-valued form of
`MeasureTheory.withDensity_eq_iff`.
-/

@[expose] public section

namespace MeasureTheory

/-- Two almost everywhere nonnegative real densities of the same measure, one of them integrable,
agree almost everywhere. -/
theorem Integrable.ae_eq_of_withDensity_ofReal_eq {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : AEMeasurable g μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (h : μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      μ.withDensity fun x => ENNReal.ofReal (g x)) : f =ᵐ[μ] g := by
  filter_upwards [(withDensity_eq_iff hf.aemeasurable.ennreal_ofReal hg.ennreal_ofReal
    hf.lintegral_lt_top.ne).1 h, hf0, hg0] with x hx hfx hgx
  exact (ENNReal.ofReal_eq_ofReal_iff hfx hgx).1 hx

end MeasureTheory

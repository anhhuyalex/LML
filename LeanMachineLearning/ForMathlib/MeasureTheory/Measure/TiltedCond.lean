/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning a tilted measure

`MeasureTheory.Measure.cond_tilted`: conditioning `μ.tilted f` on a measurable set `B` gives the
tilt of the restricted measure, `(μ.tilted f)[|B] = (μ.restrict B).tilted f`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Conditioning a tilted measure on a set** tilts the restricted measure: for `exp f`
integrable and `B` measurable, `(μ.tilted f)[|B] = (μ.restrict B).tilted f`. -/
theorem Measure.cond_tilted {f : α → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ)
    {B : Set α} (hB : MeasurableSet B) : (μ.tilted f)[|B] = (μ.restrict B).tilted f := by
  ext s hs
  rw [cond_apply hB, tilted_apply_eq_ofReal_integral' _ hB,
    tilted_apply_eq_ofReal_integral' _ (hB.inter hs),
    tilted_apply_eq_ofReal_integral' _ hs, Measure.restrict_restrict hs, inter_comm s B]
  simp only [integral_div]
  have hpos0 : ∀ t, 0 ≤ ∫ x in t, Real.exp (f x) ∂μ := fun t =>
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hIB : ∫ x in B ∩ s, Real.exp (f x) ∂μ ≤ ∫ x in B, Real.exp (f x) ∂μ :=
    setIntegral_mono_set hf.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Filter.EventuallySubset.of_subset inter_subset_left)
  have hBZ : ∫ x in B, Real.exp (f x) ∂μ ≤ ∫ x, Real.exp (f x) ∂μ :=
    setIntegral_le_integral hf (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rcases (hpos0 B).eq_or_lt with h0 | hpos
  · have hI : ∫ x in B ∩ s, Real.exp (f x) ∂μ = 0 :=
      le_antisymm (hIB.trans h0.ge) (hpos0 _)
    rw [hI, ← h0]
    simp
  · have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := hpos.trans_le hBZ
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end MeasureTheory

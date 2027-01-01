/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The integral of a supremum over a family with few values

The supremum of `g (w t)` over `t` is a supremum over the range of `w`. So its integral is at most
the number of values of `w` times the largest integral. The number may be infinite.

## Main results

* `MeasureTheory.lintegral_iSup_comp_le_encard_range_mul`
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- **A union bound for the values of a family.** If the integral of `g (w t)` is at most `C ≠ 0`
for every `t`, then the integral of the supremum is at most `C` times the number of different
values of `w`. -/
theorem lintegral_iSup_comp_le_encard_range_mul {Ω E T : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (w : T → E) {g : E → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g (w t)) Q) {C : ℝ≥0∞} (hC : C ≠ 0)
    (h : ∀ t, ∫⁻ ω, g (w t) ω ∂Q ≤ C) :
    ∫⁻ ω, ⨆ t, g (w t) ω ∂Q ≤ ((range w).encard : ℝ≥0∞) * C := by
  rcases (range w).finite_or_infinite with hf | hf
  · have h1 (ω : Ω) : ⨆ t, g (w t) ω ≤ ∑ e ∈ hf.toFinset, g e ω :=
      iSup_le fun t ↦ Finset.single_le_sum (f := fun e ↦ g e ω) (fun _ _ ↦ zero_le)
        (hf.mem_toFinset.2 (mem_range_self t))
    have h2 : ∀ e ∈ hf.toFinset, ∃ t, w t = e := fun e he ↦ hf.mem_toFinset.1 he
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_finsetSum' _ fun e he ↦ by obtain ⟨t, rfl⟩ := h2 e he; exact hg t]
    refine (Finset.sum_le_card_nsmul _ _ C fun e he ↦ ?_).trans_eq ?_
    · obtain ⟨t, rfl⟩ := h2 e he
      exact h t
    · rw [hf.encard_eq_coe_toFinset_card, nsmul_eq_mul]
      simp
  · rw [hf.encard_eq, ENat.toENNReal_top, ENNReal.top_mul hC]
    exact le_top

end MeasureTheory

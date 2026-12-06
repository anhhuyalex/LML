/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Odd functions integrate to zero against a negation-invariant measure

* `MeasureTheory.integral_eq_zero_of_odd`: if `ν` is invariant under the involution `x ↦ -x` and
  `f` is odd, then `∫ f ∂ν = 0`.

No measurability or integrability hypothesis is needed: negation is a measurable equivalence, so
the change of variables holds for every function, and a non-integrable `f` has integral zero by
the junk value of the Bochner integral.
-/

@[expose] public section

namespace MeasureTheory

/-- An odd function has integral zero against a measure invariant under the involution
`x ↦ -x`, with values in any real normed space and without measurability or integrability
hypotheses. -/
theorem integral_eq_zero_of_odd {G E : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure G)
    [ν.IsNegInvariant] {f : G → E} (hf : Function.Odd f) :
    ∫ x, f x ∂ν = 0 := by
  have hmap : ∫ x, f (-x) ∂ν = ∫ x, f x ∂ν := by
    have h := (MeasurableEquiv.neg G).measurableEmbedding.integral_map (μ := ν) f
    have hm : Measure.map (MeasurableEquiv.neg G) ν = ν := Measure.map_neg_eq_self ν
    rw [hm] at h
    exact h.symm
  have h : ∫ x, f x ∂ν = -∫ x, f x ∂ν := by
    rw [← integral_neg, ← hmap]
    exact integral_congr_ae (ae_of_all ν fun x => hf x)
  have h2 : (2 : ℝ) • ∫ x, f x ∂ν = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral of a function against a distribution function

For a finite measure `μ` on `[a, b]` with the distribution function `F t = μ (-∞, t]`, the integral
of `F t * G t` over `[a, b]` is the integral with respect to `μ x` of the integral of `G` over
`[x, b]`. This is the theorem of Fubini, and it is a form of integration by parts.

## Main results

* `MeasureTheory.integral_measureReal_Iic_mul`.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- **Fubini for a distribution function.** -/
theorem integral_measureReal_Iic_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume a b) :
    ∫ t in a..b, μ.real (Iic t) * G t = ∫ x, (∫ t in x..b, G t) ∂μ := by
  have hG' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hG
  set S : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hint : Integrable (S.indicator fun z => G z.1) ((volume.restrict (Ioc a b)).prod μ) :=
    (Integrable.comp_fst hG' μ).indicator hS
  calc ∫ t in a..b, μ.real (Iic t) * G t
      = ∫ t in Ioc a b, ∫ x, S.indicator (fun z => G z.1) (t, x) ∂μ := by
        rw [intervalIntegral.integral_of_le hab]
        congr 1 with t
        have h : (fun x => S.indicator (fun z => G z.1) (t, x)) = (Iic t).indicator fun _ => G t :=
          rfl
        rw [h, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
    _ = ∫ x, (∫ t in Ioc a b, S.indicator (fun z => G z.1) (t, x)) ∂μ :=
        integral_integral_swap (f := fun t x => S.indicator (fun z => G z.1) (t, x)) hint
    _ = _ := by
        refine integral_congr_ae (hμ.mono fun x hx => ?_)
        dsimp only
        have h : (fun t => S.indicator (fun z => G z.1) (t, x)) = (Ici x).indicator G := rfl
        rw [h, intervalIntegral.integral_of_le hx.2, setIntegral_indicator measurableSet_Ici,
          ← integral_Icc_eq_integral_Ioc]
        rcases hx.1.eq_or_lt with rfl | hlt
        · rw [inter_eq_left.2 fun t (ht : t ∈ Ioc a b) => ht.1.le, integral_Icc_eq_integral_Ioc]
        · congr 2
          ext t
          exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨hlt.trans_le ht.1, ht.2⟩, ht.1⟩⟩

end MeasureTheory

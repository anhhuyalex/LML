/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regularizing a small denominator

If a positive random variable satisfies `X ≥ exp (-Y)` with `E Y` bounded, then `E δ / (δ + X)`
is small for small `δ`, uniformly (`integral_div_add_le`). This is the Jensen and Markov
argument of Talagrand's Lemma 6.7.10: `X = ⟨Av ℰ⟩ ≥ exp ⟨-Av H⟩`, `Y = ⟨Av |H|⟩`.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

/-- Pointwise form of the regularization: if `X ≥ exp (-Y)` then
`δ / (δ + X) ≤ √δ + Y / log (1 / √δ)`. -/
theorem div_add_le_sqrt_add_div_log {X Y δ : ℝ} (hX : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hXY : exp (-Y) ≤ X) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / (δ + X) ≤ √δ + Y / Real.log (1 / √δ) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hd : 0 < δ + X := by linarith
  by_cases h : √δ < X
  · have h1 : δ / (δ + X) ≤ √δ := by
      rw [div_le_iff₀ hd]
      have : δ = √δ * √δ := (Real.mul_self_sqrt hδ0.le).symm
      nlinarith
    have : 0 ≤ Y / Real.log (1 / √δ) := div_nonneg hY0 hL.le
    linarith
  · push Not at h
    have h1 : δ / (δ + X) ≤ 1 := by rw [div_le_one hd]; linarith
    have h2 : Real.log (1 / √δ) ≤ Y := by
      have : exp (-Y) ≤ √δ := hXY.trans h
      have h3 := Real.log_le_log (exp_pos _) this
      rw [Real.log_exp] at h3
      rw [one_div, Real.log_inv]
      linarith
    have h4 : 1 ≤ Y / Real.log (1 / √δ) := by rw [le_div_iff₀ hL]; linarith
    linarith [hs.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Regularization of a small denominator (Talagrand, Lemma 6.7.10).** If `X ≥ exp (-Y)` with
`Y ≥ 0` integrable and `E Y ≤ K` (for `X = ⟨Av ℰ⟩` and `Y = ⟨Av |H|⟩`, by Jensen), then for
`0 < δ < 1`, `E δ / (δ + X) ≤ √δ + K / log (1 / √δ)`. -/
theorem integral_div_add_le {X Y : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, δ / (δ + X ω) ∂P ≤ √δ + K / Real.log (1 / √δ) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hpt : ∀ ω, δ / (δ + X ω) ≤ √δ + Y ω / Real.log (1 / √δ) := fun ω =>
    div_add_le_sqrt_add_div_log (hX ω) (hY0 ω) (hXY ω) hδ0 hδ1
  have hint : Integrable (fun ω => √δ + Y ω / Real.log (1 / √δ)) P :=
    (integrable_const _).add (hY.div_const _)
  calc ∫ ω, δ / (δ + X ω) ∂P ≤ ∫ ω, (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => div_nonneg hδ0.le (by linarith [hX ω]))
          hint (ae_of_all _ hpt)
    _ = √δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ) := by
        rw [integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ √δ + K / Real.log (1 / √δ) := by
        have := div_le_div_of_nonneg_right hK hL.le
        linarith

/-- **Lemma 6.7.10.** If `|A| ≤ C X`, `X ≥ exp (-Y)`, `Y ≥ 0` with `E Y ≤ K`, then for `0 < δ < 1`
`E |A / X - A / (δ + X)| ≤ C (√δ + K / log (1 / √δ))`, a bound that tends to `0` with `δ`
uniformly in everything but `C` and `K`. -/
theorem integral_abs_div_sub_div_add_le {A X Y : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ ω, |A ω| ≤ C * X ω) (hX : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, |A ω / X ω - A ω / (δ + X ω)| ∂P ≤ C * (√δ + K / Real.log (1 / √δ)) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hint : Integrable (fun ω => C * (√δ + Y ω / Real.log (1 / √δ))) P :=
    ((integrable_const _).add (hY.div_const _)).const_mul C
  have hpt : ∀ ω, |A ω / X ω - A ω / (δ + X ω)| ≤ C * (√δ + Y ω / Real.log (1 / √δ)) := fun ω => by
    have h1 := div_add_le_sqrt_add_div_log (hX ω) (hY0 ω) (hXY ω) hδ0 hδ1
    have hd : 0 < δ + X ω := by linarith [hX ω]
    by_cases h0 : X ω = 0
    · have : A ω = 0 := by
        have := hA ω
        rw [h0, mul_zero] at this
        exact abs_nonpos_iff.1 this
      simp only [this, zero_div, sub_self, abs_zero]
      exact mul_nonneg hC (add_nonneg hs.le (div_nonneg (hY0 ω) hL.le))
    · have hXp : 0 < X ω := lt_of_le_of_ne (hX ω) (Ne.symm h0)
      have e : A ω / X ω - A ω / (δ + X ω) = A ω * δ / (X ω * (δ + X ω)) := by
        field_simp
        ring
      rw [e, abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos (mul_pos hXp hd)]
      calc |A ω| * δ / (X ω * (δ + X ω)) ≤ (C * X ω) * δ / (X ω * (δ + X ω)) := by
            gcongr
            exact hA ω
        _ = C * (δ / (δ + X ω)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC
  calc ∫ ω, |A ω / X ω - A ω / (δ + X ω)| ∂P ≤
      ∫ ω, C * (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = C * (√δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ)) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ C * (√δ + K / Real.log (1 / √δ)) := by
        have := div_le_div_of_nonneg_right hK hL.le
        exact mul_le_mul_of_nonneg_left (by linarith) hC

end MeasureTheory

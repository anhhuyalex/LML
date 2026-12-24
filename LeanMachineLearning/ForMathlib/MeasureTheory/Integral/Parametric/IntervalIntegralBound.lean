/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Averaging a bound that holds for every sample against an interval integral

If a bounded jointly measurable function `F B x` has `∫_{a}^{b} F B x dB ≤ c` for every sample `x`,
then the average over a probability measure of the sample satisfies
`∫_{a}^{b} (∫ F B x dP(x)) dB ≤ c`.  This is the Fubini step that turns the bound
`∫_{B₁}^{B₂} Var_B(S̄) dB ≤ 2 / (β N)`, valid for every fixed field, into a bound for the average
over the random fields (Krzakala--Zdeborová, Exercise 2.2 (3)).

* `intervalIntegrable_integral_of_bounded`: the averaged function is interval integrable.
* `intervalIntegral_integral_le_of_forall_le`: the averaged bound.
* `intervalIntegral_comp_add_sub_comp_sub_le`: the integral of `m (t + y) - m (t - y)` for a bounded
  function `m` is at most `4 y M`.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {P : Measure X} {F : ℝ → X → ℝ} {M : ℝ}

/-- The average over a probability measure of a bounded jointly measurable function of `(B, x)` is
interval integrable in `B`. -/
theorem intervalIntegrable_integral_of_bounded [IsProbabilityMeasure P]
    (hF : Measurable (uncurry F)) (hM : ∀ B x, |F B x| ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun B => ∫ x, F B x ∂P) volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun ?_ (ae_of_all _ fun B => ?_)
  · exact (hF.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := P) (f := F B) (C := M)
      (ae_of_all _ fun x => by simpa using hM B x)
    simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this ⊢
    exact this.trans (le_abs_self M)

/-- **Averaging a bound that holds for every sample.** If `F` is bounded and jointly measurable and
`∫_{a}^{b} F B x dB ≤ c` for every `x`, then `∫_{a}^{b} ∫ F B x dP dB ≤ c`. -/
theorem intervalIntegral_integral_le_of_forall_le [IsProbabilityMeasure P]
    (hF : Measurable (uncurry F)) (hM : ∀ B x, |F B x| ≤ M) {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ x, ∫ B in a..b, F B x ≤ c) : ∫ B in a..b, ∫ x, F B x ∂P ≤ c := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]; infer_instance
  have h_int : Integrable (uncurry F) ((volume.restrict (Set.uIoc a b)).prod P) :=
    Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hM p.1 p.2)
  rw [intervalIntegral_integral_swap h_int]
  have h2 : Integrable (fun x => ∫ B in a..b, F B x) P := by
    have := h_int.integral_prod_right
    simpa [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab] using this
  calc ∫ x, (∫ B in a..b, F B x) ∂P ≤ ∫ _x, c ∂P := integral_mono h2 (integrable_const c) h
    _ = c := by simp

/-- **Symmetric differences of a bounded function.** If `|m| ≤ M` on `[t₁ - y, t₂ + y]`, then
`∫ (m (t + y) - m (t - y)) dt ≤ 4 y M` over `[t₁, t₂]`: after a shift, the two integrals differ only
on two intervals of length `2 y`. -/
theorem intervalIntegral_comp_add_sub_comp_sub_le {m : ℝ → ℝ} {t₁ t₂ y M : ℝ} (ht : t₁ ≤ t₂)
    (hy : 0 ≤ y) (hm : IntervalIntegrable m volume (t₁ - y) (t₂ + y))
    (hM : ∀ t ∈ Set.Icc (t₁ - y) (t₂ + y), |m t| ≤ M) :
    ∫ t in t₁..t₂, (m (t + y) - m (t - y)) ≤ 4 * y * M := by
  have hsub : ∀ {s t}, s ∈ Set.Icc (t₁ - y) (t₂ + y) → t ∈ Set.Icc (t₁ - y) (t₂ + y) →
      IntervalIntegrable m volume s t := fun hs ht' => hm.mono_set (by
    rw [Set.uIcc_of_le (hs.1.trans hs.2)]
    exact Set.uIcc_subset_Icc hs ht')
  have hb : ∀ s ∈ Set.Icc (t₁ - y) (t₂ + y), ∀ t ∈ Set.Icc (t₁ - y) (t₂ + y), s ≤ t →
      |∫ x in s..t, m x| ≤ M * (t - s) := fun s hs t ht' hst => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := m) (C := M)
      fun x hx => by
        rw [Set.uIoc_of_le hst] at hx
        exact hM x ⟨hs.1.trans hx.1.le, hx.2.trans ht'.2⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this
  have i1 : t₁ - y ∈ Set.Icc (t₁ - y) (t₂ + y) := ⟨le_rfl, by linarith⟩
  have i2 : t₁ + y ∈ Set.Icc (t₁ - y) (t₂ + y) := ⟨by linarith, by linarith⟩
  have i3 : t₂ - y ∈ Set.Icc (t₁ - y) (t₂ + y) := ⟨by linarith, by linarith⟩
  have i4 : t₂ + y ∈ Set.Icc (t₁ - y) (t₂ + y) := ⟨by linarith, le_rfl⟩
  rw [intervalIntegral.integral_sub (by simpa using (hsub i2 i4).comp_add_right y)
    (by simpa using (hsub i1 i3).comp_sub_right y), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_sub_right]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub i1 i2) (hsub i2 i4)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hsub i1 i3) (hsub i3 i4)
  have h3 := (abs_le.1 (hb _ i1 _ i2 (by linarith))).1
  have h4 := (abs_le.1 (hb _ i3 _ i4 (by linarith))).2
  linarith

end MeasureTheory

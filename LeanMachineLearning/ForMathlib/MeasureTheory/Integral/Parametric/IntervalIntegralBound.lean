/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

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
* `intervalIntegral_add_sub_two_mul_le_of_lipschitzOnWith`: the integral of the second difference
  `F (t + y) + F (t - y) - 2 F t` of an `M`-Lipschitz function `F` is at most `2 y² M`.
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
    have := norm_integral_le_of_ae_norm_le (μ := P) (f := F B) (C := M)
      (ae_of_all _ fun x => by simpa using hM B x)
    simp only [Real.norm_eq_abs] at this ⊢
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

/-- **Second differences of a Lipschitz function.** If `F` is `M`-Lipschitz on `[t₁ - y, t₂ + y]`,
then `∫ (F (t + y) + F (t - y) - 2 F t) dt ≤ 2 y² M` over `[t₁, t₂]`: the second difference is a
symmetric difference of `t ↦ F (t + y / 2) - F (t - y / 2)`, which is bounded by `y M`. -/
theorem intervalIntegral_add_sub_two_mul_le_of_lipschitzOnWith {F : ℝ → ℝ} {t₁ t₂ y : ℝ}
    {M : NNReal} (ht : t₁ ≤ t₂) (hy : 0 ≤ y)
    (hF : LipschitzOnWith M F (Set.Icc (t₁ - y) (t₂ + y))) :
    ∫ t in t₁..t₂, (F (t + y) + F (t - y) - 2 * F t) ≤ 2 * y ^ 2 * M := by
  have hmaps {s : ℝ} (hs : |s| ≤ y / 2) :
      Set.MapsTo (fun t => t + s) (Set.Icc (t₁ - y / 2) (t₂ + y / 2))
        (Set.Icc (t₁ - y) (t₂ + y)) := fun t ht => by
    have := abs_le.1 hs
    constructor <;> linarith [ht.1, ht.2]
  have hp := hmaps (s := y / 2) (abs_of_nonneg (by positivity)).le
  have hm := hmaps (s := -(y / 2)) ((abs_neg _).trans (abs_of_nonneg (by positivity))).le
  have h := intervalIntegral_comp_add_sub_comp_sub_le (y := y / 2) (M := M * y)
    (m := fun t => F (t + y / 2) - F (t + -(y / 2))) ht (by positivity)
    (((hF.continuousOn.comp (by fun_prop) hp).sub
      (hF.continuousOn.comp (by fun_prop) hm)).intervalIntegrable_of_Icc (by linarith))
    fun t ht => by
      have := hF.dist_le_mul _ (hp ht) _ (hm ht)
      rwa [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, sub_neg_eq_add, add_halves,
        abs_of_nonneg hy] at this
  refine Eq.trans_le ?_ (h.trans_eq (by ring))
  congr 1 with t
  ring_nf

end MeasureTheory

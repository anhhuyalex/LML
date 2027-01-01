/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rounding a conditional probability

Let `h` be the conditional probability of an event `A` given a `σ`-algebra `m`. The event
`B = {1 / 2 ≤ h}` belongs to `m`, and `ℙ(A ∆ B) = E [min (h, 1 - h)] ≤ 2 E [(1_A - h)²]`. So an
event whose indicator is close in `L²` to a function measurable with respect to `m` is close to an
event in `m`.

## Main results

* `MeasureTheory.measureReal_symmDiff_half_le_two_mul_integral_sq`: the inequality for every
  function `h` with values in `[0, 1]` that has the same integral as the indicator of `A` against
  `1`, `h` and the indicator of `B`.
* `MeasureTheory.measureReal_symmDiff_half_le_four_mul_integral_sq`: the inequality with the
  constant `4` for an arbitrary function.
* `MeasureTheory.measureReal_symmDiff_half_le_condExp_le`: the case of a conditional probability.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.13(a).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 9.1.
-/

public section

open Set
open scoped symmDiff

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω}

omit [IsFiniteMeasure μ] in
/-- **Rounding any function to an event** (Boucheron, Lugosi and Massart, Exercise 9.1, there for
the cube): `μ (A ∆ {1 / 2 ≤ g}) ≤ 4 ∫ (1_A - g)²`. Neither `A` nor `g` needs to be measurable. -/
theorem measureReal_symmDiff_half_le_four_mul_integral_sq {g : Ω → ℝ}
    (hg : Integrable (fun x => (A.indicator (fun _ => (1 : ℝ)) x - g x) ^ 2) μ) :
    μ.real (A ∆ {x | 1 / 2 ≤ g x}) ≤ 4 * ∫ x, (A.indicator (fun _ => (1 : ℝ)) x - g x) ^ 2 ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sq_nonneg _) hg (1 / 4)
  have hsub : A ∆ {x | 1 / 2 ≤ g x} ⊆
      {x | 1 / 4 ≤ (A.indicator (fun _ => (1 : ℝ)) x - g x) ^ 2} := by
    rintro x (⟨hx, hg⟩ | ⟨hg, hx⟩)
    · have : g x < 1 / 2 := not_le.1 hg
      simp only [mem_ofPred_eq, indicator_of_mem hx]
      nlinarith
    · have : 1 / 2 ≤ g x := hg
      simp only [mem_ofPred_eq, indicator_of_notMem hx]
      nlinarith
  have h1 := measureReal_mono hsub (hg.measure_ge_lt_top (by norm_num)).ne
  linarith

/-- **Rounding a function to an event** (van Handel, Problem 8.13(a), with the constant `2` instead
of `4`): let `0 ≤ h ≤ 1`, and suppose that `h` and the indicator of `A` have the same integral, the
same integral against `h`, and the same integral over `B = {1 / 2 ≤ h}`. Then
`μ (A ∆ B) ≤ 2 ∫ (1_A - h)²`. -/
theorem measureReal_symmDiff_half_le_two_mul_integral_sq {h : Ω → ℝ} (hA : MeasurableSet A)
    (hh : AEStronglyMeasurable h μ) (hB : MeasurableSet {x | 1 / 2 ≤ h x})
    (h0 : ∀ᵐ x ∂μ, 0 ≤ h x) (h1 : ∀ᵐ x ∂μ, h x ≤ 1) (hint : ∫ x, h x ∂μ = μ.real A)
    (hsq : ∫ x, h x ^ 2 ∂μ = ∫ x in A, h x ∂μ)
    (hhalf : ∫ x in {x | 1 / 2 ≤ h x}, h x ∂μ = μ.real (A ∩ {x | 1 / 2 ≤ h x})) :
    μ.real (A ∆ {x | 1 / 2 ≤ h x}) ≤
      2 * ∫ x, (A.indicator (fun _ => (1 : ℝ)) x - h x) ^ 2 ∂μ := by
  set B := {x | 1 / 2 ≤ h x} with hBdef
  have hhi : Integrable h μ := .of_bound hh 1 (by
    filter_upwards [h0, h1] with x h0 h1
    rwa [Real.norm_of_nonneg h0])
  have hh2 : Integrable (fun x => h x ^ 2) μ := .of_bound (hh.pow 2) 1 (by
    filter_upwards [h0, h1] with x h0 h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h0 h1)
  have hA1 : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hA
  have hB1 : Integrable (B.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hB
  have hAh := hhi.indicator hA
  have hBh := hhi.indicator hB
  have hright : ∫ x, (A.indicator (fun _ => (1 : ℝ)) x - h x) ^ 2 ∂μ =
      ∫ x, (h x - h x ^ 2) ∂μ := by
    rw [integral_sub hhi hh2, hint, hsq]
    calc _ = ∫ x, (A.indicator (fun _ => (1 : ℝ)) x - 2 * A.indicator h x + h x ^ 2) ∂μ :=
          integral_congr_ae (.of_forall fun x => by
            by_cases hx : x ∈ A
            · simp only [indicator_of_mem hx]
              ring
            · simp [hx])
      _ = μ.real A - 2 * ∫ x in A, h x ∂μ + ∫ x, h x ^ 2 ∂μ := by
          refine (integral_add (hA1.sub (hAh.const_mul 2)) hh2).trans (congrArg (· + _) ?_)
          refine (integral_sub hA1 (hAh.const_mul 2)).trans ?_
          simp only [integral_const_mul, integral_indicator hA, setIntegral_const, smul_eq_mul,
            mul_one]
      _ = _ := by rw [hsq]; ring
  have hleft : μ.real (A ∆ B) =
      ∫ x, (h x + B.indicator (fun _ => (1 : ℝ)) x - 2 * B.indicator h x) ∂μ := by
    have h2 : ∫ x, (h x + B.indicator (fun _ => (1 : ℝ)) x - 2 * B.indicator h x) ∂μ =
        μ.real A + μ.real B - 2 * μ.real (A ∩ B) := by
      refine (integral_sub (hhi.add hB1) (hBh.const_mul 2)).trans (congrArg₂ (· - ·) ?_ ?_)
      · refine (integral_add hhi hB1).trans ?_
        rw [hint, integral_indicator hB]
        simp only [setIntegral_const, smul_eq_mul, mul_one]
      · rw [integral_const_mul, integral_indicator hB, hhalf]
    have h3 := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
    have h4 := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
    rw [inter_comm] at h4
    rw [h2, measureReal_symmDiff_eq hA hB]
    linarith
  rw [hleft, hright, ← integral_const_mul]
  refine integral_mono_ae ((hhi.add hB1).sub (hBh.const_mul 2)) ((hhi.sub hh2).const_mul 2) ?_
  filter_upwards [h0, h1] with x h0 h1
  by_cases hx : 1 / 2 ≤ h x
  · simp only [Set.indicator, hBdef, Set.mem_ofPred_eq, hx, ite_true]
    nlinarith
  · simp only [Set.indicator, hBdef, Set.mem_ofPred_eq, hx, ite_false]
    nlinarith

/-- **Rounding a conditional probability** (van Handel, Problem 8.13(a)): if `h` is the conditional
probability of the event `A` given a `σ`-algebra, then `μ (A ∆ {1 / 2 ≤ h}) ≤ 2 ∫ (1_A - h)²`. -/
theorem measureReal_symmDiff_half_le_condExp_le (hm : m ≤ mΩ) (hA : MeasurableSet A) :
    μ.real (A ∆ {x | 1 / 2 ≤ (μ[A.indicator fun _ => (1 : ℝ)|m]) x}) ≤
      2 * ∫ x, (A.indicator (fun _ => (1 : ℝ)) x -
        (μ[A.indicator fun _ => (1 : ℝ)|m]) x) ^ 2 ∂μ := by
  have hA1 : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hA
  have hmeas : StronglyMeasurable[m] (μ[A.indicator fun _ => (1 : ℝ)|m]) :=
    stronglyMeasurable_condExp
  have hB : MeasurableSet[m] {x | 1 / 2 ≤ (μ[A.indicator fun _ => (1 : ℝ)|m]) x} :=
    measurableSet_le measurable_const hmeas.measurable
  have h0 : ∀ᵐ x ∂μ, 0 ≤ (μ[A.indicator fun _ => (1 : ℝ)|m]) x :=
    condExp_nonneg (.of_forall fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
  have h1 : ∀ᵐ x ∂μ, (μ[A.indicator fun _ => (1 : ℝ)|m]) x ≤ 1 := by
    have h := condExp_mono (m := m) hA1 (integrable_const (1 : ℝ))
      (.of_forall fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    rwa [condExp_const hm] at h
  have hmul : Integrable ((μ[A.indicator fun _ => (1 : ℝ)|m]) * A.indicator fun _ => (1 : ℝ)) μ :=
    hA1.bdd_mul (c := 1) (hmeas.mono hm).aestronglyMeasurable (by
      filter_upwards [h0, h1] with x h0 h1
      rwa [Real.norm_of_nonneg h0])
  refine measureReal_symmDiff_half_le_two_mul_integral_sq hA (hmeas.mono hm).aestronglyMeasurable
    (hm _ hB) h0 h1 ?_ ?_ ?_
  · rw [integral_condExp hm, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  · have h := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hmeas hmul hA1)
    rw [integral_condExp hm] at h
    rw [← integral_indicator hA]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans
      (h.symm.trans (integral_congr_ae (.of_forall fun x => ?_)))
    · simp [sq]
    · by_cases hx : x ∈ A <;> simp [hx]
  · rw [setIntegral_condExp hm hA1 hB, setIntegral_indicator hA, inter_comm]
    simp only [setIntegral_const, smul_eq_mul, mul_one]

end MeasureTheory

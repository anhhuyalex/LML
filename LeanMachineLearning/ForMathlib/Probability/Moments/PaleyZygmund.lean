/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# The Paley--Zygmund inequality and the truncated mean

Talagrand, Proposition A.12.1, (A.80): for `X ≥ 0` (almost everywhere) in `L²`,
`P (X ≥ E X / 2) ≥ (E X)² / (4 E X²)`.
It is stated without division as `(E X)² ≤ 4 E X² P (X ≥ E X / 2)`.
Consequence used for Lemma 4.3.12: if `E X² ≤ C (E X)²` then
`E min d X ≥ min d (E X / 2) / (4 C)` for every `d ≥ 0`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Paley--Zygmund inequality (Talagrand (A.80)).** For an almost everywhere nonnegative `X`
in `L²`, `(E X)² ≤ 4 E X² P (X ≥ E X / 2)`. -/
theorem integral_sq_le_four_mul_integral_sq_mul_measureReal_ge {X : Ω → ℝ}
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hL2 : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤
      4 * (∫ ω, X ω ^ 2 ∂P) * P.real {ω | (∫ ω', X ω' ∂P) / 2 ≤ X ω} := by
  set m : ℝ := ∫ ω, X ω ∂P with hm
  set A : Set Ω := {ω | m / 2 ≤ X ω} with hA
  have hAm : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const hL2.aestronglyMeasurable.aemeasurable
  have hint : Integrable X P := hL2.integrable one_le_two
  have hind : MemLp (A.indicator fun _ => (1 : ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hAm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have hXI : Integrable (fun ω => X ω * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    hL2.integrable_mul hind
  -- `E X ≤ E[X 1_A] + E X / 2`
  have hsplit : m ≤ ∫ ω, X ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P + m / 2 := by
    have h1 : ∀ ω, X ω ≤ X ω * A.indicator (fun _ => (1 : ℝ)) ω + m / 2 := fun ω => by
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, mul_one]
        linarith
      · simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]
        exact (not_le.1 hω).le
    calc m ≤ ∫ ω, (X ω * A.indicator (fun _ => (1 : ℝ)) ω + m / 2) ∂P :=
          integral_mono hint (hXI.add (integrable_const _)) h1
      _ = _ := by rw [integral_add hXI (integrable_const _), integral_const]; simp
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hL2 hind
  have hind2 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ^ 2 ∂P = P.real A := by
    have : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω ^ 2 = A.indicator (fun _ => (1 : ℝ)) ω :=
      fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
    simp only [this]
    rw [integral_indicator₀ hAm]
    simp
  rw [hind2] at hcs
  set I := ∫ ω, X ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ m / 2) (by linarith : m / 2 ≤ I)]

/-- **Truncated mean from the second moment method.** If `X ∈ L²` is a.e. nonnegative with
`E X² ≤ C (E X)²`, then for every `d ≥ 0`, `E min d X ≥ min d (E X / 2) / (4 C)`. No sign
condition on `C` is needed: for `C ≤ 0` the left side is nonpositive. -/
theorem min_div_le_integral_min_of_integral_sq_le {X : Ω → ℝ}
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hL2 : MemLp X 2 P) {C d : ℝ} (hd : 0 ≤ d)
    (hCX : ∫ ω, X ω ^ 2 ∂P ≤ C * (∫ ω, X ω ∂P) ^ 2) :
    min d ((∫ ω, X ω ∂P) / 2) / (4 * C) ≤ ∫ ω, min d (X ω) ∂P := by
  set m : ℝ := ∫ ω, X ω ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have hint : Integrable X P := hL2.integrable one_le_two
  have hminint : Integrable (fun ω => min d (X ω)) P :=
    (integrable_const d).mono' (aestronglyMeasurable_const.inf hL2.aestronglyMeasurable)
      (h0.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd hω)]
        exact min_le_left _ _)
  have hnonneg : 0 ≤ ∫ ω, min d (X ω) ∂P :=
    integral_nonneg_of_ae (h0.mono fun ω hω => le_min hd hω)
  rcases le_or_gt C 0 with hC | hC
  · exact (div_nonpos_of_nonneg_of_nonpos (le_min hd (div_nonneg hm0 two_pos.le))
      (by linarith)).trans hnonneg
  rcases hm0.eq_or_lt with h | hpos
  · rw [← h, zero_div, min_eq_right hd, zero_div]
    exact hnonneg
  set A : Set Ω := {ω | m / 2 ≤ X ω} with hA
  have hAm : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const hL2.aestronglyMeasurable.aemeasurable
  have hPZ := integral_sq_le_four_mul_integral_sq_mul_measureReal_ge h0 hL2
  have hPA : 1 / (4 * C) ≤ P.real A := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : m ^ 2 ≤ 4 * (C * m ^ 2) * P.real A :=
      hPZ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCX (by norm_num)) measureReal_nonneg)
    have h2 : m ^ 2 * 1 ≤ m ^ 2 * (P.real A * (4 * C)) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hlow : min d (m / 2) * P.real A ≤ ∫ ω, min d (X ω) ∂P := by
    have hI : ∫ ω, A.indicator (fun _ => min d (m / 2)) ω ∂P = min d (m / 2) * P.real A := by
      rw [integral_indicator₀ hAm, integral_const, smul_eq_mul, mul_comm,
        measureReal_restrict_apply_univ]
    rw [← hI]
    refine integral_mono_ae ((integrable_const _).indicator₀ hAm) hminint (h0.mono fun ω h0ω => ?_)
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact min_le_min_left d hω
    · rw [Set.indicator_of_notMem hω]
      exact le_min hd h0ω
  calc min d (m / 2) / (4 * C) = min d (m / 2) * (1 / (4 * C)) := by ring
    _ ≤ min d (m / 2) * P.real A :=
        mul_le_mul_of_nonneg_left hPA (le_min hd (by positivity))
    _ ≤ _ := hlow

end ProbabilityTheory

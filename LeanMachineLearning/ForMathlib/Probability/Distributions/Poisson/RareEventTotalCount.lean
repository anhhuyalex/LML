/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# The total count on a rare event

For independent Poisson counts `n_C ~ Po(r_C)` and an event `B` of small probability, the total
count `R = ∑ n_C` satisfies `E[R 1_B] ≤ (t P(B) + E R² / t) / 2` for every `t > 0`, with
`E R² = Λ + Λ²`, `Λ = ∑ r_C`: the elementary inequality `R 1_B ≤ (t 1_B + R² / t) / 2`.

## Main declaration

* `ProbabilityTheory.integral_indicator_total_count_le`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {M : Type*} [Fintype M]

/-- **The total Poisson count on a rare event.** For independent counts `n_C ~ Po(r_C)`, an event
`B` with probability at most `K` and any `t > 0`,
`E[(∑ n_C) 1_B] ≤ (t K + (Λ + Λ²) / t) / 2`, `Λ = ∑ r_C`. -/
theorem integral_indicator_total_count_le (r : M → ℝ≥0) (B : Set (M → ℕ)) {K t : ℝ} (ht : 0 < t)
    (hB : (Measure.pi fun C : M => poissonMeasure (r C)).real B ≤ K) :
    ∫ n, B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n
        ∂Measure.pi (fun C : M => poissonMeasure (r C)) ≤
      (t * K + ((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) / t) / 2 := by
  set P : Measure (M → ℕ) := Measure.pi fun C : M => poissonMeasure (r C) with hP
  have hlaw := hasLaw_sum_pi_poissonMeasure r
  have hBm : MeasurableSet B := (Set.to_countable B).measurableSet
  have hsq : Integrable (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ) ^ 2) P := by
    exact hlaw.integrable_comp (f := fun m : ℕ => (m : ℝ) ^ 2)
      (integrable_pow_natCast_poissonMeasure (∑ C, r C) 2)
  have hsqv : ∫ n, ((∑ C, n C : ℕ) : ℝ) ^ 2 ∂P = (∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2 := by
    have := hlaw.integral_comp (f := fun m : ℕ => (m : ℝ) ^ 2)
      (measurable_from_nat (f := fun m : ℕ => (m : ℝ) ^ 2)).aestronglyMeasurable
    rw [Function.comp_def] at this
    rw [this, integral_sq_poissonMeasure]
  have hind : Integrable (B.indicator fun _ : M → ℕ => t) P :=
    (integrable_const t).indicator hBm
  have hpt : ∀ n, B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n ≤
      (B.indicator (fun _ => t) n + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2 := by
    intro n
    by_cases hn : n ∈ B
    · simp only [Set.indicator_of_mem hn]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← sub_nonneg]
      have : (t + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) - ((∑ C, n C : ℕ) : ℝ) * 2 =
          (t - ((∑ C, n C : ℕ) : ℝ)) ^ 2 / t := by field_simp; ring
      rw [this]; positivity
    · simp only [Set.indicator_of_notMem hn]
      positivity
  have hint : Integrable (fun n : M → ℕ => (B.indicator (fun _ => t) n +
      ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2) P := ((hind.add (hsq.div_const t)).div_const 2)
  have hmeas : AEStronglyMeasurable (B.indicator fun n : M → ℕ =>
      ((∑ C, n C : ℕ) : ℝ)) P :=
    (measurable_of_countable _).aestronglyMeasurable
  calc _ ≤ ∫ n, (B.indicator (fun _ => t) n + ((∑ C, n C : ℕ) : ℝ) ^ 2 / t) / 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun n => Set.indicator_nonneg
          (fun _ _ => Nat.cast_nonneg _) n) hint (ae_of_all _ hpt)
    _ = (t * P.real B + (∫ n, ((∑ C, n C : ℕ) : ℝ) ^ 2 ∂P) / t) / 2 := by
        rw [integral_div, integral_add hind (hsq.div_const t), integral_indicator_const t hBm,
          integral_div, smul_eq_mul]
        ring
    _ ≤ _ := by
        rw [hsqv]
        have := mul_le_mul_of_nonneg_left hB ht.le
        linarith

/-- **Replacing a function of the counts by a function of the total count off a rare event.**
Let `n_C ~ Po(r_C)` be independent, `R = ∑ n_C`, and let `f` (of the counts) and `h` (of the total
count) satisfy `|f n| ≤ c₁ R(n)`, `|h m| ≤ c₂ m`. If `f n = h (R n)` off an event `B` of probability
at most `K`, then for every `t > 0`
`|E f(n) - E_{m ~ Po(Λ)} h(m)| ≤ (c₁ + c₂) (t K + (Λ + Λ²) / t) / 2`, `Λ = ∑ r_C`. -/
theorem abs_integral_sub_integral_poissonMeasure_le (r : M → ℝ≥0) (B : Set (M → ℕ))
    (f : (M → ℕ) → ℝ) (h : ℕ → ℝ) {c₁ c₂ K t : ℝ} (ht : 0 < t) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ n, |f n| ≤ c₁ * ((∑ C, n C : ℕ) : ℝ)) (hh : ∀ m : ℕ, |h m| ≤ c₂ * m)
    (hgood : ∀ n ∉ B, f n = h (∑ C, n C))
    (hB : (Measure.pi fun C : M => poissonMeasure (r C)).real B ≤ K) :
    |∫ n, f n ∂Measure.pi (fun C : M => poissonMeasure (r C)) -
        ∫ m, h m ∂poissonMeasure (∑ C, r C)| ≤
      (c₁ + c₂) * ((t * K + ((∑ C, r C : ℝ≥0) + (∑ C, r C : ℝ≥0) ^ 2) / t) / 2) := by
  set P : Measure (M → ℕ) := Measure.pi fun C : M => poissonMeasure (r C) with hP
  have hRlaw := hasLaw_sum_pi_poissonMeasure r
  have hRint : Integrable (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) P := by
    have := integrable_id_poissonMeasure (∑ C, r C)
    rw [← hRlaw.map_eq] at this
    exact (integrable_map_measure
      (measurable_from_nat (f := fun m : ℕ => (m : ℝ))).aestronglyMeasurable
      hRlaw.aemeasurable).1 this
  have hfm : Measurable f := measurable_of_countable f
  have hhm : Measurable fun n : M → ℕ => h (∑ C, n C) :=
    (measurable_from_nat (f := h)).comp (measurable_of_countable _)
  have hfi : Integrable f P := (hRint.const_mul c₁).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun n => by simpa using hf n)
  have hhi : Integrable (fun n : M → ℕ => h (∑ C, n C)) P :=
    (hRint.const_mul c₂).mono' hhm.aestronglyMeasurable
      (ae_of_all _ fun n => by rw [Real.norm_eq_abs]; exact hh _)
  have hmap : ∫ m, h m ∂poissonMeasure (∑ C, r C) = ∫ n, h (∑ C, n C) ∂P := by
    rw [← hRlaw.map_eq, integral_map hRlaw.aemeasurable
      (measurable_from_nat (f := h)).aestronglyMeasurable]
  rw [hmap, ← integral_sub hfi hhi]
  have hpt : ∀ n, |f n - h (∑ C, n C)| ≤
      (c₁ + c₂) * B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n := by
    intro n
    by_cases hn : n ∈ B
    · rw [Set.indicator_of_mem hn]
      calc _ ≤ |f n| + |h (∑ C, n C)| := abs_sub _ _
        _ ≤ _ := by linarith [hf n, hh (∑ C, n C)]
    · rw [Set.indicator_of_notMem hn, hgood n hn]; simp
  have hBm : MeasurableSet B := (Set.to_countable B).measurableSet
  have hind : Integrable (B.indicator fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) P :=
    hRint.indicator hBm
  calc _ ≤ ∫ n, |f n - h (∑ C, n C)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ n, (c₁ + c₂) * B.indicator (fun n : M → ℕ => ((∑ C, n C : ℕ) : ℝ)) n ∂P :=
        integral_mono (hfi.sub hhi).abs (hind.const_mul _) hpt
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_indicator_total_count_le r B ht hB)
          (by linarith)

end ProbabilityTheory

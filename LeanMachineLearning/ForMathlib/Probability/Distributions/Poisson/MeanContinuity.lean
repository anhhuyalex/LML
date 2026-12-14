/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# Poisson averages of bounded functions are Lipschitz in the mean

Coupling `Po(a + d)` with `Po(a) + Po(d)`, which differ only where the `Po(d)` summand is not
zero, shows `|∫ g dPo(a) - ∫ g dPo(b)| ≤ 2 C |a - b|` for `|g| ≤ C`. Used in the last step of the
proof of Talagrand's Lemma 6.7.12 (`E r' = α' p → α p`).

## Main declarations

* `ProbabilityTheory.abs_integral_poissonMeasure_sub_le`
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- One direction: increasing the mean by `d` changes a Poisson average of `|g| ≤ C` by at most
`2 C d`. -/
theorem abs_integral_poissonMeasure_add_sub_le (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C)
    (a d : ℝ≥0) :
    |∫ n, g n ∂poissonMeasure (a + d) - ∫ n, g n ∂poissonMeasure a| ≤ 2 * C * d := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  set Q := (poissonMeasure a).prod (poissonMeasure d)
  have hk : Measurable fun x : ℕ × ℕ => x.1 + x.2 := by fun_prop
  have h1 : ∫ n, g n ∂poissonMeasure (a + d) = ∫ x, g (x.1 + x.2) ∂Q := by
    rw [← poissonMeasure_conv_poissonMeasure a d, Measure.conv, integral_map hk.aemeasurable
      (measurable_of_countable g).aestronglyMeasurable]
  have h2 : ∫ n, g n ∂poissonMeasure a = ∫ x, g x.1 ∂Q := by
    rw [integral_prod _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hg x.1)))]
    simp
  have hi : ∀ f : ℕ × ℕ → ℝ, (∀ x, |f x| ≤ 2 * C) → Integrable f Q := fun f hf =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (2 * C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf x))
  have hle : ∀ x : ℕ × ℕ, |g (x.1 + x.2) - g x.1| ≤
      ({0}ᶜ : Set ℕ).indicator (fun _ => 2 * C) x.2 := fun x => by
    by_cases h0 : x.2 = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by simpa using h0)]
      calc |g (x.1 + x.2) - g x.1| ≤ |g (x.1 + x.2)| + |g x.1| := abs_sub _ _
        _ ≤ 2 * C := by linarith [hg (x.1 + x.2), hg x.1]
  rw [h1, h2, ← integral_sub (hi _ fun x => (hg _).trans (by linarith))
    (hi _ fun x => (hg _).trans (by linarith))]
  have hind : ∀ n : ℕ, |({0}ᶜ : Set ℕ).indicator (fun _ => 2 * C) n| ≤ 2 * C := fun n => by
    by_cases h0 : n = 0
    · simp only [h0, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
        not_false_eq_true, Set.indicator_of_notMem, abs_zero]
      linarith
    · rw [Set.indicator_of_mem (by simpa using h0), abs_of_nonneg (by linarith)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi _ fun x => by
    rw [abs_abs]; exact (hle x).trans ((le_abs_self _).trans (hind x.2)))
    (hi _ fun x => hind x.2) hle).trans ?_)
  rw [integral_prod _ (hi _ fun x => hind x.2)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_indicator_const _ (measurableSet_singleton 0).compl, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h := poissonMeasure_ne_zero_le d
  rw [Measure.real]
  exact (ENNReal.toReal_le_coe_of_le_coe h)

/-- **Poisson averages of a bounded function are Lipschitz in the mean:**
`|∫ g dPo(a) - ∫ g dPo(b)| ≤ 2 C |a - b|` for `|g| ≤ C`. -/
theorem abs_integral_poissonMeasure_sub_le (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C)
    (a b : ℝ≥0) :
    |∫ n, g n ∂poissonMeasure a - ∫ n, g n ∂poissonMeasure b| ≤ 2 * C * |(a : ℝ) - b| := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    rw [abs_sub_comm, abs_sub_comm (a : ℝ)]
    simpa using abs_integral_poissonMeasure_add_sub_le g hg a d
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    simpa using abs_integral_poissonMeasure_add_sub_le g hg b d

end ProbabilityTheory

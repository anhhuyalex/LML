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
zero, shows `‖∫ g dPo(a) - ∫ g dPo(b)‖ ≤ 2 C |a - b|` for `‖g‖ ≤ C`. Used in the last step of the
proof of Talagrand's Lemma 6.7.12 (`E r' = α' p → α p`).

## Main declarations

* `ProbabilityTheory.norm_integral_poissonMeasure_sub_le`
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coupling `Po(a + d)` with `Po(a) + Po(d)`: if `g` is integrable for `Po(a)` and `Po(a + d)`
and `‖g (m + k) - g m‖ ≤ b k` for an integrable `b` under `Po(d)`, then
`‖∫ g dPo(a + d) - ∫ g dPo(a)‖ ≤ ∫ b dPo(d)`. -/
theorem norm_integral_poissonMeasure_add_mean_sub_le_of_bound (g : ℕ → E) {b : ℕ → ℝ}
    {a d : ℝ≥0} (hia : Integrable g (poissonMeasure a))
    (hiad : Integrable g (poissonMeasure (a + d)))
    (hb : Integrable b (poissonMeasure d))
    (hle : ∀ m k, ‖g (m + k) - g m‖ ≤ b k) :
    ‖∫ n, g n ∂poissonMeasure (a + d) - ∫ n, g n ∂poissonMeasure a‖ ≤
      ∫ k, b k ∂poissonMeasure d := by
  set Q := (poissonMeasure a).prod (poissonMeasure d)
  have hi1 : Integrable (fun x : ℕ × ℕ => g x.1) Q := hia.comp_fst _
  have hi2 : Integrable (fun x : ℕ × ℕ => g (x.1 + x.2)) Q := by
    have hconv := poissonMeasure_conv_poissonMeasure a d
    rw [Measure.conv] at hconv
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 (hconv.symm ▸ hiad)
  have h1 : ∫ n, g n ∂poissonMeasure (a + d) = ∫ x : ℕ × ℕ, g (x.1 + x.2) ∂Q := by
    rw [← poissonMeasure_conv_poissonMeasure a d, Measure.conv, integral_map (by fun_prop)
      .of_discrete]
  have h2 : ∫ n, g n ∂poissonMeasure a = ∫ x : ℕ × ℕ, g x.1 ∂Q := by
    rw [integral_fun_fst]; simp
  rw [h1, h2, ← integral_sub hi2 hi1]
  refine (norm_integral_le_of_norm_le (hb.comp_snd _)
    (ae_of_all _ fun x => hle x.1 x.2)).trans_eq ?_
  rw [integral_fun_snd, probReal_univ, one_smul]

/-- One direction: increasing the mean by `d` changes a Poisson average of `‖g‖ ≤ C` by at most
`2 C d`. -/
theorem norm_integral_poissonMeasure_add_mean_sub_le (g : ℕ → E) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C)
    (a d : ℝ≥0) :
    ‖∫ n, g n ∂poissonMeasure (a + d) - ∫ n, g n ∂poissonMeasure a‖ ≤ 2 * C * d := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg 0)
  have hi (r : ℝ≥0) : Integrable g (poissonMeasure r) :=
    .of_bound .of_discrete C (ae_of_all _ hg)
  have hb : Integrable (({0}ᶜ : Set ℕ).indicator fun _ => 2 * C) (poissonMeasure d) :=
    (integrable_const _).indicator (measurableSet_singleton 0).compl
  refine (norm_integral_poissonMeasure_add_mean_sub_le_of_bound g (hi a) (hi (a + d)) hb
    fun m k => ?_).trans ?_
  · by_cases h0 : k = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (by simpa using h0), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))
  · rw [integral_indicator_const _ (measurableSet_singleton 0).compl, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_coe_of_le_coe (poissonMeasure_ne_zero_le d))
      (by positivity)

/-- **Poisson averages of a bounded function are Lipschitz in the mean:**
`‖∫ g dPo(a) - ∫ g dPo(b)‖ ≤ 2 C |a - b|` for `‖g‖ ≤ C`. -/
theorem norm_integral_poissonMeasure_sub_le (g : ℕ → E) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C)
    (a b : ℝ≥0) :
    ‖∫ n, g n ∂poissonMeasure a - ∫ n, g n ∂poissonMeasure b‖ ≤ 2 * C * |(a : ℝ) - b| := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    rw [norm_sub_rev, abs_sub_comm (a : ℝ)]
    simpa using norm_integral_poissonMeasure_add_mean_sub_le g hg a d
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    simpa using norm_integral_poissonMeasure_add_mean_sub_le g hg b d

end ProbabilityTheory

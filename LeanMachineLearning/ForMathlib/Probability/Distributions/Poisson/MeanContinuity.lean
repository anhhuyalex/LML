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
* `ProbabilityTheory.tendsto_integral_poissonMeasure_sub_of_tendsto`: the limit form.
* `ProbabilityTheory.norm_integral_integral_poissonMeasure_sub_le`: the same for a mixture over an
  independent parameter, combined with a uniform change of the function.
-/

@[expose] public section

open MeasureTheory Filter Topology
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

/-- Poisson averages of uniformly bounded functions at means `a k → b` have the same asymptotics as
the averages at the mean `b`. -/
theorem tendsto_integral_poissonMeasure_sub_of_tendsto {κ : Type*} {l : Filter κ} {g : κ → ℕ → E}
    {C : ℝ} (hg : ∀ k n, ‖g k n‖ ≤ C) {a : κ → ℝ≥0} {b : ℝ≥0} (ha : Tendsto a l (𝓝 b)) :
    Tendsto (fun k => ∫ n, g k n ∂poissonMeasure (a k) - ∫ n, g k n ∂poissonMeasure b) l
      (𝓝 0) := by
  have h : Tendsto (fun k => 2 * C * |(a k : ℝ) - b|) l (𝓝 0) := by
    simpa using ((NNReal.tendsto_coe.2 ha).sub_const (b : ℝ)).abs.const_mul (2 * C)
  exact squeeze_zero_norm (fun k => norm_integral_poissonMeasure_sub_le _ (hg k) _ _) h

/-- **Poisson mixtures of bounded families are Lipschitz in the mean and in the family.** If
`‖g₁ ω n‖, ‖g₂ ω n‖ ≤ C` and `‖g₁ ω n - g₂ ω n‖ ≤ D` everywhere, then averaging over `n ~ Po(a)`,
respectively `Po(b)`, and then over `ω ~ P` gives values at distance at most
`D + 2 C |a - b|`. -/
theorem norm_integral_integral_poissonMeasure_sub_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g₁ g₂ : Ω → ℕ → E} (hg₁ : ∀ n, Measurable fun ω => g₁ ω n)
    (hg₂ : ∀ n, Measurable fun ω => g₂ ω n) {C D : ℝ} (hC₁ : ∀ ω n, ‖g₁ ω n‖ ≤ C)
    (hC₂ : ∀ ω n, ‖g₂ ω n‖ ≤ C) (hD : ∀ ω n, ‖g₁ ω n - g₂ ω n‖ ≤ D) (a b : ℝ≥0) :
    ‖∫ ω, ∫ n, g₁ ω n ∂poissonMeasure a ∂P - ∫ ω, ∫ n, g₂ ω n ∂poissonMeasure b ∂P‖ ≤
      D + 2 * C * |(a : ℝ) - b| := by
  have hn : ∀ (g : Ω → ℕ → E) ω, (∀ n, ‖g ω n‖ ≤ C) → ∀ a : ℝ≥0,
      Integrable (g ω) (poissonMeasure a) := fun g ω hg a =>
    .of_bound Measurable.of_discrete.aestronglyMeasurable C (ae_of_all _ hg)
  have hi : ∀ g : Ω → ℕ → E, (∀ n, Measurable fun ω => g ω n) → (∀ ω n, ‖g ω n‖ ≤ C) →
      ∀ a : ℝ≥0, Integrable (fun ω => ∫ n, g ω n ∂poissonMeasure a) P := fun g hg hC a =>
    .of_bound ((measurable_from_prod_countable_left (f := fun p : Ω × ℕ => g p.1 p.2) hg
      ).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) C
      (ae_of_all _ fun ω => (norm_integral_le_of_norm_le_const (ae_of_all _ (hC ω))).trans_eq
        (by rw [probReal_univ, mul_one]))
  rw [← integral_sub (hi g₁ hg₁ hC₁ a) (hi g₂ hg₂ hC₂ b)]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ n, g₂ ω n ∂poissonMeasure a) _).trans
    (add_le_add ?_ (norm_integral_poissonMeasure_sub_le (g₂ ω) (hC₂ ω) a b))
  rw [← integral_sub (hn g₁ ω (hC₁ ω) a) (hn g₂ ω (hC₂ ω) a)]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ (hD ω))).trans_eq
    (by rw [probReal_univ, mul_one])

end ProbabilityTheory

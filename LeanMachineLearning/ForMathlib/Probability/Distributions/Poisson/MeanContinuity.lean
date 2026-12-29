/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson averages of functions with bounded increments are Lipschitz in the mean

Coupling `Po(a + d)` with `Po(a) + Po(d)` shows `‖∫ g dPo(a) - ∫ g dPo(b)‖ ≤ C |a - b|` if
`‖g (n + 1) - g n‖ ≤ C` for all `n`; for `‖g‖ ≤ C` this gives the constant `2 C`. Used in the last
step of the proof of Talagrand's Lemma 6.7.12 (`E r' = α' p → α p`).

## Main declarations

* `lipschitzWith_of_dist_succ_le`, `lipschitzWith_of_norm_succ_sub_le`: a sequence with bounded
  increments is Lipschitz.
* `ProbabilityTheory.integrable_poissonMeasure_of_norm_succ_sub_le`: such a sequence is integrable
  for every Poisson law.
* `norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le` (namespace
  `ProbabilityTheory`): its mean is `C`-Lipschitz in the Poisson parameter.
* `ProbabilityTheory.norm_integral_poissonMeasure_sub_le`: the case of a bounded function.
* `ProbabilityTheory.tendsto_integral_poissonMeasure_sub_of_tendsto`: the limit form.
* `ProbabilityTheory.norm_integral_integral_poissonMeasure_sub_le`: the same for a mixture over an
  independent parameter, combined with a uniform change of the function.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- **Bounded steps give a Lipschitz sequence:** if consecutive terms of `f : ℕ → α` are at
distance at most `C`, then `f` is `C`-Lipschitz. -/
theorem lipschitzWith_of_dist_succ_le {α : Type*} [PseudoMetricSpace α] {f : ℕ → α} {C : ℝ≥0}
    (hf : ∀ n, dist (f n) (f (n + 1)) ≤ C) : LipschitzWith C f := by
  have h : ∀ {a b : ℕ}, a ≤ b → dist (f a) (f b) ≤ C * dist a b := fun {a b} hab => by
    have := dist_le_Ico_sum_of_dist_le (f := f) hab (d := fun _ => C) fun {k} _ _ => hf k
    rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm, Nat.cast_sub hab, ← abs_of_nonneg
      (sub_nonneg.2 (Nat.cast_le.2 hab) : (0 : ℝ) ≤ b - a), abs_sub_comm, ← Nat.dist_eq] at this
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rcases le_total a b with hab | hba
  · exact h hab
  · rw [dist_comm, dist_comm a]; exact h hba

/-- **Bounded increments give a Lipschitz sequence** in a seminormed group. -/
theorem lipschitzWith_of_norm_succ_sub_le {E : Type*} [SeminormedAddCommGroup E] {g : ℕ → E}
    {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) : LipschitzWith C g :=
  lipschitzWith_of_dist_succ_le fun n => by rw [dist_comm, dist_eq_norm]; exact hg n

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

omit [NormedSpace ℝ E] in
/-- A sequence with increments of norm at most `C` is integrable for every Poisson law: its norm
grows at most linearly. -/
theorem integrable_poissonMeasure_of_norm_succ_sub_le {g : ℕ → E} {C : ℝ≥0}
    (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (r : ℝ≥0) : Integrable g (poissonMeasure r) :=
  (lipschitzWith_of_norm_succ_sub_le hg).integrable_of_integrable_dist .of_discrete 0
    (by simpa only [Nat.dist_eq, Nat.cast_zero, sub_zero] using
      (integrable_natCast_poissonMeasure r).abs)

/-- **Poisson averages of a sequence with bounded increments are Lipschitz in the mean:**
if `‖g (n + 1) - g n‖ ≤ C` for all `n`, then
`‖∫ n, g n ∂Po(a) - ∫ n, g n ∂Po(b)‖ ≤ C * |a - b|`. -/
theorem norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le
    {g : ℕ → E} {C : ℝ≥0} (hg : ∀ n, ‖g (n + 1) - g n‖ ≤ C) (a b : ℝ≥0) :
    ‖∫ n, g n ∂poissonMeasure a - ∫ n, g n ∂poissonMeasure b‖ ≤ C * |(a : ℝ) - b| := by
  have hstep : ∀ (x d : ℝ≥0),
      ‖∫ n, g n ∂poissonMeasure (x + d) - ∫ n, g n ∂poissonMeasure x‖ ≤ C * (d : ℝ) := fun x d =>
    (norm_integral_poissonMeasure_add_mean_sub_le_of_bound g
      (integrable_poissonMeasure_of_norm_succ_sub_le hg x)
      (integrable_poissonMeasure_of_norm_succ_sub_le hg (x + d))
      ((integrable_natCast_poissonMeasure d).const_mul (C : ℝ))
      fun m k => by
        have := (lipschitzWith_of_norm_succ_sub_le hg).dist_le_mul (m + k) m
        rw [dist_eq_norm, Nat.dist_eq] at this
        simpa [Nat.cast_add] using this).trans_eq <| by
      rw [integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure]
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    rw [norm_sub_rev, abs_sub_comm (a : ℝ)]
    simpa using hstep a d
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hab
    simpa using hstep b d

/-- **Poisson averages of a bounded function are Lipschitz in the mean:**
`‖∫ g dPo(a) - ∫ g dPo(b)‖ ≤ 2 C |a - b|` for `‖g‖ ≤ C`. -/
theorem norm_integral_poissonMeasure_sub_le (g : ℕ → E) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C)
    (a b : ℝ≥0) :
    ‖∫ n, g n ∂poissonMeasure a - ∫ n, g n ∂poissonMeasure b‖ ≤ 2 * C * |(a : ℝ) - b| := by
  have hC : ((2 * C).toNNReal : ℝ) = 2 * C :=
    Real.coe_toNNReal _ (mul_nonneg zero_le_two ((norm_nonneg _).trans (hg 0)))
  have h (n : ℕ) : ‖g (n + 1) - g n‖ ≤ (2 * C).toNNReal := by
    rw [hC, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))
  simpa only [hC] using
    norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le h a b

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

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The conditional law of one Curie--Weiss spin

Krzakala--Zdeborová, Exercise 1.5, Part I (a): the heat-bath probability of the Glauber dynamics.
With the weight `exp (β / (2 N) M² + h M)` of the folder (so `h` is the product `β h` of the
notes), `M` the total spin, fix the other `N - 1` spins, whose total is `M₀`. The weight of the
spin `s = ±1` is `exp (β / (2 N) (M₀ + s)² + h (M₀ + s))`, and the probability of `s = +1` is
`(1 + tanh (β M₀ / N + h)) / 2`.

The notes print `(1 ± tanh (β (S̄ + h))) / 2` with `S̄` the magnetization of all `N` spins. The
exact argument is `β (S̄ - s / N) + h`, because the spin `s` does not interact with itself in
the field it feels; the two differ by `β s / N`.

`SpinGlasses.real_cond_spin_count_tilted` is the same probability for an arbitrary energy on the
hypercube, as a conditional probability of the Gibbs measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **Heat-bath probability of a Curie--Weiss spin** (Krzakala--Zdeborová, Exercise 1.5): if the
other spins have total `M₀`, the probability that this spin is `+1` is
`(1 + tanh (β M₀ / N + h)) / 2`. No hypothesis on `N` is needed: for `N = 0` both sides are
`(1 + tanh h) / 2`. -/
theorem curieWeiss_spin_conditional_prob (β h M₀ : ℝ) (N : ℕ) :
    Real.exp (β / (2 * N) * (M₀ + 1) ^ 2 + h * (M₀ + 1)) /
        (Real.exp (β / (2 * N) * (M₀ + 1) ^ 2 + h * (M₀ + 1)) +
          Real.exp (β / (2 * N) * (M₀ - 1) ^ 2 + h * (M₀ - 1))) =
      (1 + Real.tanh (β * (M₀ / N) + h)) / 2 := by
  have e₁ : β / (2 * N) * (M₀ + 1) ^ 2 + h * (M₀ + 1) =
      (β / (2 * N) * (M₀ ^ 2 + 1) + h * M₀) + (β * (M₀ / N) + h) := by ring
  have e₂ : β / (2 * N) * (M₀ - 1) ^ 2 + h * (M₀ - 1) =
      (β / (2 * N) * (M₀ ^ 2 + 1) + h * M₀) - (β * (M₀ / N) + h) := by ring
  rw [e₁, e₂]
  exact Real.exp_add_div_exp_add_add_exp_sub _ _

/-- **Heat-bath rule for any energy:** under the Gibbs measure with weight `exp (E σ)`,
conditionally on all spins but `i` agreeing with `σ`, the spin `i` is `+1` with probability
`(1 + tanh ((E σ⁺ - E σ⁻) / 2)) / 2`, where `σ^±` is `σ` with spin `i` set to `±1`. -/
theorem real_cond_spin_count_tilted {ι : Type*} [Finite ι] [DecidableEq ι] (E : (ι → ℤˣ) → ℝ)
    (σ : ι → ℤˣ) (i : ι) :
    ((Measure.count.tilted E)[|{τ | ∀ j, j ≠ i → τ j = σ j}]).real
        {Function.update σ i 1} =
      (1 + Real.tanh ((E (Function.update σ i 1) - E (Function.update σ i (-1))) / 2)) / 2 := by
  have hset : {τ : ι → ℤˣ | ∀ j, j ≠ i → τ j = σ j} =
      {Function.update σ i 1, Function.update σ i (-1)} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Function.eq_update_iff]
    refine ⟨fun h => ?_, ?_⟩
    · rcases Int.units_eq_one_or (τ i) with hi | hi
      exacts [Or.inl ⟨hi, h⟩, Or.inr ⟨hi, h⟩]
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
  have hne : Function.update σ i (1 : ℤˣ) ≠ Function.update σ i (-1) := fun h => by
    have := congrFun h i
    simp at this
  rw [hset]
  exact real_cond_pair_count_tilted E hne

end SpinGlasses

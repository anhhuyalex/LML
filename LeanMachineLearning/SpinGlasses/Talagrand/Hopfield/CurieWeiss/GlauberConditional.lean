/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid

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
-/

@[expose] public section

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

end SpinGlasses

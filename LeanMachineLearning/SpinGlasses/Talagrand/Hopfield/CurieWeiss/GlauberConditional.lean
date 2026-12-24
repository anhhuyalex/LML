/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh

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

`SpinGlasses.abs_mul_glauber_drift_sub_le` is the mean field drift of Exercise 1.5, Part II: one
heat-bath step, with the site chosen uniformly, changes the expected magnetization by
`(tanh (β m + h) - m) / N` up to `|β| / N²`.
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

/-- **The mean field drift of the Glauber dynamics** (Krzakala--Zdeborová, Exercise 1.5,
Part II (b)--(c)). From the configuration `σ` with total spin `M = ∑ σ i` and magnetization
`m = M / N`, one heat-bath step chooses a site `i` uniformly and sets it to `s = ±1` with
probability `(1 + s tanh (β (M - σ i) / N + h)) / 2`; the magnetization becomes `(M - σ i + s) / N`.
`N` times the expected change differs from `tanh (β m + h) - m` by at most `|β| / N`. -/
theorem abs_mul_glauber_drift_sub_le (β h : ℝ) {N : ℕ} (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    let M : ℝ := ∑ i, ((σ i : ℤ) : ℝ)
    let p : Fin N → ℝ := fun i => Real.tanh (β * ((M - ((σ i : ℤ) : ℝ)) / N) + h)
    |N * ((N : ℝ)⁻¹ * ∑ i, ((1 + p i) / 2 * ((M - ((σ i : ℤ) : ℝ) + 1) / N) +
          (1 - p i) / 2 * ((M - ((σ i : ℤ) : ℝ) - 1) / N)) - M / N) -
        (Real.tanh (β * (M / N) + h) - M / N)| ≤ |β| / N := by
  intro M p
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hstep (i : Fin N) : (1 + p i) / 2 * ((M - ((σ i : ℤ) : ℝ) + 1) / N) +
      (1 - p i) / 2 * ((M - ((σ i : ℤ) : ℝ) - 1) / N) =
      M / N + (N : ℝ)⁻¹ * (p i - ((σ i : ℤ) : ℝ)) := by
    field_simp
    ring
  have hdrift : N * ((N : ℝ)⁻¹ * ∑ i, ((1 + p i) / 2 * ((M - ((σ i : ℤ) : ℝ) + 1) / N) +
        (1 - p i) / 2 * ((M - ((σ i : ℤ) : ℝ) - 1) / N)) - M / N) =
      (N : ℝ)⁻¹ * ∑ i, p i - M / N := by
    simp only [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (N : ℝ) * ((N : ℝ)⁻¹ * (N * (M / N) + (N : ℝ)⁻¹ * (∑ i, p i - M)) - M / N) = _
    field_simp
    ring
  have hi (i : Fin N) : |p i - Real.tanh (β * (M / N) + h)| ≤ |β| / N := by
    refine (Real.abs_tanh_sub_tanh_le _ _).trans_eq ?_
    have : β * ((M - ((σ i : ℤ) : ℝ)) / N) + h - (β * (M / N) + h) =
        -(β * ((σ i : ℤ) : ℝ)) / N := by ring
    rw [this, abs_div, abs_neg, abs_mul, Nat.abs_cast]
    rcases Int.units_eq_one_or (σ i) with hs | hs <;> simp [hs]
  rw [hdrift, sub_sub_sub_cancel_right]
  have havg : (N : ℝ)⁻¹ * ∑ i, p i - Real.tanh (β * (M / N) + h) =
      (N : ℝ)⁻¹ * ∑ i, (p i - Real.tanh (β * (M / N) + h)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN']
  rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hi i)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN']

end SpinGlasses

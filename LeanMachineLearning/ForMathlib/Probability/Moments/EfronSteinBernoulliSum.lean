/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Efron-Stein for a function of a sum of independent spins

`ProbabilityTheory.variance_comp_sum_pi_bernoulli_le`: for independent `±1` spins with
`P (ω_i = 1) = p`, `Var f (a ∑ ω_i) ≤ (m + 1) p (1 - p) 𝔼 (f (a S_m + a) - f (a S_m - a))²`.
It is the Efron-Stein inequality `integral_sq_sub_integral_le_half_sum_integral_update` for the
coordinatewise resampling of the spins; the `i`-th term is computed by splitting off the `i`-th
spin (`measurePreserving_piFinSuccAbove`) and the two-point law
(`integral_sq_sub_bernoulli_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function unitInterval

namespace ProbabilityTheory

variable (p : I)

/-- **The mean squared difference of two independent Bernoulli spins.** For two independent spins
`x, c ∈ {±1}` with `P (x = 1) = p`, `𝔼 (f (a x + s) - f (a c + s))² = 2 p (1 - p) (f (s + a) -
f (s - a))²`: the difference vanishes unless the spins differ, which has probability
`2 p (1 - p)`. -/
theorem integral_sq_sub_bernoulli_eq (a s : ℝ) (f : ℝ → ℝ) :
    ∫ x, ∫ c, (f (a * (x : ℤ) + s) - f (a * (c : ℤ) + s)) ^ 2 ∂Ber((1 : ℤˣ), -1, p)
      ∂Ber((1 : ℤˣ), -1, p) =
    2 * ((p : ℝ) * (1 - p)) * (f (s + a) - f (s - a)) ^ 2 := by
  simp only [integral_bernoulliMeasure, Units.val_one, Int.cast_one, mul_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero, Units.val_neg,
    Int.reduceNeg, Int.cast_neg, mul_neg, zero_add, add_zero]
  rw [add_comm a s, show -a + s = s - a by ring]
  ring


/-- **Efron-Stein for a function of a Bernoulli sum** (Krzakala--Zdeborová, Exercise 2.1, item 4).
For independent spins `ω_1, …, ω_{m+1} ∈ {±1}` with `P (ω_i = 1) = p` and any `f : ℝ → ℝ`, the
variance of `f (a (ω_1 + … + ω_{m+1}))` is at most `(m + 1) p (1 - p)` times the mean square of the
increment `f (a S_m + a) - f (a S_m - a)` of the sum of `m` of the spins. For the Rademacher case
`p = 1/2` and `a = 1/√(m+1)` this is the book's bound `(m + 1) / 4 · 𝔼 (f (S_m/√(m+1) +
1/√(m+1)) - f (S_m/√(m+1) - 1/√(m+1)))²`. -/
theorem variance_comp_sum_pi_bernoulli_le (f : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    Var[(fun ω : Fin (m + 1) → ℤˣ => f (a * ∑ i, ((ω i : ℤ) : ℝ)));
        Measure.pi fun _ => Ber((1 : ℤˣ), -1, p)] ≤
      (m + 1) * ((p : ℝ) * (1 - p)) * ∫ τ : Fin m → ℤˣ,
        (f (a * ∑ j, ((τ j : ℤ) : ℝ) + a) - f (a * ∑ j, ((τ j : ℤ) : ℝ) - a)) ^ 2
          ∂Measure.pi fun _ => Ber((1 : ℤˣ), -1, p) := by
  set ν : Measure ℤˣ := Ber((1 : ℤˣ), -1, p) with hν
  set φ : (Fin (m + 1) → ℤˣ) → ℝ := fun ω => f (a * ∑ i, ((ω i : ℤ) : ℝ)) with hφ
  have hφm : Measurable φ := measurable_of_finite φ
  have hφL : MemLp φ 2 (Measure.pi fun _ : Fin (m + 1) => ν) := MemLp.of_discrete
  rw [variance_eq_integral hφm.aemeasurable]
  refine (integral_sq_sub_integral_le_half_sum_integral_update (fun _ => ν) hφm hφL).trans ?_
  set Pm : Measure (Fin m → ℤˣ) := Measure.pi fun _ => ν with hPm
  have hterm : ∀ i : Fin (m + 1), ∫ ω, ∫ c, (φ ω - φ (update ω i c)) ^ 2 ∂ν
      ∂Measure.pi (fun _ : Fin (m + 1) => ν) = 2 * ((p : ℝ) * (1 - p)) * ∫ τ : Fin m → ℤˣ,
        (f (a * ∑ j, ((τ j : ℤ) : ℝ) + a) - f (a * ∑ j, ((τ j : ℤ) : ℝ) - a)) ^ 2 ∂Pm := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
    have h1 := hmp.integral_comp' (g := fun q : ℤˣ × (Fin m → ℤˣ) =>
      ∫ c, (φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℤˣ) i).symm q) -
        φ (update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℤˣ) i).symm q) i c)) ^ 2
        ∂ν)
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1]
    have hins : ∀ (x : ℤˣ) (τ : Fin m → ℤˣ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℤˣ) i).symm (x, τ) =
          Fin.insertNth i x τ := fun x τ => rfl
    have hφins : ∀ (x : ℤˣ) (τ : Fin m → ℤˣ), φ (Fin.insertNth i x τ) =
        f (a * ((x : ℤ) : ℝ) + a * ∑ j, ((τ j : ℤ) : ℝ)) := by
      intro x τ
      simp [hφ, Fin.sum_univ_succAbove _ i, mul_add]
    simp only [hins, Fin.update_insertNth, hφins]
    rw [integral_prod_symm _ (Integrable.of_finite)]
    have h2 : ∀ τ : Fin m → ℤˣ, ∫ x, ∫ c, (f (a * ((x : ℤ) : ℝ) + a * ∑ j, ((τ j : ℤ) : ℝ)) -
        f (a * ((c : ℤ) : ℝ) + a * ∑ j, ((τ j : ℤ) : ℝ))) ^ 2 ∂ν ∂ν = 2 * ((p : ℝ) * (1 - p)) *
        (f (a * ∑ j, ((τ j : ℤ) : ℝ) + a) - f (a * ∑ j, ((τ j : ℤ) : ℝ) - a)) ^ 2 :=
      fun τ => integral_sq_sub_bernoulli_eq p a _ f
    simp only [h2]
    rw [integral_const_mul]
  have hsum : ∑ _i : Fin (m + 1), 2 * ((p : ℝ) * (1 - p)) * ∫ τ : Fin m → ℤˣ,
        (f (a * ∑ j, ((τ j : ℤ) : ℝ) + a) - f (a * ∑ j, ((τ j : ℤ) : ℝ) - a)) ^ 2 ∂Pm =
      (m + 1) * (2 * ((p : ℝ) * (1 - p)) * ∫ τ : Fin m → ℤˣ,
        (f (a * ∑ j, ((τ j : ℤ) : ℝ) + a) - f (a * ∑ j, ((τ j : ℤ) : ℝ) - a)) ^ 2 ∂Pm) := by
    simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, hsum]
  linarith

end ProbabilityTheory

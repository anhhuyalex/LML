/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianHarnack

/-!
# The Parisi recursion at two starting points

The value of the Parisi recursion of a function `f` without regularity can vary quickly with the
starting point. This file compares the values at two points `x` and `x + a` when the last step has a
positive variance: if the last weight is made smaller at `x`, the value at `x` is at most the value
at `x + a` plus an error of order `a²`. The bound does not depend on `f`, nor on the number of
levels. It is the Harnack inequality for a Gaussian smoothing at the last level; the earlier levels
are monotone and commute with constants.

## Main results

* `SpinGlasses.parisiRecursion_le_add_sq_of_lt_last_weight`: the comparison at two points.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {f : ℝ → ℝ}

/-- **Harnack inequality for the Parisi recursion.** Let the weights of `r + 1` levels be in
`[0, 1]`, let the last standard deviation `δ r` be nonzero, and let `ζ'` agree with `ζ` at all
levels but the last, where `0 < ζ' r < ζ r`. Let `f` and `exp f` be integrable at the end points of
the recursions from `x` and from `x + a`. Then the value at `x` for the weights `ζ'` is at most the
value at `x + a` for the weights `ζ`, plus `a² / (2 (δ r)² (ζ r - ζ' r))`. -/
theorem parisiRecursion_le_add_sq_of_lt_last_weight (hf : Measurable f) (a : ℝ) :
    ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ) {x : ℝ}, (∀ p < r + 1, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      (∀ p < r, ζ' p = ζ p) → 0 < ζ' r → ζ' r < ζ r → δ r ≠ 0 →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y))
        (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Integrable (fun y => f (x + a + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y))
        (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + a + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      parisiRecursion f (r + 1) ζ' δ x ≤ parisiRecursion f (r + 1) ζ δ (x + a) +
        a ^ 2 / (2 * δ r ^ 2 * (ζ r - ζ' r))
  | 0, ζ, ζ', δ, x, hζ, _, h0, h1, hδ, _, _, hi, he => by
    have h2 := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hi he).2 0 rfl
    simp only [parisiRecursion_zero] at h2
    simp only [parisiRecursion_succ, parisiRecursion_zero]
    exact logMeanExp_comp_add_mul_gaussianReal_le h0 h1 hδ x a
      (integrable_exp_mul_of_integrable_exp h2.2 (hζ 0 Nat.one_pos))
  | r + 1, ζ, ζ', δ, x, hζ, hp, h0, h1, hδ, hi, he, hi', he' => by
    have hζ' : ∀ p < r + 1 + 1, ζ' p ∈ Set.Icc (0 : ℝ) 1 := fun p h => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact hp p h ▸ hζ p (h.trans (Nat.lt_succ_self _))
      · exact ⟨h0.le, h1.le.trans (hζ _ h).2⟩
    obtain ⟨h2, h3⟩ := (parisiRecursion_mem_Icc_of_integrable hf δ hζ' hi he).2 _ rfl
    obtain ⟨h4, h5⟩ := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hi' he').2 _ rfl
    have hsq := sq_sqrt_sum_range_succ (r + 1) δ
    have h6 := hζ 0 (Nat.succ_pos _)
    have h7 := integrable_exp_mul_of_integrable_exp h5 h6
    rw [parisiRecursion_succ, parisiRecursion_succ, hp 0 (Nat.succ_pos _),
      ← logMeanExp_add_const (fun _ => h4) h7]
    refine logMeanExp_le_logMeanExp (fun _ => h2) (integrable_exp_mul_of_integrable_exp h3 h6)
      (fun _ => h4.add (integrable_const _))
      (by simpa only [mul_add, Real.exp_add] using h7.mul_const _) ?_
    filter_upwards [
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq hi).1.prod_right_ae,
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq he).1.prod_right_ae,
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq hi').1.prod_right_ae,
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq he').1.prod_right_ae]
      with y k1 k2 k3 k4
    simp only [add_right_comm x a] at k3 k4 ⊢
    exact parisiRecursion_le_add_sq_of_lt_last_weight hf a (fun p => δ (p + 1))
      (fun p h => hζ _ (Nat.succ_lt_succ h)) (fun p h => hp _ (Nat.succ_lt_succ h)) h0 h1 hδ
      k1 k2 k3 k4

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Product

/-!
# The convex distance and the size of the largest configuration

Let `N x` be the largest number of coordinates of `x` with a hereditary property, for example the
length of the longest increasing subsequence. A largest configuration of `x`, with equal weights,
shows that `N x ≤ a + √(N x) d(x, {N ≤ a})` for Talagrand's convex distance `d`. So the convex
distance inequality bounds the product of the probabilities of two levels of `N`.

## Main results

* `ProbabilityTheory.measureReal_le_mul_measureReal_add_le_of_isGreatest`: two levels of `N`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 7.15.
* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ.
  Math. IHES 81 (1995), Theorem 7.1.3.
-/

open Finset MeasureTheory

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
  {Q : Finset ι → Set (∀ i, α i)} {N : (∀ i, α i) → ℕ}

/-- **Two levels of the size of the largest configuration**, by Talagrand's convex distance
inequality: `P (N ≤ a) P (N ≥ a + t) ≤ exp (-t² / (4 (a + t)))`. With `a` a median this bounds the
upper tail, and with `a + t` a median it bounds the lower tail. -/
theorem measureReal_le_mul_measureReal_add_le_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) s)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) {a t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (N x : ℝ) ≤ a} * (Measure.pi P).real {x | a + t ≤ N x} ≤
      Real.exp (-t ^ 2 / (4 * (a + t))) := by
  classical
  rcases ht.eq_or_lt with rfl | ht0
  · simpa using (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans
      (measureReal_le_one (μ := Measure.pi P) (s := {x | a ≤ (N x : ℝ)}))
  rcases lt_or_ge a 0 with ha | ha
  · have h0 : {x | (N x : ℝ) ≤ a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ (ha.trans_le (Nat.cast_nonneg _)).not_ge hx
    simpa [h0] using (Real.exp_pos _).le
  have hat : 0 < a + t := by positivity
  choose s hs hsN using exists_card_eq_and_forall_le_of_isGreatest hQ hQd hN
  have hNm := measurable_of_isGreatest hQm hN
  have h := ConvexDistance.measureReal_mul_measureReal_le P
    (A := {x | (N x : ℝ) ≤ a}) (B := {x | a + t ≤ N x})
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (c := fun x i ↦ if i ∈ s x then (√(N x))⁻¹ else 0) (s := t / √(a + t)) (v := 1)
    (by positivity) one_pos (fun x hx ↦ ?_) fun x hx y hy ↦ ?_
  · have h1 : -(t / √(a + t)) ^ 2 / (4 * 1) = -t ^ 2 / (4 * (a + t)) := by
      rw [div_pow, Real.sq_sqrt hat.le]
      field
    rwa [h1] at h
  · have h0 : (0 : ℝ) < N x := hat.trans_le hx
    simp only [ite_pow, inv_pow, Real.sq_sqrt h0.le, zero_pow two_ne_zero, sum_ite_mem,
      univ_inter, sum_const, hs, nsmul_eq_mul, mul_inv_cancel₀ h0.ne', le_refl]
  · simp only [Set.mem_ofPred_eq] at hx hy
    have h0 : (0 : ℝ) < N x := hat.trans_le hx
    have h1 : (N x : ℝ) ≤ N y + #{i ∈ s x | x i ≠ y i} := by
      exact_mod_cast hsN x y {i ∈ s x | x i ≠ y i} fun i hi hi' ↦ by simpa [hi] using hi'
    have h2 : ∑ i with x i ≠ y i, (if i ∈ s x then (√(N x))⁻¹ else 0) =
        #{i ∈ s x | x i ≠ y i} * (√(N x))⁻¹ := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext i
      simp [and_comm]
    rw [h2, ← div_eq_mul_inv]
    refine le_trans ?_ (div_le_div_of_nonneg_right (show (N x : ℝ) - a ≤ _ by linarith)
      (Real.sqrt_nonneg _))
    have h3 : √(a + t) ≤ √(N x) := Real.sqrt_le_sqrt hx
    have h4 : 0 < √(a + t) := Real.sqrt_pos.2 hat
    rw [div_le_div_iff₀ h4 (h4.trans_le h3)]
    have h5 := Real.sq_sqrt hat.le
    have h6 := Real.sq_sqrt h0.le
    have h7 : 0 ≤ (√(N x) - √(a + t)) * (√(N x) * √(a + t) + a) :=
      mul_nonneg (sub_nonneg.2 h3) (by positivity)
    have h8 : ((N x : ℝ) - a) * √(a + t) - t * √(N x) =
        (√(N x) - √(a + t)) * (√(N x) * √(a + t) + a) := by
      linear_combination √(N x) * h5 - √(a + t) * h6
    linarith

end ProbabilityTheory

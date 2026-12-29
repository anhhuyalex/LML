/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.WeightedChebyshev
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The recursion of a step path and of its mean

This file compares the value of the recursion at a step path `q` with its value at the constant path
`c = ∫ q`. If `L` bounds the second derivatives of all functions of the recursion, then
`V(q) ≥ V(c) - (L² / 4) ∫ (q - c)²`. The proof integrates the first variation along the segment from
`c` to `q`. The first variation is a sum over the intervals of the path, and Chebyshev's sum
inequality bounds it by the increments of the second moments of the derivative.

## Main results

* `SpinGlasses.IsStepPath.integral_comp_eq_sum`, `SpinGlasses.IsStepPath.integral_sub_sq`: the
  integrals of functions of a step path, and its variance.
* `SpinGlasses.stepPathDerivSecondMoment_succ_sub_le`: the second moments of the derivative increase
  at most `L²` times as fast as the path.
* `SpinGlasses.stepPathRecursion_integral_sub_le`: the comparison of a path and its mean.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L T : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The sum of the lengths of the intervals of a step path is `1`. -/
theorem IsStepPath.sum_weight_sub (h : IsStepPath k ζ q) :
    ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) = 1 := by
  rw [Finset.sum_range_sub, h.weight_zero, h.weight_last, sub_zero]

/-- **The integral of a function of a step path** is the sum over the intervals. -/
theorem IsStepPath.integral_comp_eq_sum (h : IsStepPath k ζ q) (g : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, g (stepPath k ζ q u) =
      ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * g (q (p + 1)) := by
  have e := h.integral_eq_sum (g := fun u => g (stepPath k ζ q u)) (c := fun p => g (q (p + 1)))
    (fun i hi u hu => by rw [h.stepPath_of_mem_Ico hi hu]) k.zero_le
  rwa [h.weight_zero, Nat.Ico_zero_eq_range] at e

/-- The mean of a step path is between `0` and its last value. -/
theorem IsStepPath.integral_mem_Icc (h : IsStepPath k ζ q) :
    ∫ u in (0 : ℝ)..1, stepPath k ζ q u ∈ Icc 0 (q k) := by
  rw [h.integral_comp_eq_sum fun x => x]
  refine ⟨Finset.sum_nonneg fun p hp => mul_nonneg (h.weight_sub_nonneg (Finset.mem_range.1 hp))
    (h.value_nonneg (Finset.mem_range.1 hp)), ?_⟩
  calc _ ≤ ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * q k :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (h.value_le_last (Finset.mem_range.1 hp)) (h.weight_sub_nonneg (Finset.mem_range.1 hp))
    _ = q k := by rw [← Finset.sum_mul, h.sum_weight_sub, one_mul]

/-- The integral of a quadratic polynomial of a step path. -/
theorem IsStepPath.integral_quadratic (h : IsStepPath k ζ q) (a b d : ℝ) :
    ∫ u in (0 : ℝ)..1, (a * stepPath k ζ q u ^ 2 + b * stepPath k ζ q u + d) =
      a * (∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2) + b * (∫ u in (0 : ℝ)..1, stepPath k ζ q u) +
        d := by
  rw [h.integral_comp_eq_sum fun x => a * x ^ 2 + b * x + d, h.integral_comp_eq_sum fun x => x ^ 2,
    h.integral_comp_eq_sum fun x => x]
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← mul_one d, ← h.sum_weight_sub, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The variance of a step path** is the second moment minus the square of the mean. -/
theorem IsStepPath.integral_sub_sq (h : IsStepPath k ζ q) {c : ℝ}
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 =
      (∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2) - c ^ 2 := by
  have e := h.integral_quadratic 1 (-(2 * c)) (c ^ 2)
  rw [← hc] at e
  refine (intervalIntegral.integral_congr fun u _ => ?_).trans (e.trans (by ring))
  ring

/-- The second moment of the distance to a constant `d` is the variance plus the square of the
distance of the mean to `d`. -/
theorem IsStepPath.integral_sub_sq_eq_add (h : IsStepPath k ζ q) {c : ℝ}
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (d : ℝ) :
    ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - d) ^ 2 =
      (∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2) + (c - d) ^ 2 := by
  have h1 := h.integral_quadratic 1 (-(2 * d)) (d ^ 2)
  rw [← hc] at h1
  have h2 : ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - d) ^ 2 = _ :=
    (intervalIntegral.integral_congr fun u _ => by ring).trans h1
  rw [h.integral_sub_sq hc, h2]
  ring

/-- The variance is the least second moment of the distance to a constant. -/
theorem IsStepPath.integral_sub_sq_le (h : IsStepPath k ζ q) {c : ℝ}
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (d : ℝ) :
    ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤
      ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - d) ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (h.integral_sub_sq_eq_add hc d).symm

/-- **A shift of the values of a step path** by a constant. The initial value stays `0`. -/
theorem IsStepPath.add_const (h : IsStepPath k ζ q) {a : ℝ} (ha : 0 ≤ a) :
    IsStepPath k ζ fun p => if p = 0 then 0 else q p + a where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := ite_eq_left rfl
  monotoneOn_value := fun x hx y hy hxy => by
    dsimp only
    split_ifs with h1 h2 h2
    exacts [le_rfl, add_nonneg (h.value_nonneg hy) ha, absurd (Nat.le_zero.1 (h2 ▸ hxy)) h1,
      add_le_add_left (h.monotoneOn_value hx hy hxy) _]

/-- The shifted step path as a function on `[0, 1]`. -/
theorem IsStepPath.stepPath_add_const (h : IsStepPath k ζ q) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    stepPath k ζ (fun p => if p = 0 then 0 else q p + a) u = stepPath k ζ q u + a := by
  have e (p : ℕ) : (if ζ p ≤ u then (if p + 1 = 0 then 0 else q (p + 1) + a) -
      (if p = 0 then 0 else q p + a) else 0) =
        (if ζ p ≤ u then q (p + 1) - q p else 0) + if p = 0 then a else 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [h.weight_zero, hu, h.value_zero]
    · simp [hp]
  rw [stepPath_def, stepPath_def, Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_range.2 h.one_le)]

/-- The image of a step path under a function `H` that is nondecreasing on the range of the path,
with `0 ≤ H 0`, is a step path. -/
theorem IsStepPath.comp_monotoneOn (h : IsStepPath k ζ q) {H : ℝ → ℝ}
    (hH : MonotoneOn H (Icc 0 (q k))) (h0 : 0 ≤ H 0) :
    IsStepPath k ζ fun p => if p = 0 then 0 else H (q p) where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := ite_eq_left rfl
  monotoneOn_value := fun a ha b hb hab => by
    have hm {p : ℕ} (hp : p ∈ Iic k) : q p ∈ Icc 0 (q k) :=
      ⟨h.value_nonneg hp, h.value_le_last hp⟩
    dsimp only
    split_ifs with h1 h2 h2
    exacts [le_rfl, h0.trans (hH ⟨le_rfl, h.value_nonneg le_rfl⟩ (hm hb) (h.value_nonneg hb)),
      absurd (Nat.le_zero.1 (h2 ▸ hab)) h1, hH (hm ha) (hm hb) (h.monotoneOn_value ha hb hab)]

/-- The constant path with the partition of another step path. -/
theorem IsStepPath.const (h : IsStepPath k ζ q) {c : ℝ} (hc : 0 ≤ c) :
    IsStepPath k ζ fun p => if p = 0 then 0 else c where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := ite_eq_left rfl
  monotoneOn_value := fun a _ b _ hab => by
    dsimp only
    split_ifs with h1 h2 h2
    exacts [le_rfl, hc, absurd (Nat.le_zero.1 (h2 ▸ hab)) h1, le_rfl]

/-- The constant path with any partition is the constant path with one interval. -/
theorem IsStepPath.stepPath_const_ae_eq (h : IsStepPath k ζ q) (c : ℝ) :
    stepPath k ζ (fun p => if p = 0 then 0 else c) =ᵐ[volume.restrict (Ioo 0 1)]
      stepPath 1 (fun p => p) fun p => if p = 0 then 0 else c := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [stepPath_const c hu.1.le, stepPath_def, Finset.sum_eq_single 0 (fun p _ hp => by simp [hp])
    fun h0 => absurd (Finset.mem_range.2 h.one_le) h0]
  simp [h.weight_zero, hu.1.le]

/-- **The second moments of the derivative increase at most as fast as the path:** if `L` bounds the
second derivative of every function of the recursion of `f` with weights in `[0, 1]` and a total
variance of at most `T`, then `Φ (p + 1) - Φ p ≤ L² (q (p + 1) - q p)`. -/
theorem stepPathDerivSecondMoment_succ_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ T → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) {p : ℕ} (hp : p < k) :
    stepPathDerivSecondMoment f T k ζ q (p + 1) - stepPathDerivSecondMoment f T k ζ q p ≤
      L ^ 2 * (q (p + 1) - q p) := by
  refine (parisiDerivSecondMoment_succ_sub_le hf hD hf' hD₂ hL (Nat.lt_succ_of_lt hp)
    h.weight_mem_Icc ((Finset.sum_congr rfl fun p hp => Real.sq_sqrt (h.increment_nonneg hT
      (Finset.mem_range.1 hp))).trans h.sum_increment).le 0).trans_eq ?_
  rw [Real.sq_sqrt (h.increment_nonneg hT (Nat.lt_succ_of_lt hp)),
    Function.update_of_ne (by omega), mul_comm]

/-- **The first variation in the direction from the mean to the path.** If `0 ≤ a` and the numbers
`Φ p` increase at most by `K a (x (p + 1) - x p)`, then the first variation is at most
`K a` times the variance of the path. -/
private theorem sum_mul_sub_mul_le {x Φ : ℕ → ℝ} {c B : ℝ} (h : IsStepPath k ζ x)
    (hc : c = ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * x (p + 1))
    (hΦ : ∀ p < k, Φ (p + 1) - Φ p ≤ B * (x (p + 1) - x p)) :
    ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) * Φ (p + 1) ≤
      B * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) ^ 2 := by
  have hm : MonotoneOn (fun p => B * x p - Φ p) (Iic k) :=
    monotoneOn_of_le_add_one ordConnected_Iic fun p _ _ hp => by
      linarith [hΦ p (Nat.lt_of_succ_le hp)]
  have h1 : MonovaryOn (fun p => x (p + 1) - c) (fun p => B * x (p + 1) - Φ (p + 1))
      (Finset.range k : Set ℕ) := by
    have hr {a : ℕ} (ha : a ∈ (Finset.range k : Set ℕ)) : a + 1 ∈ Iic k :=
      Finset.mem_range.1 (Finset.mem_coe.1 ha)
    exact MonotoneOn.monovaryOn (fun a ha b hb hab => sub_le_sub_right (h.monotoneOn_value (hr ha)
      (hr hb) (Nat.succ_le_succ hab)) c) fun a ha b hb hab => hm (hr ha) (hr hb)
        (Nat.succ_le_succ hab)
  have h2 := h1.sum_mul_mul_sum_mul_le fun p hp => h.weight_sub_nonneg (Finset.mem_range.1 hp)
  have h3 : ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_weight_sub, ← hc, one_mul,
      sub_self]
  rw [h3, zero_mul, h.sum_weight_sub, one_mul] at h2
  have h4 : ∑ p ∈ Finset.range k,
      (ζ (p + 1) - ζ p) * ((x (p + 1) - c) * (B * x (p + 1) - Φ (p + 1))) =
      B * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) ^ 2 +
        B * c * ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) -
        ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (x (p + 1) - c) * Φ (p + 1) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h4, h3, mul_zero, add_zero] at h2
  exact sub_nonneg.1 h2

/-- **The recursion of a step path and of its mean.** Let `L` bound the second derivative of every
function of the recursion that starts from `f` and has weights in `[0, 1]` and a total variance of
at most `T`. Then the value of the recursion at a step path is at least its value at the constant
path with the same mean, minus `L² / 4` times the variance of the path. -/
theorem stepPathRecursion_integral_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ T → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) {c : ℝ} (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else c) -
        L ^ 2 / 4 * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤
      stepPathRecursion f T k ζ q := by
  have hcm : c ∈ Icc 0 (q k) := hc ▸ h.integral_mem_Icc
  have hlip := hf.lipschitzWith_of_abs_deriv_le hD
  have h0 := h.const hcm.1
  have hT0 : (if k = 0 then 0 else c) ≤ T := by
    rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 h.one_le)]; exact hcm.2.trans hT
  rw [stepPathRecursion_eq_of_ae_eq hf.continuous.measurable hlip.isBigO_one_add_abs
    (isStepPath_const hcm.1) h0 (hcm.2.trans hT) hT0 (h.stepPath_const_ae_eq c).symm,
    h.integral_comp_eq_sum fun x => (x - c) ^ 2]
  set V := ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (q (p + 1) - c) ^ 2 with hV
  have hder := fun a (ha : a ∈ Icc (0 : ℝ) 1) =>
    (hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ h0 h hT0 hT ha).fun_add
      (((hasDerivWithinAt_id a _).pow 2).const_mul (L ^ 2 * V / 4))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun a ha => (hder a ha).continuousWithinAt)
    (fun a ha => (hder a (interior_subset ha)).mono interior_subset) (fun a ha => ?_)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  · simp only [zero_mul, add_zero, one_mul, add_sub_cancel, id, Pi.pow_apply] at hm
    linarith
  · rw [interior_Icc] at ha
    have hs := h0.segment h (Ioo_subset_Icc_self ha)
    have hsT : (if k = 0 then 0 else c) + a * (q k - if k = 0 then 0 else c) ≤ T := by
      linarith [mul_le_mul_of_nonneg_left hT ha.1.le,
        mul_le_mul_of_nonneg_left hT0 (sub_nonneg.2 ha.2.le)]
    have h1 := sum_mul_sub_mul_le (c := c) (B := L ^ 2) hs (by
        rw [h.integral_comp_eq_sum fun x => x] at hc
        have e (p : ℕ) : (ζ (p + 1) - ζ p) * (c + a * (q (p + 1) - c)) =
          (ζ (p + 1) - ζ p) * ((1 - a) * c) + a * ((ζ (p + 1) - ζ p) * q (p + 1)) := by ring
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, e,
          Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h.sum_weight_sub, ← hc]
        ring) fun p hp =>
      stepPathDerivSecondMoment_succ_sub_le hf hD hf' hD₂ hL hs hsT hp
    have e1 (x y : ℝ) : x * (a * y) ^ 2 = a ^ 2 * (x * y ^ 2) := by ring
    have e2 (x y z : ℝ) : x * (a * y) * z = a * (x * y * z) := by ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel_left, e1, e2,
      ← Finset.mul_sum, ← hV] at h1 ⊢
    have h2 := le_of_mul_le_mul_left (h1.trans_eq
      (show L ^ 2 * (a ^ 2 * V) = a * (L ^ 2 * a * V) by ring)) ha.1
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    linarith

end SpinGlasses

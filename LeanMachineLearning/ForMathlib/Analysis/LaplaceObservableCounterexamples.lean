/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Why the observable in the Laplace method must be integrable and continuous

For the weight `exp (-n x²)` on `[-1, 1]`, which concentrates at `0`, the ratio
`∫ g exp (-n x²) / ∫ exp (-n x²)` does not tend to `g 0` for a general `g`.

## Main results

* `intervalIntegral.integral_indicator_Ioi_of_even`: a jump at the centre of an even weight
  averages to one half.
* `Real.not_intervalIntegrable_inv_add_one_mul_exp_neg_mul_sq`: a non-integrable observable.

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Theorem 2, (1.13).
-/

@[expose] public section

open MeasureTheory Set

/-- The integral of an even function over `(0, a]` is half its integral over `[-a, a]`: the
indicator of the positive half-line has `w`-average `1 / 2` for every even weight `w`. -/
theorem intervalIntegral.integral_indicator_Ioi_of_even {w : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ x, w (-x) = w x) (hi : IntervalIntegrable w volume (-a) a) :
    ∫ x in (-a)..a, (Ioi 0).indicator w x = (∫ x in (-a)..a, w x) / 2 := by
  have h0 : (0 : ℝ) ∈ uIcc (-a) a := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, ha⟩
  have hl : IntervalIntegrable w volume (-a) 0 :=
    hi.mono_set (uIcc_subset_uIcc_left h0)
  have hr : IntervalIntegrable w volume 0 a :=
    hi.mono_set (uIcc_subset_uIcc_right h0)
  have hsym : ∫ x in (-a)..0, w x = ∫ x in (0)..a, w x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) w
    simp only [hw, neg_zero] at h
    exact h.symm
  have hind : ∫ x in (-a)..a, (Ioi 0).indicator w x = ∫ x in (0)..a, w x := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le ha,
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right (by linarith)]
  rw [hind, ← intervalIntegral.integral_add_adjacent_intervals hl hr, hsym]
  ring

/-- `x ↦ exp (-c x²) / (x + 1)` is not integrable on `[-1, 1]`, although it is continuous at `0`. -/
theorem Real.not_intervalIntegrable_inv_add_one_mul_exp_neg_mul_sq (c : ℝ) :
    ¬IntervalIntegrable (fun x : ℝ => (x + 1)⁻¹ * Real.exp (-c * x ^ 2)) volume (-1) 1 := by
  intro h
  have h' := h.mul_continuousOn (g := fun x : ℝ => Real.exp (c * x ^ 2))
    (by exact (Continuous.continuousOn (by fun_prop)))
  have e : (fun x : ℝ => (x + 1)⁻¹ * Real.exp (-c * x ^ 2) * Real.exp (c * x ^ 2)) =
      fun x => (x - -1)⁻¹ := by
    funext x
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, sub_neg_eq_add]
  rw [e, intervalIntegrable_sub_inv_iff] at h'
  norm_num at h'

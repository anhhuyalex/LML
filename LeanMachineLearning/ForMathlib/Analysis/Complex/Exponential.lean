/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bounds on the real exponential

## Main statements

* `Real.exp_le_one_add_add_of_abs_le_one`: for `|x| ≤ 1`, `exp x ≤ 1 + x + 3 / 4 * x ^ 2`.
* `Real.exp_neg_le_one_sub_div_two`: for `x ∈ [0, 1]`, `exp (-x) ≤ 1 - x / 2`.
* `Real.exp_le_one_add_add_sq_div_two_mul_exp_abs`: `exp u ≤ 1 + u + u² / 2 * exp |u|`.
-/

@[expose] public section

namespace Real

/-- The tangent to the exponential at `u` bounds the difference from the exponential
at any real `v`. -/
theorem exp_sub_exp_le_exp_mul_sub (u v : ℝ) :
    Real.exp u - Real.exp v ≤ Real.exp u * (u - v) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (Real.exp_nonneg u)
  rw [← Real.exp_add, show u + (v - u) = v by ring] at h
  linarith only [h, show Real.exp u * (v - u + 1) =
    Real.exp u - Real.exp u * (u - v) by ring]

/-- Second-order bound on the exponential on `[-1, 1]`, from `Real.exp_bound`. -/
lemma exp_le_one_add_add_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    exp x ≤ 1 + x + 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) two_pos
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.1 h).2]

/-- `exp (-x) ≤ 1 - x + x ^ 2 / 2` for `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (-1 + t + Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add h1 |>.sub h2).congr_deriv
      (by ring)
  have hmono : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at h0
  linarith

/-- `exp (-x) ≤ 1 - x / 2` for `x ∈ [0, 1]`. -/
theorem exp_neg_le_one_sub_div_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 :=
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + x)
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- A second-order Taylor bound with an exponential remainder:
`exp u ≤ 1 + u + u² / 2 * exp |u|`. -/
theorem exp_le_one_add_add_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · -- `h u = u² / 2 - 1 + exp (-u) * (1 + u)` is nondecreasing on `[0, ∞)`
    have hd : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x))
        (x - x * Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h3 := h2.mul ((hasDerivAt_id x).const_add 1)
      refine ((h1.sub_const 1).add h3).congr_deriv ?_
      simp
      ring
    have hmono : MonotoneOn (fun x => x ^ 2 / 2 - 1 + Real.exp (-x) * (1 + x)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Set.mem_Ioi.1 hx])
      nlinarith [Set.mem_Ioi.1 hx]
    have h0 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
      neg_zero, Real.exp_zero, add_zero, mul_one] at h0
    rw [abs_of_nonneg hu]
    have := mul_le_mul_of_nonneg_left h0 (Real.exp_pos u).le
    have e1 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · -- for `u ≤ 0`, `exp u ≤ 1 + u + u² / 2`
    have hd : ∀ x : ℝ, HasDerivAt (fun x => 1 + x + x ^ 2 / 2 - Real.exp x)
        (1 + x - Real.exp x) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact ((((hasDerivAt_id x).const_add 1).add h1).sub (Real.hasDerivAt_exp x)).congr_deriv
        (by simp)
    have hanti : AntitoneOn (fun x => 1 + x + x ^ 2 / 2 - Real.exp x) (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
      rw [(hd x).deriv]
      linarith [Real.add_one_le_exp x]
    have h0 := hanti (Set.mem_Iic.2 hu) (Set.mem_Iic.2 le_rfl) hu
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero] at h0
    have h1 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [sq_nonneg u]

end Real

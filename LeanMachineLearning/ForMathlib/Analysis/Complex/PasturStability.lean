/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Ward
public import TauCeti.Probability.Distributions.Semicircle.Pastur

/-!
# Stability of the Pastur equation

The Pastur equation `m = m_ν(z + t m)`, with `m_ν` the resolvent transform of `ν`, has one
solution `p` in the upper half-plane for `Im z > 0` (Tau Ceti). Here an approximate solution is
close to it: if `Im s ≥ 0` and `‖s‖ ≤ ν(ℝ) / Im z`, then `‖s - p‖ ≤ C ‖s - m_ν(z + t s)‖`, where
`C` depends on `ν`, `t`, `z` and `p` only.

The argument is the standard one for this equation: the difference of the two resolvent transforms
is `t (s - p)` times the integral of a product of resolvents, which the Cauchy–Schwarz inequality
bounds by two factors, one of them less than `1` at the solution. No source states the bound in this
form.

## Main results

* `TauCeti.Probability.IsPasturSolution.norm_sub_le`.
-/

public section

open MeasureTheory Complex
open scoped NNReal

namespace TauCeti.Probability.IsPasturSolution

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ≥0} {z p s : ℂ}

/-- The squared norm of the resolvent is integrable away from the real axis. -/
private theorem memLp_resolvent {w : ℂ} (hw : 0 < w.im) :
    MemLp (fun x : ℝ => resolvent w x) 2 ν := by
  simp_rw [Complex.resolvent_real_eq_inv]
  refine MemLp.of_bound (by fun_prop) w.im⁻¹ (.of_forall fun x => ?_)
  rw [norm_inv]
  refine inv_anti₀ hw (le_trans ?_ (abs_im_le_norm _))
  rw [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hw]

/-- **Cauchy–Schwarz for the difference of two resolvent transforms.** -/
private theorem norm_resolventTransform_sub_le {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) :
    ‖resolventTransform ν v - resolventTransform ν w‖ ≤
      ‖v - w‖ * (√(∫ x, ‖resolvent v x‖ ^ 2 ∂ν) * √(∫ x, ‖resolvent w x‖ ^ 2 ∂ν)) := by
  rw [resolventTransform_sub_resolventTransform hv.ne' hw.ne', norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  simp_rw [norm_mul]
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := fun x : ℝ => resolvent v x)
    (g := fun x : ℝ => resolvent w x) Real.HolderConjugate.two_two
    (by simpa using memLp_resolvent hv) (by simpa using memLp_resolvent hw)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

omit [IsFiniteMeasure ν] in
/-- The imaginary part of `z + t m`. -/
private theorem im_add_ofReal_mul (z m : ℂ) (t : ℝ≥0) : (z + t * m).im = z.im + t * m.im := by
  simp

/-- The factor of the Cauchy–Schwarz bound at an approximate solution `s` is at most
`1 + t e / Im z`, where `e` is the defect of `s`. -/
private theorem sq_factor_le (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν ≤
      1 + t * ‖s - resolventTransform ν (z + t * s)‖ / z.im := by
  set e := ‖s - resolventTransform ν (z + t * s)‖ with he
  have hws : 0 < (z + t * s).im := by rw [im_add_ofReal_mul]; positivity
  set a : ℝ := t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν with ha
  have hw := im_resolventTransform_eq_mul_integral_sq_norm_resolvent ν (z + t * s)
  have hF : (resolventTransform ν (z + t * s)).im ≤ s.im + e := by
    have h1 := (le_abs_self _).trans (abs_im_le_norm (resolventTransform ν (z + t * s) - s))
    rw [sub_im, norm_sub_rev] at h1
    linarith
  have h2 : a * (z.im + t * s.im) ≤ z.im + t * s.im + t * e := by
    have h3 := mul_le_mul_of_nonneg_left hF t.coe_nonneg
    rw [hw, im_add_ofReal_mul] at h3
    rw [ha]
    nlinarith
  have h4 : t * e ≤ t * e / z.im * (z.im + t * s.im) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine le_of_mul_le_mul_right (h2.trans ?_) (im_add_ofReal_mul z s t ▸ hws)
  rw [add_mul, one_mul]
  linarith

/-- **Stability of the Pastur equation.** Let `p` be the solution and `s` a point of the closed
upper half-plane with `‖s‖ ≤ ν(ℝ) / Im z`. Then `‖s - p‖` is at most a constant, which depends on
`ν`, `t`, `z`, `p`, times the defect `‖s - m_ν(z + t s)‖`. -/
theorem norm_sub_le (h : IsPasturSolution ν t z p) (hz : 0 < z.im) (hs : 0 ≤ s.im)
    (hsn : ‖s‖ ≤ ν.real Set.univ / z.im) :
    ‖s - p‖ ≤ (1 + √(t * ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν) *
          (t * ν.real Set.univ / z.im ^ 2)) /
        (1 - √(t * ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν)) *
      ‖s - resolventTransform ν (z + t * s)‖ := by
  set c : ℝ := t * ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν with hc
  set e := ‖s - resolventTransform ν (z + t * s)‖ with he
  set M := ν.real Set.univ
  have hws : 0 < (z + t * s).im := by rw [im_add_ofReal_mul]; positivity
  have hwp : 0 < (z + t * p).im := by
    rw [im_add_ofReal_mul]; have := h.im_pos; positivity
  have hc1 : √c < 1 :=
    (Real.sqrt_lt' one_pos).2 (by simpa using h.mul_integral_sq_norm_resolvent_lt_one hz)
  set a : ℝ := t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν with ha
  have ha1 : a ≤ 1 + t * e / z.im := sq_factor_le hz hs
  have hsa : √a ≤ 1 + t * e / z.im / 2 := by
    refine (Real.sqrt_le_sqrt ha1).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [sq_nonneg (t * e / z.im / 2)]
  have hdiff : ‖s - p‖ ≤ e + √a * √c * ‖s - p‖ := by
    have h1 := norm_resolventTransform_sub_le (ν := ν) hws hwp
    rw [← h.eq_resolventTransform, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg t.coe_nonneg] at h1
    have h2 : √a * √c = t * (√(∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν) *
        √(∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν)) := by
      rw [ha, hc, Real.sqrt_mul t.coe_nonneg, Real.sqrt_mul t.coe_nonneg,
        mul_mul_mul_comm, Real.mul_self_sqrt t.coe_nonneg]
    refine (norm_sub_le_norm_sub_add_norm_sub s (resolventTransform ν (z + t * s)) p).trans
      (add_le_add le_rfl (h1.trans_eq ?_))
    rw [h2]
    ring
  have hB : ‖s - p‖ ≤ 2 * (M / z.im) :=
    (_root_.norm_sub_le _ _).trans (by linarith [h.norm_le hz])
  have key : (1 - √c) * ‖s - p‖ ≤ (1 + √c * (t * M / z.im ^ 2)) * e := by
    have h1 : √a * √c * ‖s - p‖ ≤ √c * ‖s - p‖ + t * e / z.im / 2 * √c * (2 * (M / z.im)) := by
      have h2 := mul_le_mul_of_nonneg_right hsa (mul_nonneg (Real.sqrt_nonneg c)
        (norm_nonneg (s - p)))
      have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ t * e / z.im / 2 * √c by positivity)
      linear_combination h2 + h3
    have h4 : t * e / z.im / 2 * √c * (2 * (M / z.im)) = √c * (t * M / z.im ^ 2) * e := by
      field_simp
    linear_combination hdiff + h1 + h4.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hc1), mul_comm]
  exact key

end TauCeti.Probability.IsPasturSolution

end

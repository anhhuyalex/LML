/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The principal square root `z ^ (1/2)` up to the cut

The principal branch `z ↦ z ^ (2⁻¹ : ℂ)` is continuous off `(-∞, 0]`; from the closed upper half
plane it is continuous everywhere, the argument tending to `π` at points of the negative real axis.
On the real line it is the real square root of a nonnegative number and `i √(-x)` for `x < 0`.

* `continuousWithinAt_cpow_inv_two`
* `ofReal_cpow_inv_two_of_nonneg`, `ofReal_cpow_inv_two_of_neg`
-/

@[expose] public section

open Complex Filter Topology

/-- `z ↦ z ^ (1/2)` is continuous on the closed upper half plane: the principal branch is
continuous off the cut `(-∞, 0]`, and approaching the cut from above the argument tends to `π`. -/
theorem continuousWithinAt_cpow_inv_two (z : ℂ) :
    ContinuousWithinAt (fun w : ℂ => w ^ (2⁻¹ : ℂ)) {w : ℂ | 0 ≤ w.im} z := by
  by_cases h : 0 ≤ z.re ∨ z.im ≠ 0
  · exact (continuousAt_cpow_const_of_re_pos h (by norm_num)).continuousWithinAt
  · rw [not_or, not_le, not_not] at h
    obtain ⟨hre, him⟩ := h
    have hlog := (continuousWithinAt_log_of_re_neg_of_im_zero hre him).mul_const (2⁻¹ : ℂ)
    refine (hlog.cexp).congr_of_eventuallyEq ?_ ?_
    · have hnear : ∀ᶠ w : ℂ in 𝓝 z, w.re < 0 := continuous_re.tendsto z (gt_mem_nhds hre)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with w hw
      have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
      rw [Complex.cpow_def_of_ne_zero hw0]
    · have hz : z ≠ 0 := fun h0 => by simp [h0] at hre
      rw [Complex.cpow_def_of_ne_zero hz]

/-- The principal square root of a nonnegative real is the real square root. -/
theorem ofReal_cpow_inv_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt x : ℂ) := by
  have := Complex.ofReal_cpow hx 2⁻¹
  push_cast at this
  rw [← this, Real.sqrt_eq_rpow, one_div]

/-- The principal square root of a negative real `x` is `i √(-x)`. -/
theorem ofReal_cpow_inv_two_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt (-x) : ℂ) * I := by
  rw [Complex.ofReal_cpow_of_nonpos hx.le, show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_inv_two_of_nonneg (neg_nonneg.2 hx.le)]
  congr 1
  rw [show (Real.pi : ℂ) * I * 2⁻¹ = (Real.pi / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
  simp

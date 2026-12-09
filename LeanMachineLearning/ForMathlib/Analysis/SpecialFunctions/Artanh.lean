/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Derivative and cubic lower bound of the inverse hyperbolic tangent -/

@[expose] public section

open Filter Set Topology

namespace Real

/-- The derivative of the inverse hyperbolic tangent on `(-1, 1)`. Adapted from TauCeti's
`Real.hasDerivAt_artanh` in `TauCeti/Analysis/SpecialFunctions/Artanh.lean`. -/
theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have hx₁ : (-1 : ℝ) < x := hx.1
  have hx₂ : x < 1 := hx.2
  have hsub : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx₂).ne'
  have hadd : (1 : ℝ) + x ≠ 0 := (show 0 < 1 + x by linarith).ne'
  have hpos : (0 : ℝ) < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hquot : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) x := hnum.div hden hsub
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
    hquot.log hpos.ne'
  have hfactor : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hval : 1 / 2 * ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x)))
      = (1 - x ^ 2)⁻¹ := by
    rw [hfactor]
    field_simp
    ring
  have hhalf : HasDerivAt (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (1 - x ^ 2)⁻¹ x := hval ▸ hlog.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- The cubic lower bound for the inverse hyperbolic tangent on `[0, 1)`.
Adapted from TauCeti's `Real.add_pow_three_div_three_le_artanh`. Here the bound follows
by comparing derivatives on the interval. -/
theorem add_pow_three_div_three_le_artanh {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    x + x ^ 3 / 3 ≤ artanh x := by
  let f (y : ℝ) := artanh y - (y + y ^ 3 / 3)
  have hd {y : ℝ} (hy : y ∈ Icc 0 x) :
      HasDerivAt f ((1 - y ^ 2)⁻¹ - (1 + y ^ 2)) y := by
    have h₁ : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans_lt hx₁⟩
    have hp : HasDerivAt (fun z : ℝ => z + z ^ 3 / 3) (1 + y ^ 2) y := by
      convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).div_const 3) using 1
      norm_num
    exact (hasDerivAt_artanh h₁).fun_sub hp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) x)
    (fun y hy => (hd hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      have hy' := interior_subset hy
      have hpos : 0 < 1 - y ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr (hy'.2.trans_lt hx₁)) (by linarith [hy'.1] : 0 < 1 + y)]
      rw [(hd hy').deriv, sub_nonneg, ← one_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (y ^ 2)])
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simpa only [f, artanh_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, add_zero,
    sub_zero, sub_nonneg] using h

end Real

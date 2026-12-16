/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Derivative, cubic lower bound and logarithm identity of the inverse hyperbolic tangent -/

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

/-- The strict lower bound `x < artanh x` on `(0, 1)`, from `add_pow_three_div_three_le_artanh`.
Adapted from TauCeti's `Real.self_lt_artanh`. -/
theorem self_lt_artanh {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) : x < artanh x := by
  linarith [add_pow_three_div_three_le_artanh hx.le hx₁, pow_pos hx 3]

/-- The derivative of `Real.artanh` on `(-1, 1)`, in `deriv` form. Adapted from TauCeti's
`Real.deriv_artanh`. -/
theorem deriv_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv artanh x = (1 - x ^ 2)⁻¹ :=
  (hasDerivAt_artanh hx).deriv

/-- `Real.artanh` is continuous on `(-1, 1)`. Adapted from TauCeti's `Real.continuousOn_artanh`. -/
theorem continuousOn_artanh : ContinuousOn artanh (Ioo (-1 : ℝ) 1) := fun _ hx =>
  (hasDerivAt_artanh hx).continuousAt.continuousWithinAt

/-- `Real.artanh` is strictly convex on `[0, 1)`: its derivative `(1 - x ^ 2)⁻¹` is strictly
increasing there. Adapted from TauCeti's `Real.strictConvexOn_artanh`. -/
theorem strictConvexOn_artanh : StrictConvexOn ℝ (Ico 0 1) artanh := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 1)
    (continuousOn_artanh.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) ?_
  rw [interior_Ico]
  intro x hx y hy hxy
  rw [deriv_artanh ⟨by linarith [hx.1], hx.2⟩, deriv_artanh ⟨by linarith [hy.1], hy.2⟩]
  exact (inv_lt_inv₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])).2
    (by nlinarith [hx.1])

/-- The slope `artanh x / x` is strictly increasing on `(0, 1)`. Adapted from TauCeti's
`Real.strictMonoOn_artanh_div`. -/
theorem strictMonoOn_artanh_div :
    StrictMonoOn (fun x => artanh x / x) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hconv := strictConvexOn_artanh.2 ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1.ne
    (sub_pos.2 ((div_lt_one hy.1).2 hxy)) (div_pos hx.1 hy.1) (by ring)
  have hpt : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x hy.1.ne'
  rw [hpt, artanh_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
  have hmul : artanh x * y < artanh y * x :=
    (mul_lt_mul_of_pos_right hconv hy.1).trans_eq
      (by rw [mul_right_comm, div_mul_cancel₀ _ hy.1.ne', mul_comm])
  exact (div_lt_div_iff₀ hx.1 hy.1).2 hmul

/-- The inverse hyperbolic tangent is odd (on all of `ℝ`, junk values included). -/
theorem artanh_neg_eq_neg_artanh (x : ℝ) : artanh (-x) = -artanh x := by
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [artanh, artanh, h, sqrt_inv, log_inv]

/-- `log (1 + x)` splits into an even part and the odd part `artanh x`. -/
theorem log_one_add_eq_log_one_sub_sq_div_two_add_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    log (1 + x) = log (1 - x ^ 2) / 2 + artanh x := by
  have h₁ : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h₂ : (1 : ℝ) + x ≠ 0 := (show 0 < 1 + x by linarith [hx.1]).ne'
  rw [artanh_eq_half_log (Ioo_subset_Icc_self hx), log_div h₂ h₁,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, log_mul h₁ h₂]
  ring

end Real

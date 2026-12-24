/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives of `‖x‖ ^ n • x` and `‖x‖ ^ (n + 2) / (n + 2)`

The exponent `n` is a natural number and the space is a real inner product space. Both maps are
differentiable everywhere, also at `0`. The first one is the gradient of the second one.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map `x ↦ ‖x‖ ^ n • x` is differentiable everywhere. Its derivative at `x` is
`‖x‖ ^ n • v + n ‖x‖ ^ (n - 1) ⟪x, v⟫ / ‖x‖ • x` in the direction `v`; at `x = 0` the second term
is zero. -/
theorem hasFDerivAt_norm_pow_smul_self (n : ℕ) (x : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ n • y)
      (‖x‖ ^ n • ContinuousLinearMap.id ℝ E +
        ((n * ‖x‖ ^ (n - 1) / ‖x‖) • innerSL ℝ x).smulRight x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa [Function.id_def] using hasFDerivAt_id (𝕜 := ℝ) (0 : E)
    · have h : (fun y : E => ‖y‖ ^ n • y) =O[nhds 0] fun y => ‖y - 0‖ ^ (n + 1) :=
        .of_norm_le fun y => by simp [norm_smul, pow_succ]
      simpa [hn] using h.hasFDerivAt (𝕜 := ℝ) (by lia)
  · have hnorm : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by simpa using hx)
      convert h using 1
      · simp
      · ext v
        simp
        field_simp
    refine ((hnorm.pow n).smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    simp [smul_smul, div_eq_mul_inv, mul_assoc]

/-- The derivative of `‖z‖ ^ n • z` along a curve `z`. -/
theorem HasDerivAt.norm_pow_smul_self {z : ℝ → E} {z' : E} {t : ℝ} (hz : HasDerivAt z z' t)
    (n : ℕ) :
    HasDerivAt (fun s => ‖z s‖ ^ n • z s)
      (‖z t‖ ^ n • z' + (n * ‖z t‖ ^ (n - 1) / ‖z t‖ * ⟪z t, z'⟫) • z t) t := by
  simpa [Function.comp_def] using (hasFDerivAt_norm_pow_smul_self n (z t)).comp_hasDerivAt t hz

/-- The derivative of `‖z‖ ^ (n + 2) / (n + 2)` along a curve `z`. -/
theorem HasDerivAt.norm_pow_add_two_div {z : ℝ → E} {z' : E} {t : ℝ} (hz : HasDerivAt z z' t)
    (n : ℕ) :
    HasDerivAt (fun s => ‖z s‖ ^ (n + 2) / (n + 2)) (‖z t‖ ^ n * ⟪z t, z'⟫) t := by
  have h := ((hasFDerivAt_norm_rpow (z t) (p := n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
    ).comp_hasDerivAt t hz).div_const (n + 2 : ℝ)
  have h0 : (n + 2 : ℝ) ≠ 0 := by positivity
  convert h using 1
  · ext s
    norm_cast
  · simp
    field_simp

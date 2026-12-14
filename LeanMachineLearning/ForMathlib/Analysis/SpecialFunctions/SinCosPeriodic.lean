/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Increment of a `2π`-periodic function whose derivative is bounded by `B |sin s cos s|`

For a differentiable `2π`-periodic function `Φ` with `|Φ'(s)| ≤ B |sin s cos s|`, the increment
from an arbitrary real angle `a` to `π / 2` is at most `π B`: shift `a` by a multiple of `2π` into
`(π / 2 - 2π, π / 2]` and use the mean value inequality with `|sin s cos s| ≤ 1 / 2`.  This is the
calculus step behind every interpolation along the trigonometric path `cos s X + sin s Y` when the
starting angle is not restricted to `[0, π / 2]`.
-/

@[expose] public section

open Set
open scoped Real

namespace Real

/-- **Increment to `π / 2` of a periodic function with derivative `≤ B |sin s cos s|`.** If `Φ`
takes values in a real normed space, is differentiable, `2π`-periodic and `‖Φ' s‖ ≤ B |sin s cos s|`
for all `s`, then `‖Φ (π / 2) - Φ a‖ ≤ π B` for every real `a`.  (`0 ≤ B` follows from the
hypothesis at `s = π / 4`.) -/
theorem norm_sub_le_pi_mul_of_norm_deriv_le_mul_abs_sin_mul_cos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ Φ' : ℝ → E} (hd : ∀ s, HasDerivAt Φ (Φ' s) s)
    (hper : ∀ s, Φ (s + 2 * π) = Φ s) {B : ℝ} (hB : ∀ s, ‖Φ' s‖ ≤ B * |sin s * cos s|)
    (a : ℝ) : ‖Φ (π / 2) - Φ a‖ ≤ π * B := by
  have hB0 : 0 ≤ B := by
    have h := hB (π / 4)
    have e : |sin (π / 4) * cos (π / 4)| = 1 / 2 := by
      rw [sin_pi_div_four, cos_pi_div_four, ← mul_div_mul_comm, Real.mul_self_sqrt (by norm_num),
        abs_of_pos (by norm_num)]
      norm_num
    rw [e] at h
    linarith [norm_nonneg (Φ' (π / 4))]
  have hp : Function.Periodic Φ (2 * π) := hper
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = toIocMod (by positivity : 0 < 2 * π) (π / 2 - 2 * π) a :=
    ⟨_, rfl⟩
  have hmem : a₀ ∈ Ioc (π / 2 - 2 * π) (π / 2 - 2 * π + 2 * π) := by
    rw [ha₀]; exact toIocMod_mem_Ioc _ _ _
  have hΦa : Φ a₀ = Φ a := by
    rw [ha₀, ← self_sub_toIocDiv_zsmul (by positivity : 0 < 2 * π) (π / 2 - 2 * π) a]
    exact hp.sub_zsmul_eq _
  have hbd : ∀ s ∈ Icc a₀ (π / 2), ‖deriv Φ s‖ ≤ B / 2 := fun s _ => by
    rw [(hd s).deriv]
    calc ‖Φ' s‖ ≤ B * |sin s * cos s| := hB s
      _ ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sin_mul_cos_le_half s) hB0
      _ = B / 2 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Φ) (s := Icc a₀ (π / 2))
    (fun s _ => (hd s).differentiableAt) hbd (convex_Icc _ _)
    (x := a₀) (y := π / 2) ⟨le_rfl, by linarith [hmem.2, Real.pi_pos]⟩
    ⟨by linarith [hmem.2, Real.pi_pos], le_rfl⟩
  rw [hΦa] at hmv
  refine hmv.trans ?_
  have h1 : ‖π / 2 - a₀‖ = π / 2 - a₀ := by
    rw [Real.norm_eq_abs]; exact abs_of_nonneg (by linarith [hmem.2])
  rw [h1]
  have : π / 2 - a₀ ≤ 2 * π := by linarith [hmem.1]
  calc B / 2 * (π / 2 - a₀) ≤ B / 2 * (2 * π) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = π * B := by ring

/-- **Increment to `π / 2` of a real periodic function with derivative `≤ B |sin s cos s|`.**
If `Φ` is differentiable, `2π`-periodic and `|Φ' s| ≤ B |sin s cos s|` for all `s`, then
`|Φ (π / 2) - Φ a| ≤ π B` for every real `a`. -/
theorem abs_sub_le_pi_mul_of_abs_deriv_le_mul_abs_sin_mul_cos {Φ Φ' : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt Φ (Φ' s) s) (hper : ∀ s, Φ (s + 2 * π) = Φ s) {B : ℝ}
    (hB : ∀ s, |Φ' s| ≤ B * |sin s * cos s|) (a : ℝ) : |Φ (π / 2) - Φ a| ≤ π * B :=
  norm_sub_le_pi_mul_of_norm_deriv_le_mul_abs_sin_mul_cos hd hper hB a

end Real

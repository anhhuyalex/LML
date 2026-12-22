/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.AbsDerivPowBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh

/-!
# Third-order Taylor bound for `log cosh`

Talagrand, Section 4.3, (4.60). For every real `x` and `u`, with `t = tanh x`,
`log cosh (x + u)` differs from its degree-three Taylor polynomial
`log cosh x + t u + (1 - t²) u² / 2 - t (1 - t²) u³ / 3` by at most `u⁴ / 12`
(the fourth derivative `-2 (1 - tanh²) (1 - 3 tanh²)` is bounded by `2`).
-/

@[expose] public section

namespace Real

/-- **Third-order Taylor bound for `log cosh` (4.60).** -/
theorem abs_log_cosh_add_sub_taylor_le (x u : ℝ) :
    |Real.log (Real.cosh (x + u)) - Real.log (Real.cosh x) - Real.tanh x * u -
        (1 - Real.tanh x ^ 2) * u ^ 2 / 2 +
        Real.tanh x * (1 - Real.tanh x ^ 2) * u ^ 3 / 3| ≤ u ^ 4 / 12 := by
  set t₀ := Real.tanh x
  set a := 1 - t₀ ^ 2 with ha
  have hL : ∀ u : ℝ, HasDerivAt (fun u => Real.log (Real.cosh (x + u))) (Real.tanh (x + u)) u :=
    fun u => (Real.hasDerivAt_log_cosh (x + u)).comp_const_add x u
  have hT : ∀ u : ℝ, HasDerivAt (fun u => Real.tanh (x + u)) (1 - Real.tanh (x + u) ^ 2) u :=
    fun u => (Real.hasDerivAt_tanh_one_sub_sq (x + u)).comp_const_add x u
  have hT2 : ∀ u : ℝ, HasDerivAt (fun u => Real.tanh (x + u) ^ 2)
      (2 * Real.tanh (x + u) * (1 - Real.tanh (x + u) ^ 2)) u :=
    fun u => (Real.hasDerivAt_tanh_sq (x + u)).comp_const_add x u
  have hT3 : ∀ u : ℝ, HasDerivAt (fun u => 2 * Real.tanh (x + u) * (1 - Real.tanh (x + u) ^ 2))
      (2 * (1 - Real.tanh (x + u) ^ 2) * (1 - 3 * Real.tanh (x + u) ^ 2)) u :=
    fun u => (Real.hasDerivAt_tanh_sq_deriv (x + u)).comp_const_add x u
  -- the successive remainders, each bounded through its derivative
  set T : ℝ → ℝ := fun u => Real.tanh (x + u) with hTdef
  have e3 : ∀ u, HasDerivAt (fun u => -(2 * T u * (1 - T u ^ 2)) + 2 * t₀ * a)
      (-(2 * (1 - T u ^ 2) * (1 - 3 * T u ^ 2))) u := fun u =>
    ((hT3 u).neg).add_const _
  have b3 : ∀ u, |-(2 * (1 - T u ^ 2) * (1 - 3 * T u ^ 2))| ≤ 2 * |u| ^ 0 := fun u => by
    rw [abs_neg, pow_zero, mul_one]
    exact Real.abs_tanh_sq_second_deriv_le (x + u)
  have r3 : ∀ u, |-(2 * T u * (1 - T u ^ 2)) + 2 * t₀ * a| ≤ 2 * |u| ^ 1 := fun u => by
    have := norm_le_of_norm_deriv_le_pow e3 (by simp [hTdef, ha, t₀]) b3 u
    simpa using this
  have e2 : ∀ u, HasDerivAt (fun u => (1 - T u ^ 2) - a + 2 * t₀ * a * u)
      (-(2 * T u * (1 - T u ^ 2)) + 2 * t₀ * a) u := fun u => by
    have := (((hT2 u).const_sub 1).sub_const a).add ((hasDerivAt_id u).const_mul (2 * t₀ * a))
    refine this.congr_deriv ?_
    simp; ring
  have r2 : ∀ u, |(1 - T u ^ 2) - a + 2 * t₀ * a * u| ≤ 1 * |u| ^ 2 := fun u => by
    have := norm_le_of_norm_deriv_le_pow e2 (by simp [hTdef, ha, t₀]) r3 u
    norm_num at this ⊢
    linarith
  have e1 : ∀ u, HasDerivAt (fun u => T u - t₀ - a * u + t₀ * a * u ^ 2)
      ((1 - T u ^ 2) - a + 2 * t₀ * a * u) u := fun u => by
    have := (((hT u).sub_const t₀).sub ((hasDerivAt_id u).const_mul a)).add
      ((hasDerivAt_pow 2 u).const_mul (t₀ * a))
    refine this.congr_deriv ?_
    simp; ring
  have r1 : ∀ u, |T u - t₀ - a * u + t₀ * a * u ^ 2| ≤ (1 / 3) * |u| ^ 3 := fun u => by
    have := norm_le_of_norm_deriv_le_pow e1 (by simp [hTdef, ha, t₀]) r2 u
    norm_num at this ⊢
    linarith
  have e0 : ∀ u, HasDerivAt (fun u => Real.log (Real.cosh (x + u)) - Real.log (Real.cosh x) -
      t₀ * u - a * u ^ 2 / 2 + t₀ * a * u ^ 3 / 3)
      (T u - t₀ - a * u + t₀ * a * u ^ 2) u := fun u => by
    have := ((((hL u).sub_const (Real.log (Real.cosh x))).sub
      ((hasDerivAt_id u).const_mul t₀)).sub (((hasDerivAt_pow 2 u).const_mul a).div_const 2)).add
      (((hasDerivAt_pow 3 u).const_mul (t₀ * a)).div_const 3)
    refine this.congr_deriv ?_
    simp [hTdef]; ring
  have := norm_le_of_norm_deriv_le_pow e0 (by simp) r1 u
  have h4 : u ^ 4 = |u| ^ 4 := by rw [← abs_pow]; simp [abs_of_nonneg (by positivity : 0 ≤ u ^ 4)]
  norm_num at this
  rw [h4]
  linarith

end Real

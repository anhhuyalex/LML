/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrating a derivative bound of the form `sin s cos s · (√X₁ √X₂ + c X₃)`

Along the trigonometric interpolation, the derivative of the Gibbs average is bounded by
`sin s cos s` times a Cauchy--Schwarz bracket `√X₁ √X₂ + c X₃` of three averages. When the three
averages are controlled uniformly in `s`, the increment over `[0, π/2]` is controlled.

* `Real.sqrt_mul_sqrt_add_le_exp_six`: the bracket after the comparison `X₁ ≤ e^{4p} a`,
  `X₂ ≤ e^{8p} r`, `X₃ ≤ 2p`;
* `Real.exists_angle_le_pi_div_two_of_cos_sin_eq`: a representative of an angle in
  `[π/2 - 2π, π/2]`;
* `Real.abs_sub_le_of_abs_deriv_le_bracket`: the increment
  `|ψ(π/2) - ψ(a)| ≤ 48 π e⁶ p (...)` over `[a, π/2]`, `π/2 - a ≤ 2π`.
-/

@[expose] public section

open scoped Real

namespace Real

/-- The bracket of (5.37) after the comparison with the smart-path averages: with
`X₁ ≤ e^{4p} a`, `X₂ ≤ e^{8p} r`, `X₃ ≤ 2p` and `p ≤ 1`,
`√X₁ √X₂ + ε X₃ ≤ e⁶ (√a √r + ε (2 p))`. -/
theorem sqrt_mul_sqrt_add_le_exp_six {X₁ X₂ X₃ a r p ε : ℝ} (h1 : X₁ ≤ exp (4 * p) * a)
    (h2 : X₂ ≤ exp (8 * p) * r) (h3 : X₃ ≤ 2 * p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    √X₁ * √X₂ + ε * X₃ ≤ exp 6 * (√a * √r + ε * (2 * p)) := by
  have e4 : √(exp 4) = exp 2 := by
    rw [← exp_half]; norm_num
  have e8 : √(exp 8) = exp 4 := by
    rw [← exp_half]; norm_num
  have h1' : √X₁ ≤ exp 2 * √a := by
    have hp : exp (4 * p) ≤ exp 4 := exp_le_exp.2 (by linarith)
    refine (sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right hp ha))).trans_eq ?_
    rw [sqrt_mul (exp_pos _).le, e4]
  have h2' : √X₂ ≤ exp 4 * √r := by
    have hp : exp (8 * p) ≤ exp 8 := exp_le_exp.2 (by linarith)
    refine (sqrt_le_sqrt (h2.trans (mul_le_mul_of_nonneg_right hp hr))).trans_eq ?_
    rw [sqrt_mul (exp_pos _).le, e8]
  have h6 : exp 6 = exp 2 * exp 4 := by rw [← exp_add]; norm_num
  have h1e : 1 ≤ exp 6 := one_le_exp (by norm_num)
  calc √X₁ * √X₂ + ε * X₃ ≤ (exp 2 * √a) * (exp 4 * √r) + ε * (2 * p) :=
        add_le_add (mul_le_mul h1' h2' (sqrt_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left h3 hε)
    _ = exp 6 * (√a * √r) + ε * (2 * p) := by rw [h6]; ring
    _ ≤ exp 6 * (√a * √r) + exp 6 * (ε * (2 * p)) := by
        have : 0 ≤ ε * (2 * p) := by positivity
        nlinarith only [h1e, this]
    _ = _ := by ring

/-- Every angle is congruent modulo `2 π` to an angle `a ≤ π / 2` at most `2 π` below `π / 2`.  The
interpolation along the angle of a cavity with a background angle `φ` starts at such a
representative of `φ` (the fields depend on the angle through `cos` and `sin` only). -/
theorem exists_angle_le_pi_div_two_of_cos_sin_eq (φ : ℝ) :
    ∃ a : ℝ, a ≤ π / 2 ∧ π / 2 - a ≤ 2 * π ∧ cos a = cos φ ∧ sin a = sin φ := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(φ - π / 2) / (2 * π)⌉ := ⟨_, rfl⟩
  have h2π : 0 < 2 * π := by positivity
  have h1 : (φ - π / 2) / (2 * π) ≤ m := hm ▸ Int.le_ceil _
  have h2 : (m : ℝ) < (φ - π / 2) / (2 * π) + 1 := by
    rw [hm]; exact Int.ceil_lt_add_one _
  have h1' : φ - π / 2 ≤ m * (2 * π) := (div_le_iff₀ h2π).1 h1
  have h2' : (m : ℝ) * (2 * π) < φ - π / 2 + 2 * π := by
    have := (lt_div_iff₀ h2π).1 (sub_lt_iff_lt_add.2 h2)
    nlinarith
  refine ⟨φ - m * (2 * π), by linarith, by linarith, ?_, ?_⟩
  · exact cos_sub_int_mul_two_pi φ m
  · exact sin_sub_int_mul_two_pi φ m

/-- **The integration of the bound on `ψ'` over `[a, π/2]`, abstractly.** If at every angle
`s ∈ [a, π/2]`, `a ≤ π/2 ≤ a + 2 π`, `‖ψ'(s)‖ ≤ 6 A B² |sin s cos s| (√X₁ √X₂ + c X₃)`
with `A ≤ 2p`, `B² ≤ 4`, `X₁ ≤ e^{4p} a`, `X₂ ≤ e^{8p} r`, `X₃ ≤ 2p`, `p ≤ 1`, then
`‖ψ(π/2) - ψ(a)‖ ≤ 48 π e⁶ p (√a √r + c (2p))`; `ψ` takes values in a real normed space. The
interval is of length at most `2 π` and `|sin s cos s| ≤ 1/2`, so the mean value theorem is
enough (no sign condition on `sin s cos s`). -/
theorem norm_sub_le_of_norm_deriv_le_bracket {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {a₀ : ℝ} (ha₀ : a₀ ≤ π / 2)
    (ha₀' : π / 2 - a₀ ≤ 2 * π) (hder : ∀ s, HasDerivAt ψ (deriv ψ s) s)
    {X₁ X₂ X₃ : ℝ → ℝ} {A B a r p c : ℝ}
    (hb : ∀ s ∈ Set.Icc a₀ (π / 2), ‖deriv ψ s‖ ≤ 2 * 1 * (2 * 1 + 1) *
      (1 * (A * B ^ 2 * |sin s * cos s|)) * (√(X₁ s) * √(X₂ s) + c * X₃ s))
    (hA0 : 0 ≤ A) (hA : A ≤ 2 * p) (hB : B ^ 2 ≤ 4)
    (h1 : ∀ s ∈ Set.Icc a₀ (π / 2), X₁ s ≤ exp (4 * p) * a)
    (h2 : ∀ s ∈ Set.Icc a₀ (π / 2), X₂ s ≤ exp (8 * p) * r)
    (h3 : ∀ s ∈ Set.Icc a₀ (π / 2), X₃ s ≤ 2 * p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ‖ψ (π / 2) - ψ a₀‖ ≤ 48 * π * exp 6 * p * (√a * √r + c * (2 * p)) := by
  have hbd : ∀ s ∈ Set.Icc a₀ (π / 2), ‖deriv ψ s‖ ≤
      24 * exp 6 * p * (√a * √r + c * (2 * p)) := by
    intro s hs
    have hBr := sqrt_mul_sqrt_add_le_exp_six (h1 s hs) (h2 s hs) (h3 s hs) hp0 hp1 hc ha hr
    have hAB : A * B ^ 2 ≤ 2 * p * 4 := mul_le_mul hA hB (sq_nonneg _) (by positivity)
    have hsc := abs_sin_mul_cos_le_half s
    have hT : 2 * 1 * (2 * 1 + 1) * (1 * (A * B ^ 2 * |sin s * cos s|)) ≤ 24 * p := by
      have h0 : A * B ^ 2 * |sin s * cos s| ≤ 2 * p * 4 * (1 / 2) :=
        mul_le_mul hAB hsc (abs_nonneg _) (by positivity)
      linarith only [h0]
    refine (hb s hs).trans ((mul_le_mul_of_nonneg_left hBr (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq ?_))
    ring
  have hmv := (convex_Icc a₀ (π / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := ψ) (fun s _ => (hder s).differentiableAt) hbd
    (⟨le_rfl, ha₀⟩ : a₀ ∈ Set.Icc a₀ (π / 2)) (⟨ha₀, le_rfl⟩ : π / 2 ∈ Set.Icc a₀ (π / 2))
  have hlen : |π / 2 - a₀| ≤ 2 * π := by rw [abs_of_nonneg (by linarith)]; exact ha₀'
  have hC : 0 ≤ 24 * exp 6 * p * (√a * √r + c * (2 * p)) := by positivity
  calc ‖ψ (π / 2) - ψ a₀‖ ≤ 24 * exp 6 * p * (√a * √r + c * (2 * p)) * |π / 2 - a₀| := hmv
    _ ≤ 24 * exp 6 * p * (√a * √r + c * (2 * p)) * (2 * π) :=
        mul_le_mul_of_nonneg_left hlen hC
    _ = _ := by ring

/-- **The integration of the bound on `ψ'` over `[a, π/2]`, for a real function.** The real case
of `norm_sub_le_of_norm_deriv_le_bracket`: if `|ψ'(s)|` obeys the same bound, then
`|ψ(π/2) - ψ(a)| ≤ 48 π e⁶ p (√a √r + c (2p))`. -/
theorem abs_sub_le_of_abs_deriv_le_bracket {ψ : ℝ → ℝ} {a₀ : ℝ} (ha₀ : a₀ ≤ π / 2)
    (ha₀' : π / 2 - a₀ ≤ 2 * π) (hder : ∀ s, HasDerivAt ψ (deriv ψ s) s)
    {X₁ X₂ X₃ : ℝ → ℝ} {A B a r p c : ℝ}
    (hb : ∀ s ∈ Set.Icc a₀ (π / 2), |deriv ψ s| ≤ 2 * 1 * (2 * 1 + 1) *
      (1 * (A * B ^ 2 * |sin s * cos s|)) * (√(X₁ s) * √(X₂ s) + c * X₃ s))
    (hA0 : 0 ≤ A) (hA : A ≤ 2 * p) (hB : B ^ 2 ≤ 4)
    (h1 : ∀ s ∈ Set.Icc a₀ (π / 2), X₁ s ≤ exp (4 * p) * a)
    (h2 : ∀ s ∈ Set.Icc a₀ (π / 2), X₂ s ≤ exp (8 * p) * r)
    (h3 : ∀ s ∈ Set.Icc a₀ (π / 2), X₃ s ≤ 2 * p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    |ψ (π / 2) - ψ a₀| ≤ 48 * π * exp 6 * p * (√a * √r + c * (2 * p)) :=
  norm_sub_le_of_norm_deriv_le_bracket ha₀ ha₀' hder hb hA0 hA hB h1 h2 h3 hp0 hp1 hc ha hr

end Real

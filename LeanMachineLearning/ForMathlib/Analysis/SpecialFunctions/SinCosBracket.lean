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
* `Real.abs_sub_le_of_abs_deriv_le_bracket`: the increment `|ψ(π/2) - ψ(0)| ≤ 24 e⁶ p (...)`.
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
    rw [show exp 4 = exp 2 * exp 2 by rw [← exp_add]; norm_num]
    exact sqrt_mul_self (exp_pos 2).le
  have e8 : √(exp 8) = exp 4 := by
    rw [show exp 8 = exp 4 * exp 4 by rw [← exp_add]; norm_num]
    exact sqrt_mul_self (exp_pos 4).le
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

/-- **The integration of the bound on `ψ'` over `[0, π/2]`, abstractly.** If at every angle
`|ψ'(s)| ≤ 6 A B² |sin s cos s| (√X₁ √X₂ + c X₃)` with `A ≤ 2p`, `B² ≤ 4`, `X₁ ≤ e^{4p} a`,
`X₂ ≤ e^{8p} r`, `X₃ ≤ 2p`, `p ≤ 1`, then `|ψ(π/2) - ψ(0)| ≤ 24 e⁶ p (√a √r + c (2p))`. -/
theorem abs_sub_le_of_abs_deriv_le_bracket {ψ : ℝ → ℝ} (hder : ∀ s, HasDerivAt ψ (deriv ψ s) s)
    {X₁ X₂ X₃ : ℝ → ℝ} {A B a r p c : ℝ}
    (hb : ∀ s ∈ Set.Icc 0 (π / 2), |deriv ψ s| ≤ 2 * 1 * (2 * 1 + 1) *
      (1 * (A * B ^ 2 * |sin s * cos s|)) * (√(X₁ s) * √(X₂ s) + c * X₃ s))
    (hA0 : 0 ≤ A) (hA : A ≤ 2 * p) (hB : B ^ 2 ≤ 4)
    (h1 : ∀ s ∈ Set.Icc 0 (π / 2), X₁ s ≤ exp (4 * p) * a)
    (h2 : ∀ s ∈ Set.Icc 0 (π / 2), X₂ s ≤ exp (8 * p) * r)
    (h3 : ∀ s ∈ Set.Icc 0 (π / 2), X₃ s ≤ 2 * p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    |ψ (π / 2) - ψ 0| ≤ 24 * exp 6 * p * (√a * √r + c * (2 * p)) := by
  have hbd : ∀ s ∈ Set.Icc 0 (π / 2), |deriv ψ s| ≤
      (48 * exp 6 * p * (√a * √r + c * (2 * p))) * (sin s * cos s) := by
    intro s hs
    have hsin := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos := cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsc : 0 ≤ sin s * cos s := mul_nonneg hsin hcos
    have hBr := sqrt_mul_sqrt_add_le_exp_six (h1 s hs) (h2 s hs) (h3 s hs) hp0 hp1 hc ha hr
    have hAB : A * B ^ 2 ≤ 2 * p * 4 := mul_le_mul hA hB (sq_nonneg _) (by positivity)
    have hT : 2 * 1 * (2 * 1 + 1) * (1 * (A * B ^ 2 * |sin s * cos s|)) ≤
        48 * p * |sin s * cos s| := by
      linarith only [mul_le_mul_of_nonneg_right hAB (abs_nonneg (sin s * cos s))]
    refine (hb s hs).trans ((mul_le_mul_of_nonneg_left hBr (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq ?_))
    rw [abs_of_nonneg hsc]; ring
  have hmain := abs_sub_le_half_of_abs_deriv_le hder hbd
  linarith only [hmain]

end Real

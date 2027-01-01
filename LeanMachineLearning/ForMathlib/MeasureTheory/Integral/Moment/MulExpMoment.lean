/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential moments controlled by `E S e^{cS}`

For a random variable `S ≥ 0` and a real `c`, the moment `U = E S e^{cS}` controls the
exponential moment `V = E e^{cS}`:

* `MeasureTheory.integrable_mul_exp_mul_of_le`, `MeasureTheory.integral_mul_exp_mul_le_of_le`:
  `E S e^{cS}` is integrable and monotone in `c` below an integrable exponent;
* `MeasureTheory.mul_integral_mul_exp_mul_le_of_le`: a bound `c' E S e^{bS} ≤ B` gives
  `c E S e^{aS} ≤ B` for `0 ≤ c ≤ c'`, `a ≤ b`;
* `MeasureTheory.integrable_of_integrable_exp_mul`: `E e^{cS} < ∞` with `c > 0` implies `E S < ∞`
  (any measure);
* `MeasureTheory.integrable_exp_mul_of_integrable_mul_exp`: `U < ∞` implies `V < ∞` (finite
  measure; `e^{cS} ≤ e^{|c|} + S e^{cS}`);
* `MeasureTheory.one_le_integral_exp_mul`: `1 ≤ V` when `c ≥ 0` (probability measure);
* `MeasureTheory.integral_exp_mul_le_one_add_mul_integral_mul_exp`: `V ≤ 1 + c U`, from
  `e^x ≤ 1 + x e^x` (probability measure; no sign condition on `S` or `c`);
* `MeasureTheory.Integrable.mul_exp_mul_of_le`: `H e^{sY}` is integrable for an integrable `H` and a
  variable `Y` that is bounded above.

Talagrand's diluted model (Chapter 6) uses these with `c = 4`: the high-temperature condition
(6.10) bounds `U`, and the proof of Proposition 6.2.6 uses `V ≤ 1 + 4U`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], proof of Proposition 6.2.6.
-/

@[expose] public section

open Real

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℝ}

/-- A nonnegative variable is integrable if its exponentially weighted first moment is finite
at a nonnegative exponent. The measure need not be finite. -/
theorem integrable_of_integrable_mul_exp (hSm : AEMeasurable S μ) (hS0 : 0 ≤ᵐ[μ] S) {c : ℝ}
    (hc : 0 ≤ c) (hU : Integrable (fun x => S x * Real.exp (c * S x)) μ) : Integrable S μ := by
  refine hU.mono' hSm.aestronglyMeasurable ?_
  filter_upwards [hS0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact le_mul_of_one_le_right hx (Real.one_le_exp (mul_nonneg hc hx))

/-- A nonnegative weight times an exponential stays integrable at smaller exponents. -/
theorem integrable_mul_exp_mul_of_le (hSm : AEMeasurable S μ) (hS0 : 0 ≤ᵐ[μ] S)
    {a b : ℝ} (hab : a ≤ b) (hU : Integrable (fun x => S x * exp (b * S x)) μ) :
    Integrable (fun x => S x * exp (a * S x)) μ := by
  have hm := hSm.mul (measurable_exp.comp_aemeasurable (hSm.const_mul a))
  refine hU.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hS0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hx)) hx

/-- The moment `E S e^{cS}` of a nonnegative `S` is monotone in the exponent `c`; only the
larger moment needs to be integrable. -/
theorem integral_mul_exp_mul_le_of_le (hS0 : 0 ≤ᵐ[μ] S) {a b : ℝ} (hab : a ≤ b)
    (hU : Integrable (fun x => S x * exp (b * S x)) μ) :
    ∫ x, S x * exp (a * S x) ∂μ ≤ ∫ x, S x * exp (b * S x) ∂μ := by
  refine integral_mono_of_nonneg (hS0.mono fun x hx => mul_nonneg hx (exp_pos _).le) hU ?_
  filter_upwards [hS0] with x hx
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hx)) hx

/-- A bound `c' E S e^{bS} ≤ B` passes to smaller coefficients and exponents:
`c E S e^{aS} ≤ B` for `0 ≤ c ≤ c'` and `a ≤ b` (for instance (6.10) `16 γ₀ p E S e^{4S} ≤ 1`
gives (6.52) `4 γ p E S e^{2S} ≤ 1` for `γ ≤ γ₀`). -/
theorem mul_integral_mul_exp_mul_le_of_le (hS0 : 0 ≤ᵐ[μ] S) {a b : ℝ} (hab : a ≤ b)
    (hU : Integrable (fun x => S x * exp (b * S x)) μ) {c c' B : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c')
    (h : c' * ∫ x, S x * exp (b * S x) ∂μ ≤ B) : c * ∫ x, S x * exp (a * S x) ∂μ ≤ B :=
  calc c * ∫ x, S x * exp (a * S x) ∂μ ≤ c * ∫ x, S x * exp (b * S x) ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mul_exp_mul_le_of_le hS0 hab hU) hc
    _ ≤ c' * ∫ x, S x * exp (b * S x) ∂μ := mul_le_mul_of_nonneg_right hcc'
        (integral_nonneg_of_ae (hS0.mono fun _ hx => mul_nonneg hx (exp_pos _).le))
    _ ≤ B := h

/-- A nonnegative `S` with `E e^{cS} < ∞` for some `c > 0` is integrable, for any measure:
`S ≤ c⁻¹ e^{cS}` from `1 + x ≤ e^x`. -/
theorem integrable_of_integrable_exp_mul (hSm : AEMeasurable S μ) (hS0 : 0 ≤ᵐ[μ] S) {c : ℝ}
    (hc : 0 < c) (hE : Integrable (fun x => exp (c * S x)) μ) : Integrable S μ := by
  refine (hE.const_mul c⁻¹).mono' hSm.aestronglyMeasurable ?_
  filter_upwards [hS0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith [add_one_le_exp (c * S x)]

/-- If `E S e^{cS} < ∞` for `S ≥ 0` a.e., then `E e^{cS} < ∞`, for a finite measure: on `S ≥ 1`,
`e^{cS} ≤ S e^{cS}`, and on `0 ≤ S ≤ 1`, `e^{cS} ≤ e^{|c|}`. -/
theorem integrable_exp_mul_of_integrable_mul_exp [IsFiniteMeasure μ] (hSm : AEMeasurable S μ)
    (hS0 : 0 ≤ᵐ[μ] S) (c : ℝ) (hU : Integrable (fun x => S x * exp (c * S x)) μ) :
    Integrable (fun x => exp (c * S x)) μ := by
  refine (hU.add (integrable_const (exp |c|))).mono'
    (measurable_exp.comp_aemeasurable (hSm.const_mul c)).aestronglyMeasurable ?_
  filter_upwards [hS0] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
  rcases le_total 1 (S x) with h | h
  · have := mul_le_mul_of_nonneg_right h (exp_pos (c * S x)).le
    linarith [exp_pos |c|]
  · have : exp (c * S x) ≤ exp |c| := exp_le_exp.2 <| (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (hx : 0 ≤ S x)]
      exact mul_le_of_le_one_right (abs_nonneg c) h
    linarith [mul_nonneg (hx : 0 ≤ S x) (exp_pos (c * S x)).le]

/-- `1 ≤ E e^{cS}` for `S ≥ 0` a.e. and `c ≥ 0`, on a probability space. -/
theorem one_le_integral_exp_mul [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) (hS0 : 0 ≤ᵐ[μ] S)
    (hV : Integrable (fun x => exp (c * S x)) μ) : 1 ≤ ∫ x, exp (c * S x) ∂μ := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) hV <| by
    filter_upwards [hS0] with x hx using one_le_exp (mul_nonneg hc hx)
  simpa using h

/-- `E e^{cS} ≤ 1 + c E S e^{cS}` on a probability space, from `e^x ≤ 1 + x e^x`. -/
theorem integral_exp_mul_le_one_add_mul_integral_mul_exp [IsProbabilityMeasure μ] (c : ℝ)
    (hV : Integrable (fun x => exp (c * S x)) μ)
    (hU : Integrable (fun x => S x * exp (c * S x)) μ) :
    ∫ x, exp (c * S x) ∂μ ≤ 1 + c * ∫ x, S x * exp (c * S x) ∂μ := by
  have h := integral_mono hV ((integrable_const 1).add (hU.const_mul c)) fun x => by
    have := Real.exp_sub_exp_le_exp_mul_sub (c * S x) 0
    simp only [exp_zero, sub_zero] at this
    simp only [Pi.add_apply]
    linarith
  simp only [Pi.add_apply] at h
  rwa [integral_add (integrable_const 1) (hU.const_mul c), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h

/-- If `H` is integrable and `Y ≤ M`, then `H exp (s Y)` is integrable for `s ≥ 0`. -/
theorem Integrable.mul_exp_mul_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {H Y : Ω → ℝ} (hH : Integrable H μ) (hY : AEMeasurable Y μ) {M s : ℝ} (hs : 0 ≤ s)
    (h : ∀ ω, Y ω ≤ M) : Integrable (fun ω ↦ H ω * exp (s * Y ω)) μ := by
  refine hH.mul_bdd (c := exp (s * M)) (hY.const_mul s).exp.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact mul_le_mul_of_nonneg_left (h ω) hs

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The map `c ↦ (c + t) / (1 + c t)`

On `-1 ≤ c ≤ 1` this is `tanh (artanh c + artanh t)`: the correlation of two Ising spins after one
more edge of coupling `artanh t` is added between them. It maps `[-1, 1]` into itself and is
Lipschitz there with constant `(1 + t) / (1 - t)`.
-/

@[expose] public section

namespace Real

/-- `(c + t) / (1 + c t)` stays in `[-1, 1]` when `c` does and `|t| < 1`. -/
theorem abs_add_div_one_add_mul_le_one {c t : ℝ} (hc : |c| ≤ 1) (ht : |t| < 1) :
    |(c + t) / (1 + c * t)| ≤ 1 := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hct : |c * t| < 1 := by
    rw [abs_mul]
    calc |c| * |t| ≤ 1 * |t| := by gcongr
      _ < 1 := by simpa using ht
  have hd : 0 < 1 + c * t := by linarith [(abs_lt.1 hct).1]
  rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> nlinarith

/-- **`c ↦ (c + t) / (1 + c t)` is Lipschitz on `[-1, ∞)`** for `0 ≤ t < 1`, with constant
`(1 + t) / (1 - t)`: its derivative is `(1 - t²) / (1 + c t)²`. -/
theorem abs_add_div_one_add_mul_sub_le {c c' t : ℝ} (hc : -1 ≤ c) (hc' : -1 ≤ c') (ht0 : 0 ≤ t)
    (ht : t < 1) :
    |(c + t) / (1 + c * t) - (c' + t) / (1 + c' * t)| ≤ (1 + t) / (1 - t) * |c - c'| := by
  have h1t : 0 < 1 - t := sub_pos.2 ht
  have hd : 1 - t ≤ 1 + c * t := by nlinarith
  have hd' : 1 - t ≤ 1 + c' * t := by nlinarith
  have hp : 0 < 1 + c * t := h1t.trans_le hd
  have hp' : 0 < 1 + c' * t := h1t.trans_le hd'
  rw [div_sub_div _ _ hp.ne' hp'.ne', abs_div, abs_of_pos (mul_pos hp hp'),
    div_le_iff₀ (mul_pos hp hp')]
  have : (c + t) * (1 + c' * t) - (1 + c * t) * (c' + t) = (1 - t ^ 2) * (c - c') := by ring
  rw [this, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2)]
  have h2 : (1 - t) * (1 - t) ≤ (1 + c * t) * (1 + c' * t) := mul_le_mul hd hd' h1t.le hp.le
  calc (1 - t ^ 2) * |c - c'| = (1 + t) / (1 - t) * ((1 - t) * (1 - t)) * |c - c'| := by
        field_simp; ring
    _ ≤ (1 + t) / (1 - t) * ((1 + c * t) * (1 + c' * t)) * |c - c'| := by
        gcongr
    _ = _ := by ring

/-- **The derivative of the Bethe edge term in the coupling, the messages being fixed.** If
`p = tanh u tanh u'` for two incoming fields and `m m' = p / tanh J ^ 2` (the product of the cavity
magnetizations, `m = tanh u / tanh J`), then
`J ↦ (log cosh J - log (1 + p / tanh J)) / 2` has the derivative
`(1/2) (m m' + tanh J) / (1 + m m' tanh J)`, the integrand of the thermodynamic integration
(`c/2` times it is the integrand of `tendsto_integral_integral_log_sum_exp_binomialRandom`). -/
theorem hasDerivAt_log_cosh_sub_log_one_add_div_tanh {p J : ℝ} (hJ : J ≠ 0)
    (hp : 0 < 1 + p / tanh J) :
    HasDerivAt (fun x => (Real.log (cosh x) - Real.log (1 + p / tanh x)) / 2)
      ((p / tanh J ^ 2 + tanh J) / (1 + p / tanh J ^ 2 * tanh J) / 2) J := by
  have ht : tanh J ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h => hJ (Real.sinh_eq_zero.1 h)) (Real.cosh_pos J).ne'
  have h1 : HasDerivAt (fun x => Real.log (cosh x)) (tanh J) J := by
    have := (Real.hasDerivAt_cosh J).log (Real.cosh_pos J).ne'
    simpa [Real.tanh_eq_sinh_div_cosh] using this
  have h2 : HasDerivAt (fun x => 1 + p / tanh x) (-(p * (1 - tanh J ^ 2) / tanh J ^ 2)) J := by
    have := (((Real.hasDerivAt_tanh J).fun_inv ht).const_mul p).const_add 1
    refine this.congr_deriv ?_
    field_simp
  have h3 := h2.log hp.ne'
  refine ((h1.sub h3).div_const 2).congr_deriv ?_
  have hq : tanh J + p ≠ 0 := by
    intro h
    have : 1 + p / tanh J = (tanh J + p) / tanh J := by field_simp
    exact hp.ne' (by rw [this, h, zero_div])
  field_simp
  ring

/-- **Addition formula for `log (2 cosh)`**:
`log 2 cosh (a + b) = log 2 cosh a + log cosh b + log (1 + tanh a tanh b)`. -/
theorem log_two_mul_cosh_add (a b : ℝ) :
    Real.log (2 * Real.cosh (a + b)) =
      Real.log (2 * Real.cosh a) + Real.log (Real.cosh b) +
        Real.log (1 + Real.tanh a * Real.tanh b) := by
  have h1 : 0 < 1 + Real.tanh a * Real.tanh b := by
    have : |Real.tanh a * Real.tanh b| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one b).le).trans_lt
        (Real.abs_tanh_lt_one a)
    linarith [(abs_lt.1 this).1]
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have h2 : 2 * Real.cosh (a + b) =
      (2 * Real.cosh a) * Real.cosh b * (1 + Real.tanh a * Real.tanh b) := by
    rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [h2, Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) hcb.ne']

end Real

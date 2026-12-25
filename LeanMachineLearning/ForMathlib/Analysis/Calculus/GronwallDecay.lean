/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential decay from a differential inequality

## Main results

* `gronwall_exponential_decay_Icc`: if `E' ≤ -c E` on `(a, b)`, then
  `E t ≤ E a * exp (-c * (t - a))` on `[a, b]`. It is the case of a constant rate in Tau Ceti's
  `TauCeti.le_mul_exp_integral_of_deriv_le_mul`.
* `gronwallBound_le_mul_exp`: Mathlib's `gronwallBound δ K ε x` is at most
  `(δ + ε * x) * exp (K * x)`.
* `integral_exp_neg_le`: `∫ t in 0..T, exp (-c * t) ≤ c⁻¹` for `0 < c`.
-/

public section

open Set

/-- **Exponential decay from a differential inequality.** If `E` is continuous on `[a, b]` and
`E' ≤ -c E` on `(a, b)`, then `E t ≤ E a * exp (-c * (t - a))` for every `t ∈ [a, b]`. The rate `c`
and the values of `E` may have any sign. -/
theorem gronwall_exponential_decay_Icc {E E' : ℝ → ℝ} {a b c : ℝ} (hEc : ContinuousOn E (Icc a b))
    (hE : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t) (hbound : ∀ t ∈ Ioo a b, E' t ≤ -c * E t) {t : ℝ}
    (ht : t ∈ Icc a b) : E t ≤ E a * Real.exp (-c * (t - a)) := by
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  simpa [mul_comm] using TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
    (hEc.mono (Icc_subset_Icc_right ht.2)) continuousOn_const intervalIntegrable_const
    (fun s hs => hE s (hsub hs)) fun s hs => hbound s (hsub hs)

/-- Mathlib's Grönwall bound is at most `(δ + ε * x) * exp (K * x)` for `0 ≤ K` and `0 ≤ ε`. -/
theorem gronwallBound_le_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  have h : gronwallBound δ K ε x = δ * Real.exp (K * x) + gronwallBound 0 K ε x := by
    rcases hK.eq_or_lt with rfl | hK0
    · simp [gronwallBound_K0]
    · simp [gronwallBound_of_K_ne_0 hK0.ne']
  rw [h, add_mul]
  gcongr
  exact TauCeti.gronwallBound_zero_le_mul_exp hK hε

/-- The integral of `exp (-c * t)` from `0` to any real `T` is at most `c⁻¹`, for `0 < c`. This is
Tau Ceti's `TauCeti.integral_exp_neg_mul_le` with the exponent and the bound written differently. -/
theorem integral_exp_neg_le (c T : ℝ) (hc : 0 < c) :
    ∫ t in (0 : ℝ)..T, Real.exp (-c * t) ≤ c⁻¹ := by
  simpa only [neg_mul, one_div] using TauCeti.integral_exp_neg_mul_le hc T

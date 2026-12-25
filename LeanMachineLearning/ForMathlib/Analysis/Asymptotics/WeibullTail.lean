/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The optimal exponent of a two-sided stretched exponential tail

If a function is bounded above and below by stretched exponentials `exp (-c ρ ^ r)` with the same
exponent `r`, then it satisfies an upper bound of the form `C exp (-(ρ / K) ^ s)` exactly when
`s ≤ r`.

## Main results

* `Real.exists_forall_le_mul_exp_neg_rpow_iff`: the characterization of the admissible exponents.

## References

* No source found. It is the optimality step for sub-Weibull tail parameters, as used by
  M. Vladimirova, J. Verbeek, P. Mesejo, J. Arbel, *Understanding priors in Bayesian neural
  networks at the unit level*, ICML 2019, through moment growth.
-/

public section

open Filter

namespace Real

/-- A function with matching stretched exponential bounds of exponent `r` has an upper bound of
exponent `s` if and only if `s ≤ r`. -/
theorem exists_forall_le_mul_exp_neg_rpow_iff {p : ℝ → ℝ} {r s a A B C₁ : ℝ} (hr : 0 ≤ r)
    (hs : 0 < s) (ha : 0 < a) (hA : 0 < A)
    (hup : ∀ ρ, 0 ≤ ρ → p ρ ≤ C₁ * exp (-(a * ρ ^ r)))
    (hlow : ∀ ρ, 0 ≤ ρ → A * exp (-(B * ρ ^ r)) ≤ p ρ) :
    (∃ C K : ℝ, 0 < K ∧ ∀ ρ, 0 ≤ ρ → p ρ ≤ C * exp (-(ρ / K) ^ s)) ↔ s ≤ r := by
  constructor
  · rintro ⟨C, K, hK, h⟩
    by_contra! hsr
    have hC : 0 < C := by
      have h0 := (hlow 0 le_rfl).trans (h 0 le_rfl)
      exact pos_of_mul_pos_left ((by positivity : (0 : ℝ) < A * exp (-(B * 0 ^ r))).trans_le h0)
        (exp_pos _).le
    set L := (K ^ s)⁻¹ with hL
    have hL0 : 0 < L := by positivity
    have hlim : Tendsto (fun ρ : ℝ => ρ ^ r * (L * ρ ^ (s - r) - B)) atTop atTop := by
      have h1 : Tendsto (fun ρ : ℝ => L * ρ ^ (s - r) - B) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-B)
          ((tendsto_rpow_atTop (sub_pos.2 hsr)).const_mul_atTop hL0)
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [h1.eventually_ge_atTop 0, eventually_ge_atTop (1 : ℝ)] with ρ h0 h1ρ
      exact le_mul_of_one_le_left h0 (one_le_rpow h1ρ hr)
    obtain ⟨ρ, hbig, hρ⟩ := ((hlim.eventually_gt_atTop (log (C / A))).and
      (eventually_gt_atTop (0 : ℝ))).exists
    have hle := (hlow ρ hρ.le).trans (h ρ hρ.le)
    have hpow : ρ ^ r * (L * ρ ^ (s - r) - B) = (ρ / K) ^ s - B * ρ ^ r := by
      rw [div_rpow hρ.le hK.le, mul_sub, mul_left_comm, ← rpow_add hρ, add_sub_cancel, hL]
      ring
    have hlog := log_le_log (by positivity) hle
    rw [log_mul hA.ne' (exp_pos _).ne', log_mul hC.ne' (exp_pos _).ne', log_exp, log_exp] at hlog
    rw [hpow, log_div hC.ne' hA.ne'] at hbig
    linarith
  · intro hsr
    refine ⟨max C₁ 0 * exp a, a ^ (-s⁻¹), by positivity, fun ρ hρ => (hup ρ hρ).trans ?_⟩
    have hK : (ρ / a ^ (-s⁻¹)) ^ s = a * ρ ^ s := by
      rw [div_rpow hρ (by positivity), ← rpow_mul ha.le, neg_mul, inv_mul_cancel₀ hs.ne',
        rpow_neg_one, div_inv_eq_mul, mul_comm]
    have hle : ρ ^ s ≤ 1 + ρ ^ r := by
      rcases le_total ρ 1 with h1 | h1
      · exact (rpow_le_one hρ h1 hs.le).trans (le_add_of_nonneg_right (by positivity))
      · exact (rpow_le_rpow_of_exponent_le h1 hsr).trans (le_add_of_nonneg_left zero_le_one)
    rw [hK, mul_assoc, ← exp_add]
    refine mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le (le_max_right _ _)
    nlinarith

end Real

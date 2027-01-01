/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Real powers: logarithm bound, inversion and change of base

`|log z| ≤ (z ^ a + z ^ (-a)) / a` for `z ≥ 0` and `a > 0`. It is the standard way to see that
`log T` is integrable as soon as both `T ^ a` and `T ^ (-a)` are. For `z` between two positive
numbers `a` and `b`, `|log z| ≤ |log a| + |log b|`. For finite products `m` and `M`,
`M (1 + |log m| + |log M|)` is at most the product of the same expressions for the factors.
A further fact serves to compare powers of the system size: `K / a ^ e ≤ c ^ e K / b ^ e` when
`b ≤ c a`. For natural powers, `exp (n log x) = x ^ n`.
-/

@[expose] public section

namespace Real

/-- `exp (n log x) = x ^ n` for `x > 0` and a natural number `n`. -/
theorem exp_natCast_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) : exp (n * log x) = x ^ n := by
  rw [exp_natCast_mul, exp_log hx]

/-- The logarithms of two multiples of positive numbers by the same factor. -/
theorem one_add_abs_log_mul_add_le {a m M : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : 0 < M) :
    1 + |log (a * m)| + |log (a * M)| ≤ (1 + 2 * |log a|) * (1 + |log m| + |log M|) := by
  rw [log_mul ha.ne' hm.ne', log_mul ha.ne' hM.ne']
  have h0 := mul_nonneg (abs_nonneg (log a)) (add_nonneg (abs_nonneg (log m))
    (abs_nonneg (log M)))
  linarith only [h0, abs_add_le (log a) (log m), abs_add_le (log a) (log M)]

/-- For finite products `m` and `M` of positive numbers, `M (1 + |log m| + |log M|)` is at most the
product of the same expressions for the factors. So it has a finite integral if the factors are
functions of different variables. -/
theorem prod_mul_one_add_abs_log_le {κ : Type*} [Fintype κ] {m M : κ → ℝ} (hm : ∀ k, 0 < m k)
    (hM : ∀ k, 0 < M k) :
    (∏ k, M k) * (1 + |log (∏ k, m k)| + |log (∏ k, M k)|) ≤
      ∏ k, M k * (1 + |log (m k)| + |log (M k)|) := by
  rw [Finset.prod_mul_distrib, log_prod fun k _ => (hm k).ne', log_prod fun k _ => (hM k).ne']
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => (hM k).le)
  have h1 := add_le_add (Finset.abs_sum_le_sum_abs (fun k => log (m k)) Finset.univ)
    (Finset.abs_sum_le_sum_abs (fun k => log (M k)) Finset.univ)
  rw [← Finset.sum_add_distrib] at h1
  simp only [add_assoc]
  exact (add_le_add_right h1 1).trans (Finset.one_add_sum_le_prod _ _ fun k _ => by positivity)

/-- The logarithm of a number between two positive numbers `a` and `b` is at most
`|log a| + |log b|` in absolute value. -/
theorem abs_log_le_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    |log x| ≤ |log a| + |log b| := by
  have h1 := log_le_log ha hx.1
  have h2 := log_le_log (ha.trans_le hx.1) hx.2
  exact abs_le.2 ⟨by linarith [neg_abs_le (log a), abs_nonneg (log b)],
    by linarith [le_abs_self (log b), abs_nonneg (log a)]⟩

/-- `|log z| ≤ (z ^ a + z ^ (-a)) / a` for `z ≥ 0`, `a > 0` (both sides vanish at `z = 0`). -/
theorem abs_log_le_rpow_add_rpow_neg {z a : ℝ} (hz : 0 ≤ z) (ha : 0 < a) :
    |Real.log z| ≤ (z ^ a + z ^ (-a)) / a := by
  rcases hz.eq_or_lt with rfl | hz0
  · simp [Real.zero_rpow ha.ne', Real.zero_rpow (neg_ne_zero.2 ha.ne')]
  have h1 : 0 ≤ z ^ a := Real.rpow_nonneg hz _
  have h2 : 0 ≤ z ^ (-a) := Real.rpow_nonneg hz _
  rcases le_total 1 z with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    exact (Real.log_le_rpow_div hz ha).trans (div_le_div_of_nonneg_right (by linarith) ha.le)
  · rw [abs_of_nonpos (Real.log_nonpos hz h), ← Real.log_inv]
    refine (Real.log_le_rpow_div (inv_nonneg.2 hz) ha).trans
      (div_le_div_of_nonneg_right ?_ ha.le)
    rw [Real.inv_rpow hz, ← Real.rpow_neg hz]
    linarith

/-- Inverting a negative power: `t < x ^ (-a) ↔ x < t ^ (-1 / a)` for `x, t, a > 0`. -/
theorem rpow_neg_lt_iff {x t a : ℝ} (hx : 0 < x) (ht : 0 < t) (ha : 0 < a) :
    t < x ^ (-a) ↔ x < t ^ (-1 / a) := by
  have h1a : -1 / a = -(1 / a) := by ring
  constructor
  · intro h
    have h0 : -1 / a < 0 := by rw [h1a]; have := one_div_pos.2 ha; linarith
    have h1 := Real.rpow_lt_rpow_of_neg ht h h0
    rwa [← Real.rpow_mul hx.le, show -a * (-1 / a) = 1 by field_simp, Real.rpow_one] at h1
  · intro h
    have h1 := Real.rpow_lt_rpow_of_neg hx h (neg_lt_zero.2 ha)
    rwa [← Real.rpow_mul ht.le, show -1 / a * -a = 1 by field_simp, Real.rpow_one] at h1

/-- Decay rates multiply: `a / x ^ p * (b / x ^ r) = a b / x ^ (p + r)` for `x > 0`. -/
theorem div_rpow_mul_div_rpow {x : ℝ} (hx : 0 < x) (a b p r : ℝ) :
    a / x ^ p * (b / x ^ r) = a * b / x ^ (p + r) := by
  rw [div_mul_div_comm, ← Real.rpow_add hx]

/-- Changing the base of a decay rate: `K / a ^ e ≤ c ^ e K / b ^ e` when `b ≤ c a`. -/
theorem div_rpow_le_rpow_mul_div_rpow {a b c e K : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hab : b ≤ c * a) (he : 0 ≤ e) (hK : 0 ≤ K) : K / a ^ e ≤ c ^ e * K / b ^ e := by
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)]
  calc K * b ^ e ≤ K * (c ^ e * a ^ e) := by
        rw [← Real.mul_rpow hc ha.le]
        gcongr
    _ = _ := by ring

/-- Half-integer orders: `x⁻¹ ^ c * (K / x ^ (b / 2)) ≤ K / x ^ (a / 2)` for `x ≥ 1` and natural
numbers with `a ≤ 2 c + b`. -/
theorem inv_pow_mul_div_rpow_half_le {x K : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K) {a b c : ℕ}
    (h : a ≤ 2 * c + b) :
    x⁻¹ ^ c * (K / x ^ ((b : ℝ) / 2)) ≤ K / x ^ ((a : ℝ) / 2) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have h' : (a : ℝ) ≤ 2 * c + b := mod_cast h
  have hc : x⁻¹ ^ c = 1 / x ^ (c : ℝ) := by rw [Real.rpow_natCast, one_div, inv_pow]
  rw [hc, div_rpow_mul_div_rpow hx0, one_mul]
  exact div_le_div_of_nonneg_left hK (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

/-- The order `a^{-(2k+1)/2}` of an error times `a^{-(p-k)}` is `a^{-(2p+1)/2}`. -/
theorem inv_pow_mul_div_rpow_half {a : ℝ} (ha : 0 < a) (b : ℝ) {k p : ℕ} (hk : k ≤ p) :
    a⁻¹ ^ (p - k) * (b / a ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) =
      b / a ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
  have key : a ^ (p - k) * a ^ (((2 * k + 1 : ℕ) : ℝ) / 2) = a ^ (((2 * p + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    push_cast [Nat.cast_sub hk]
    ring
  rw [← key, inv_pow]
  field_simp

/-- **Error propagation for a factorisation into three classes.** -/
theorem abs_sub_prod_le_of_three {X Y Z GP GS GG e₁ e₂ e₃ : ℝ} (h1 : |X - GP * Y| ≤ e₁)
    (h2 : |Y - GS * Z| ≤ e₂) (h3 : |Z - GG| ≤ e₃) :
    |X - GP * GS * GG| ≤ e₁ + |GP| * e₂ + |GP| * |GS| * e₃ := by
  have e : X - GP * GS * GG = (X - GP * Y) + GP * (Y - GS * Z) + GP * GS * (Z - GG) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  gcongr

/-- Three successive approximations with power rates: if `X ≈ G₁ Y`, `Y ≈ G₂ Z` and `Z ≈ G₃`, and
the losses of the rates of the last two are compensated by the decay of `G₁` and `G₂`, then
`X ≈ G₁ G₂ G₃` with the first rate. -/
theorem abs_sub_mul_mul_le_div_rpow {x X Y Z G₁ G₂ G₃ C₁ C₂ C₃ M₁ M₂ e p₁ p₂ e₂ e₃ : ℝ}
    (hx : 0 < x) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (h1 : |X - G₁ * Y| ≤ C₁ / x ^ e)
    (h2 : |Y - G₂ * Z| ≤ C₂ / x ^ e₂) (h3 : |Z - G₃| ≤ C₃ / x ^ e₃)
    (hG₁ : |G₁| ≤ M₁ / x ^ p₁) (hG₂ : |G₂| ≤ M₂ / x ^ p₂)
    (he₂ : p₁ + e₂ = e) (he₃ : p₁ + p₂ + e₃ = e) :
    |X - G₁ * G₂ * G₃| ≤ (C₁ + M₁ * C₂ + M₁ * M₂ * C₃) / x ^ e := by
  have t2 : |G₁| * (C₂ / x ^ e₂) ≤ M₁ * C₂ / x ^ e := by
    refine (mul_le_mul_of_nonneg_right hG₁ (by positivity)).trans_eq ?_
    rw [Real.div_rpow_mul_div_rpow hx, he₂]
  have t3 : |G₁| * |G₂| * (C₃ / x ^ e₃) ≤ M₁ * M₂ * C₃ / x ^ e := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hG₁ hG₂ (abs_nonneg _)
      ((abs_nonneg _).trans hG₁)) (by positivity)).trans_eq ?_
    rw [Real.div_rpow_mul_div_rpow hx, Real.div_rpow_mul_div_rpow hx, he₃]
  rw [add_div, add_div]
  exact (abs_sub_prod_le_of_three h1 h2 h3).trans (add_le_add (add_le_add le_rfl t2) t3)

end Real

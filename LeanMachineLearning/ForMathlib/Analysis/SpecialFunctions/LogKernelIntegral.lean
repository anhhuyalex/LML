/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of `k(y) t / (1 + t y)` and the function `∫₀¹ -log y · t / (1 + t y) dy`

For a nonnegative integrable weight `k` on an interval `[a, b]` with `0 ≤ a`, the function
`t ↦ ∫ y in a..b, k y * (t / (1 + t * y))` is nonnegative, at most `t ∫ k` and Lipschitz with
constant `∫ k` on `[0, ∞)`. Two weights are used for the random assignment problem (Talagrand,
Chapter 7): `k = 1`, which gives `log (1 + t)`, and `k = -log`, which gives
`∫₀¹ -log y · t / (1 + t y) dy = -Li₂(-t)`. The second function describes the energy of one match.

## Main statements

* `abs_div_one_add_mul_sub_le`: `t ↦ t / (1 + t y)` is 1-Lipschitz on `[0, ∞)` for `y ≥ 0`.
* `Real.integral_mul_div_one_add_mul_mem_Icc`, `Real.abs_integral_mul_div_one_add_mul_sub_le`,
  `Real.abs_integral_mul_div_one_add_mul_sub_le_integral_abs` (weight of any sign):
  the bounds for a general weight.
* `Real.integral_neg_log_mul_div_one_add_mul_mem_Icc`,
  `Real.abs_integral_neg_log_mul_div_one_add_mul_sub_le`: the bounds for the weight `-log`.
* `Real.integral_mul_div_one_add_mul_sub_mem_Icc`,
  `Real.integral_neg_log_mul_div_one_add_mul_sub_mem_Icc`: the error of starting the integral at
  `ε`, or at `exp (-γ)`, instead of `0`.
* `Real.mul_integral_inv_sub_mul`: the integral of the inverse of an affine function.
* `Real.integral_div_one_add_mul`: the weight `1` gives `log (1 + t)`.
* `Real.integral_comp_exp_neg_mul_div_one_add`, `Real.integral_mul_exp_neg_mul_div_one_add`: the
  integral of `k a`, or of `γ c`, against the probability `a R / (1 + a R)`, where
  `a = exp (-γ c)` and the cost `c` is uniform on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory Set

/-- For `y ≥ 0` the map `t ↦ t / (1 + t y)` is 1-Lipschitz on the nonnegative elements. -/
theorem abs_div_one_add_mul_sub_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {s t y : 𝕜} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    |t / (1 + t * y) - s / (1 + s * y)| ≤ |t - s| := by
  have h1 : 1 ≤ 1 + t * y := le_add_of_nonneg_right (mul_nonneg ht hy)
  have h2 : 1 ≤ 1 + s * y := le_add_of_nonneg_right (mul_nonneg hs hy)
  rw [div_sub_div _ _ (zero_lt_one.trans_le h1).ne' (zero_lt_one.trans_le h2).ne',
    show t * (1 + s * y) - (1 + t * y) * s = t - s by ring, abs_div]
  refine div_le_self (abs_nonneg _) ?_
  rw [abs_of_pos (mul_pos (zero_lt_one.trans_le h1) (zero_lt_one.trans_le h2))]
  exact one_le_mul_of_one_le_of_one_le h1 h2

namespace Real

section Weight

variable {k : ℝ → ℝ} {a b s t : ℝ}

/-- `y ↦ k y * (t / (1 + t * y))` is integrable on `[a, b]` with `0 ≤ a` if `k` is and `t ≥ 0`. -/
theorem intervalIntegrable_mul_div_one_add_mul (hk : IntervalIntegrable k volume a b)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    IntervalIntegrable (fun y => k y * (t / (1 + t * y))) volume a b := by
  refine hk.mul_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
  rw [uIcc_of_le hab] at hy
  have := mul_nonneg ht (ha.trans hy.1)
  positivity

/-- **Bounds for a general weight.** If `k ≥ 0` on `[a, b]`, `0 ≤ a` and `t ≥ 0`, then
`0 ≤ ∫ y in a..b, k y * (t / (1 + t * y)) ≤ t * ∫ y in a..b, k y`. -/
theorem integral_mul_div_one_add_mul_mem_Icc (hk : IntervalIntegrable k volume a b)
    (hk0 : ∀ y ∈ Icc a b, 0 ≤ k y) (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∫ y in a..b, k y * (t / (1 + t * y)) ∈ Icc 0 (t * ∫ y in a..b, k y) := by
  have h1 : ∀ y ∈ Icc a b, 1 ≤ 1 + t * y := fun y hy =>
    le_add_of_nonneg_right (mul_nonneg ht (ha.trans hy.1))
  refine ⟨intervalIntegral.integral_nonneg hab fun y hy =>
    mul_nonneg (hk0 y hy) (div_nonneg ht (zero_le_one.trans (h1 y hy))), ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_mul_div_one_add_mul hk ha hab ht) (hk.const_mul t) fun y hy => ?_
  rw [mul_comm t (k y)]
  exact mul_le_mul_of_nonneg_left (div_le_self ht (h1 y hy)) (hk0 y hy)

/-- **Lipschitz bound for an integrable weight of any sign.** If `k` is integrable on `[a, b]` and
`0 ≤ a`, then `t ↦ ∫ y in a..b, k y * (t / (1 + t * y))` is Lipschitz on `[0, ∞)` with constant
`∫ |k|`. -/
theorem abs_integral_mul_div_one_add_mul_sub_le_integral_abs (hk : IntervalIntegrable k volume a b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(∫ y in a..b, k y * (t / (1 + t * y))) - ∫ y in a..b, k y * (s / (1 + s * y))| ≤
      (∫ y in a..b, |k y|) * |t - s| := by
  have hIt := intervalIntegrable_mul_div_one_add_mul hk ha hab ht
  have hIs := intervalIntegrable_mul_div_one_add_mul hk ha hab hs
  rw [← intervalIntegral.integral_sub hIt hIs, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hIt.sub hIs).abs (hk.abs.mul_const _) fun y hy => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_div_one_add_mul_sub_le hs ht (ha.trans hy.1))
    (abs_nonneg _)

/-- **Lipschitz bound for a general weight.** If `k ≥ 0` on `[a, b]` and `0 ≤ a`, then
`t ↦ ∫ y in a..b, k y * (t / (1 + t * y))` is Lipschitz on `[0, ∞)` with constant `∫ k`. -/
theorem abs_integral_mul_div_one_add_mul_sub_le (hk : IntervalIntegrable k volume a b)
    (hk0 : ∀ y ∈ Icc a b, 0 ≤ k y) (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(∫ y in a..b, k y * (t / (1 + t * y))) - ∫ y in a..b, k y * (s / (1 + s * y))| ≤
      (∫ y in a..b, k y) * |t - s| := by
  refine (abs_integral_mul_div_one_add_mul_sub_le_integral_abs hk ha hab hs ht).trans_eq ?_
  rw [intervalIntegral.integral_congr fun y hy => abs_of_nonneg (hk0 y (uIcc_of_le hab ▸ hy))]

/-- **The error of a cut, general weight.** If `k ≥ 0` on `[0, 1]`, `0 ≤ ε ≤ 1` and `t ≥ 0`, then
replacing the lower limit `0` by `ε` lowers `∫ y in 0..1, k y * (t / (1 + t * y))` by at most
`t ∫ y in 0..ε, k y`. -/
theorem integral_mul_div_one_add_mul_sub_mem_Icc {ε : ℝ} (hk : IntervalIntegrable k volume 0 1)
    (hk0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ k y) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ht : 0 ≤ t) :
    (∫ y in (0 : ℝ)..1, k y * (t / (1 + t * y))) - ∫ y in ε..1, k y * (t / (1 + t * y)) ∈
      Icc 0 (t * ∫ y in (0 : ℝ)..ε, k y) := by
  have hk₁ : IntervalIntegrable k volume 0 ε := hk.mono_set (by
    rw [uIcc_of_le hε, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hε1)
  have hk₂ : IntervalIntegrable k volume ε 1 := hk.mono_set (by
    rw [uIcc_of_le hε1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hε)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_div_one_add_mul hk₁ le_rfl hε ht)
    (intervalIntegrable_mul_div_one_add_mul hk₂ hε hε1 ht), add_sub_cancel_right]
  exact integral_mul_div_one_add_mul_mem_Icc hk₁ (fun y hy => hk0 y ⟨hy.1, hy.2.trans hε1⟩)
    le_rfl hε ht

end Weight

/-- `∫₀^b -log y dy = b (1 - log b)`. -/
theorem integral_neg_log_zero_left (b : ℝ) : ∫ y in (0 : ℝ)..b, -log y = b * (1 - log b) := by
  rw [intervalIntegral.integral_neg, integral_log]
  simp only [zero_mul]
  ring

/-- **The integral of the inverse of an affine function** with the slope `c` and the value `A` at
the right end `v`. -/
theorem mul_integral_inv_sub_mul {A c u v : ℝ} (hA : 0 < A) (hu : 0 < A - c * (v - u)) :
    c * ∫ t in u..v, (A - c * (v - t))⁻¹ = log (A / (A - c * (v - u))) := by
  have h := intervalIntegral.mul_integral_comp_add_mul (a := u) (b := v)
    (f := fun x : ℝ => x⁻¹) c (A - c * v)
  have e1 (t : ℝ) : A - c * v + c * t = A - c * (v - t) := by ring
  have e2 : A - c * (v - v) = A := by ring
  simpa only [e1, e2, integral_inv_of_pos hu hA] using h

/-- For the weight `1`: `∫ y in a..1, t / (1 + t * y) = log (1 + t) - log (1 + t * a)`. -/
theorem integral_div_one_add_mul {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫ y in a..1, t / (1 + t * y) = log (1 + t) - log (1 + t * a) := by
  have e (y : ℝ) : 1 + t - t * (1 - y) = 1 + t * y := by ring
  have h := mul_integral_inv_sub_mul (A := 1 + t) (c := t) (u := a) (v := 1) (by positivity)
    (by rw [e]; positivity)
  simp only [e] at h
  simp only [div_eq_mul_inv t, intervalIntegral.integral_const_mul]
  rw [h, log_div (by positivity) (by positivity)]

section NegLog

variable {a s t γ : ℝ}

private lemma neg_log_nonneg_of_mem_Icc {a y : ℝ} (ha : 0 ≤ a) (hy : y ∈ Icc a 1) : 0 ≤ -log y :=
  neg_nonneg.2 (log_nonpos (ha.trans hy.1) hy.2)

private lemma integral_neg_log_le_one (ha : 0 ≤ a) (ha1 : a ≤ 1) : ∫ y in a..1, -log y ≤ 1 := by
  have h : (∫ y in a..1, -log y) = 1 - a * (1 - log a) := by
    rw [intervalIntegral.integral_neg, integral_log, log_one]
    ring
  rw [h, sub_le_self_iff]
  exact mul_nonneg ha (by linarith [log_nonpos ha ha1])

/-- For `0 ≤ a ≤ 1` and `t ≥ 0`: `0 ≤ ∫ y in a..1, -log y * (t / (1 + t * y)) ≤ t`. -/
theorem integral_neg_log_mul_div_one_add_mul_mem_Icc (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t) :
    ∫ y in a..1, -log y * (t / (1 + t * y)) ∈ Icc 0 t := by
  have h := integral_mul_div_one_add_mul_mem_Icc (k := fun y => -log y)
    intervalIntegral.intervalIntegrable_log'.neg (fun _ hy => neg_log_nonneg_of_mem_Icc ha hy)
    ha ha1 ht
  exact ⟨h.1, h.2.trans (mul_le_of_le_one_right ht (integral_neg_log_le_one ha ha1))⟩

/-- For `0 ≤ a ≤ 1` the function `t ↦ ∫ y in a..1, -log y * (t / (1 + t * y))` is 1-Lipschitz on
`[0, ∞)`. -/
theorem abs_integral_neg_log_mul_div_one_add_mul_sub_le (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    |(∫ y in a..1, -log y * (t / (1 + t * y))) - ∫ y in a..1, -log y * (s / (1 + s * y))| ≤
      |t - s| :=
  (abs_integral_mul_div_one_add_mul_sub_le (k := fun y => -log y)
    intervalIntegral.intervalIntegrable_log'.neg (fun _ hy => neg_log_nonneg_of_mem_Icc ha hy)
    ha ha1 hs ht).trans
    (mul_le_of_le_one_left (abs_nonneg _) (integral_neg_log_le_one ha ha1))

/-- **The error of the cut at `exp (-γ)`.** For `γ, t ≥ 0`, replacing the lower limit `0` by
`exp (-γ)` lowers `∫ y in 0..1, -log y * (t / (1 + t * y))` by at most `t (1 + γ) exp (-γ)`. -/
theorem integral_neg_log_mul_div_one_add_mul_sub_mem_Icc (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ y in (0 : ℝ)..1, -log y * (t / (1 + t * y))) -
      ∫ y in exp (-γ)..1, -log y * (t / (1 + t * y)) ∈ Icc 0 (t * ((1 + γ) * exp (-γ))) := by
  have h := integral_mul_div_one_add_mul_sub_mem_Icc (k := fun y => -log y)
    intervalIntegral.intervalIntegrable_log'.neg (fun _ hy => neg_log_nonneg_of_mem_Icc le_rfl hy)
    (exp_pos (-γ)).le (exp_le_one_iff.2 (neg_nonpos.2 hγ)) ht
  rwa [integral_neg_log_zero_left, log_exp, sub_neg_eq_add, mul_comm (exp (-γ))] at h

end NegLog

section Substitution

variable {γ R : ℝ}

/-- **The substitution `y = exp (-γ c)`** for a cost `c` uniform on `[0, 1]`. -/
theorem integral_comp_exp_neg_mul_mul_exp_neg {F : ℝ → ℝ} (hγ : 0 < γ)
    (hF : ContinuousOn F (Icc (exp (-γ)) 1)) :
    ∫ c in (0 : ℝ)..1, F (exp (-(γ * c))) * exp (-(γ * c)) =
      γ⁻¹ * ∫ y in exp (-γ)..1, F y := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
    (f := fun c => exp (-(γ * c))) (f' := fun c => -(γ * exp (-(γ * c)))) (g := F)
    (fun x _ => by
      have := ((hasDerivAt_id x).const_mul γ).neg.exp
      simpa [mul_comm] using this) (by fun_prop) (hF.mono ?_)
  · simp only [mul_zero, neg_zero, exp_zero, mul_one, Function.comp_apply] at hsub
    rw [intervalIntegral.integral_symm (a := (1 : ℝ)) (b := exp (-γ)), ← hsub,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun c _ => ?_
    have := hγ.ne'
    field_simp
  · rintro y ⟨c, hc, rfl⟩
    rw [uIcc_of_le zero_le_one] at hc
    exact ⟨exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_right hγ.le hc.2)),
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ.le hc.1))⟩

/-- **One uniform cost against its Gibbs probability, general weight.** If `a = exp (-γ c)` is the
weight of a cost `c` uniform on `[0, 1]`, then the integral of `k a` against `a R / (1 + a R)` is
`γ⁻¹ ∫ y in exp (-γ)..1, k y * (R / (1 + R * y))`. -/
theorem integral_comp_exp_neg_mul_div_one_add {k : ℝ → ℝ} (hγ : 0 < γ) (hR : 0 ≤ R)
    (hk : ContinuousOn k (Icc (exp (-γ)) 1)) :
    ∫ c in (0 : ℝ)..1, k (exp (-(γ * c))) *
        (exp (-(γ * c)) * R / (1 + exp (-(γ * c)) * R)) =
      γ⁻¹ * ∫ y in exp (-γ)..1, k y * (R / (1 + R * y)) := by
  rw [← integral_comp_exp_neg_mul_mul_exp_neg hγ (F := fun y => k y * (R / (1 + R * y)))]
  · refine intervalIntegral.integral_congr fun c _ => ?_
    ring
  · refine hk.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
    have := mul_nonneg hR ((exp_pos _).le.trans hy.1)
    positivity

/-- **The mean energy of one match.** If `a = exp (-γ c)` is the weight of a cost `c` uniform on
`[0, 1]`, the integral of `γ c` against `a R / (1 + a R)` is
`γ⁻¹ ∫ y in exp (-γ)..1, -log y * (R / (1 + R * y))`. -/
theorem integral_mul_exp_neg_mul_div_one_add (hγ : 0 < γ) (hR : 0 ≤ R) :
    ∫ c in (0 : ℝ)..1, γ * c * (exp (-(γ * c)) * R / (1 + exp (-(γ * c)) * R)) =
      γ⁻¹ * ∫ y in exp (-γ)..1, -log y * (R / (1 + R * y)) := by
  have hlog : ContinuousOn (fun y => -log y) (Icc (exp (-γ)) 1) :=
    (continuousOn_log.mono fun _ hy => ((exp_pos _).trans_le (mem_Icc.1 hy).1).ne').neg
  rw [← integral_comp_exp_neg_mul_div_one_add hγ hR hlog]
  simp only [log_exp, neg_neg]

end Substitution

end Real

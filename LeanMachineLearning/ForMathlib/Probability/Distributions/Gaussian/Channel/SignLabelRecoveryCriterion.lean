/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignLabelFreeEntropy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Numerics.Interval.CdfMulLogCdf
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshHalfLine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.VarianceComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# A finite criterion for exact recovery from labels without noise

`ProbabilityTheory.glmRSFreeEntropy_sign_label_le` asks for an inequality at every overlap
`q < 1`. In the variable `t = √q / √(1 - q) ∈ [0, ∞)` it compares two functions of one variable.

* The entropy of a random sign observed at the signal-to-noise ratio `r`, which is
  `S(r) = log 2 + 𝔼 log cosh (r + √r Z) - r`. It is at most `exp (-r / 2)`.
* The mean entropy of a label, `H(t) = -2 𝔼 Φ(t Z) log Φ(t Z)`. It is nonincreasing in `t`, because
  more of the field is known, and `t H(t)` is nondecreasing.

The inequality at `t` is `S(r) + r / (2 (1 + t²)) ≤ α H(t)` for some `r ≥ 0`. By the two
monotonicity properties, bounds for `H` at finitely many points and for `S` at finitely many points
are enough, and the last point also controls all larger `t`.

## Main results

* `ProbabilityTheory.antitoneOn_mul_integral_cdf_mul_log_cdf` and
  `ProbabilityTheory.monotoneOn_integral_cdf_mul_log_cdf`: the two monotonicity properties.
* `ProbabilityTheory.log_two_add_integral_log_cosh_sub_le_exp`: the bound for large `r`.
* `ProbabilityTheory.exists_sign_label_le_of_mem_Icc_left`,
  `ProbabilityTheory.exists_sign_label_le_of_mem_Icc_right` and
  `ProbabilityTheory.exists_sign_label_le_of_six_le`: the inequality on an interval on the left and
  on the right of a point where `H` is known, and on `[6, ∞)`.
-/

public section

open MeasureTheory Real Set
open TauCeti.Probability (rademacherMeasure)

namespace ProbabilityTheory

/-- The mean entropy of a label is nonincreasing in the signal-to-noise ratio `t` of the known part
of the field: `t ↦ 𝔼 Φ(t Z) log Φ(t Z)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_integral_cdf_mul_log_cdf :
    MonotoneOn (fun t : ℝ => ∫ v, cdf (gaussianReal 0 1) (t * v) *
      log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1) (Ici 0) := by
  have hm := monotoneOn_outputFreeEntropy (ν := .count) (c := 1) (m := fun _ => 0) (M := fun _ => 1)
    (f := fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then (1 : ℝ) else 0)
    (fun y => .ite ((Measurable.ite measurableSet_Ici measurable_const measurable_const)
      (measurableSet_singleton y)) measurable_const measurable_const) (fun _ => le_rfl)
    (fun y s => by split_ifs <;> simp) fun q _ => .of_finite
  have hq {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / (1 + t ^ 2) ∈ Ico (0 : ℝ) 1 ∧
      √(t ^ 2 / (1 + t ^ 2)) / √(1 - t ^ 2 / (1 + t ^ 2)) = t := by
    have h : 0 < 1 + t ^ 2 := by positivity
    have e : 1 - t ^ 2 / (1 + t ^ 2) = 1 / (1 + t ^ 2) := by field_simp; ring
    refine ⟨⟨by positivity, (div_lt_one h).2 (by linarith)⟩, ?_⟩
    rw [e, ← sqrt_div (by positivity), div_div_div_cancel_right₀ h.ne']
    rw [div_one, sqrt_sq ht]
  intro s hs t ht hst
  have h := hm ⟨(hq hs).1.1, (hq hs).1.2.le⟩ ⟨(hq ht).1.1, (hq ht).1.2.le⟩ (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hs hst 2])
  rw [outputFreeEntropy_sign_label (hq hs).1, outputFreeEntropy_sign_label (hq ht).1, (hq hs).2,
    (hq ht).2] at h
  exact le_of_mul_le_mul_left h two_pos

/-- The function `t ↦ t 𝔼 Φ(t Z) log Φ(t Z)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_mul_integral_cdf_mul_log_cdf :
    AntitoneOn (fun t : ℝ => t * ∫ v, cdf (gaussianReal 0 1) (t * v) *
      log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1) (Ici 0) := by
  intro s hs t _ hst
  have h := mul_integral_comp_mul_gaussianReal_le
    (f := fun x => -(cdf (gaussianReal 0 1) x * log (cdf (gaussianReal 0 1) x)))
    (fun x => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (cdf_nonneg _ _)
      (log_nonpos (cdf_nonneg _ _) (cdf_le_one _ _)))) hs hst (integrable_cdf_mul_log_cdf t).neg
  simpa only [integral_neg, mul_neg, neg_le_neg_iff] using h

/-- The entropy of a random sign observed at the signal-to-noise ratio `r` is at most
`exp (-r / 2)`. -/
theorem log_two_add_integral_log_cosh_sub_le_exp {r : ℝ} (hr : 0 ≤ r) :
    log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r ≤ exp (-(r / 2)) := by
  have hc := integrable_log_two_mul_cosh_mul_add_gaussianReal √r r
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hl : Integrable (fun z : ℝ => √r * z + r) (gaussianReal 0 1) :=
    (hz.const_mul _).add (integrable_const _)
  have hk : Integrable (fun z => log (cosh (√r * z + r))) (gaussianReal 0 1) :=
    (hc.sub (integrable_const (log 2))).congr (.of_forall fun z => by
      rw [Pi.sub_apply, log_two_mul_cosh, add_sub_cancel_left])
  have hs : Integrable (fun z => log (2 * cosh (√r * z + r)) - (√r * z + r)) (gaussianReal 0 1) :=
    hc.sub hl
  have e1 : log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r =
      ∫ z, log (1 + exp (-(2 * (√r * z + r)))) ∂gaussianReal 0 1 := by
    simp_rw [log_one_add_exp_neg_two_mul]
    rw [integral_sub hc hl, integral_add (hz.const_mul _) (integrable_const _)]
    rw [integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ]
    simp_rw [log_two_mul_cosh]
    rw [integral_add (integrable_const _) hk, integral_const, probReal_univ]
    simp [add_comm]
  have e2 : ∫ z, exp (-√r * z) ∂gaussianReal 0 1 = exp (r / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-√r)
    simpa [mgf, sq_sqrt hr] using h
  have hi : Integrable (fun z => exp (-√r * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  rw [e1]
  calc ∫ z, log (1 + exp (-(2 * (√r * z + r)))) ∂gaussianReal 0 1
      ≤ ∫ z, exp (-r) * exp (-√r * z) ∂gaussianReal 0 1 := by
        refine integral_mono (by simpa only [log_one_add_exp_neg_two_mul] using hs)
          (hi.const_mul _) fun z => ?_
        rw [← exp_add, show exp (-(2 * (√r * z + r))) = exp (-r + -√r * z) ^ 2 by
          rw [← exp_natCast_mul]; congr 1; push_cast; ring]
        set y := exp (-r + -√r * z)
        have hy : 0 < y := exp_pos _
        rw [log_le_iff_le_exp (by positivity)]
        have h3 := sum_le_exp_of_nonneg hy.le 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
        norm_num at h3
        nlinarith [mul_nonneg hy.le (sq_nonneg (y - 3 / 2))]
    _ = exp (-(r / 2)) := by
        rw [integral_const_mul, e2, ← exp_add]
        congr 1
        ring

/-- **The criterion in the variable `t = √q / √(1 - q)`.** If for every `t ≥ 0` there is an `r ≥ 0`
such that the entropy of a random sign at the signal-to-noise ratio `r`, plus `r / (2 (1 + t²))`, is
at most `α` times the mean entropy of a label, then the replica-symmetric free entropy is at most
`-log 2`. -/
theorem glmRSFreeEntropy_sign_label_le_of_forall {α : ℝ} (hα : 0 ≤ α) (h : ∀ t, 0 ≤ t → ∃ r, 0 ≤ r ∧
    log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r + r / (2 * (1 + t ^ 2)) ≤
      -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1))) :
    glmRSFreeEntropy rademacherMeasure .count
      (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) α ≤ -log 2 := by
  refine glmRSFreeEntropy_sign_label_le hα fun q hq => ?_
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  obtain ⟨r, hr, h1⟩ := h (√q / √(1 - q)) (by positivity)
  refine ⟨r, hr, ?_⟩
  have e : r / (2 * (1 + (√q / √(1 - q)) ^ 2)) = r * (1 - q) / 2 := by
    rw [div_pow, sq_sqrt hq.1, sq_sqrt hq1.le]
    field_simp
    ring
  rwa [e] at h1

section Intervals
variable {α s h a b t r : ℝ}

/-- **The inequality on the left of a point.** Let `s` bound the entropy of a random sign at the
signal-to-noise ratio `r` from above, and let `h` bound the mean entropy of a label at `b` from
below. If the inequality holds with the value of `r / (2 (1 + t²))` at `a`, then it holds on
`[a, b]`. -/
theorem exists_sign_label_le_of_mem_Icc_left (hα : 0 ≤ α) (ha : 0 ≤ a) (ht : t ∈ Icc a b)
    (hr : 0 ≤ r) (hs : log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r ≤ s)
    (hh : h ≤ -(2 * ∫ v, cdf (gaussianReal 0 1) (b * v) *
      log (cdf (gaussianReal 0 1) (b * v)) ∂gaussianReal 0 1))
    (hle : s + r / (2 * (1 + a ^ 2)) ≤ α * h) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have h1 := monotoneOn_integral_cdf_mul_log_cdf (ha.trans ht.1) (ha.trans (ht.1.trans ht.2)) ht.2
  have h2 : r / (2 * (1 + t ^ 2)) ≤ r / (2 * (1 + a ^ 2)) := by
    have := pow_le_pow_left₀ ha ht.1 2
    gcongr
  beta_reduce at h1
  have h3 := mul_le_mul_of_nonneg_left (hh.trans (neg_le_neg
    (mul_le_mul_of_nonneg_left h1 zero_le_two))) hα
  refine ⟨r, hr, ?_⟩
  linarith

/-- On the right of a point `d`, the mean entropy of a label at `t` is at least `d / t` times its
value at `d`. So the inequality at `t` follows from `t` times its left side being at most
`α d h`. -/
theorem sign_label_le_of_mul_le {d : ℝ} (hα : 0 ≤ α) (hd : 0 ≤ d) (hdt : d ≤ t) (ht : 0 < t)
    (hh : h ≤ -(2 * ∫ v, cdf (gaussianReal 0 1) (d * v) *
      log (cdf (gaussianReal 0 1) (d * v)) ∂gaussianReal 0 1))
    (hle : t * s ≤ α * (d * h)) :
    s ≤ -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
      log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have h1 := antitoneOn_mul_integral_cdf_mul_log_cdf hd ht.le hdt
  beta_reduce at h1
  refine le_of_mul_le_mul_left ?_ ht
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hd) hα
  have h4 := mul_le_mul_of_nonneg_left h1 hα
  linarith

/-- **The inequality on the right of a point.** Let `s` bound the entropy of a random sign at the
signal-to-noise ratio `r` from above, and let `h` bound the mean entropy of a label at `d ≤ a` from
below. Multiplied by `t (1 + t²)`, the inequality is one between polynomials of degree at most
three. It holds on `[a, b]` if it holds at `a` and at `b` and if `α d h ≤ s (2 a + b)`. -/
theorem exists_sign_label_le_of_mem_Icc_right {d : ℝ} (hα : 0 ≤ α) (hd : 0 ≤ d) (hda : d ≤ a)
    (ha : 0 < a) (ht : t ∈ Icc a b) (hr : 0 ≤ r)
    (hs : log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r ≤ s) (hs0 : 0 ≤ s)
    (hh : h ≤ -(2 * ∫ v, cdf (gaussianReal 0 1) (d * v) *
      log (cdf (gaussianReal 0 1) (d * v)) ∂gaussianReal 0 1))
    (hle_a : a * (s * (1 + a ^ 2) + r / 2) ≤ α * (d * h) * (1 + a ^ 2))
    (hle_b : b * (s * (1 + b ^ 2) + r / 2) ≤ α * (d * h) * (1 + b ^ 2))
    (hc : α * (d * h) ≤ s * (2 * a + b)) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have ht0 := ha.trans_le ht.1
  refine ⟨r, hr, le_trans (by gcongr) (sign_label_le_of_mul_le (s := s + r / (2 * (1 + t ^ 2)))
    hα hd (hda.trans ht.1) ht0 hh ?_)⟩
  set c := α * (d * h)
  have key : t * (s * (1 + t ^ 2) + r / 2) ≤ c * (1 + t ^ 2) := by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact hle_a
    have hab : 0 < b - a := sub_pos.2 (h1.trans_le ht.2)
    refine le_of_mul_le_mul_left ?_ hab
    have hc' : c ≤ s * (t + a + b) := hc.trans (by gcongr; linarith)
    have k1 := mul_le_mul_of_nonneg_left hle_a (sub_nonneg.2 ht.2)
    have k2 := mul_le_mul_of_nonneg_left hle_b (sub_nonneg.2 ht.1)
    have k3 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)) hab.le)
      (sub_nonneg.2 hc')
    linear_combination k1 + k2 + k3
  have h2 : 0 < 1 + t ^ 2 := by positivity
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) key) h2
  field_simp

/-- **The inequality for `t ≥ 6`,** from a bound for the mean entropy of a label at one point
`d ≤ 6`. Here `r = 2 log (1 + t²)`. -/
theorem exists_sign_label_le_of_six_le {d : ℝ} (hα : 0 ≤ α) (hd : 0 ≤ d) (hd6 : d ≤ 6)
    (ht : 6 ≤ t) (hh : h ≤ -(2 * ∫ v, cdf (gaussianReal 0 1) (d * v) *
      log (cdf (gaussianReal 0 1) (d * v)) ∂gaussianReal 0 1))
    (hc : 39 / 50 ≤ α * (d * h)) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(α * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have h2 : 0 < 1 + t ^ 2 := by positivity
  have hr : 0 ≤ 2 * log (1 + t ^ 2) :=
    mul_nonneg zero_le_two (log_nonneg (by linarith [sq_nonneg t]))
  refine ⟨_, hr, sign_label_le_of_mul_le hα hd (hd6.trans ht) (by linarith) hh (le_trans ?_ hc)⟩
  have h3 := log_two_add_integral_log_cosh_sub_le_exp hr
  rw [mul_div_cancel_left₀ _ two_ne_zero, exp_neg, exp_log h2] at h3
  -- the logarithm is at most `log 37 + 2 (t / 6 - 1)`
  have h4 : log (1 + t ^ 2) ≤ 363 / 100 + 2 * (t / 6 - 1) := by
    have e : 1 + t ^ 2 ≤ 2 ^ 5 * (37 / 32) * (t / 6) ^ 2 := by nlinarith
    have k1 := log_le_log h2 e
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow] at k1
    have k2 := log_le_sub_one_of_pos (show (0 : ℝ) < 37 / 32 by norm_num)
    have k3 := log_le_sub_one_of_pos (show 0 < t / 6 by positivity)
    push_cast at k1
    linarith [log_two_lt_d9]
  have h5 : t * (1 + log (1 + t ^ 2)) ≤ 39 / 50 * (1 + t ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ t by linarith)]
  calc t * (log 2 + ∫ z, log (cosh (2 * log (1 + t ^ 2) + √(2 * log (1 + t ^ 2)) * z))
        ∂gaussianReal 0 1 - 2 * log (1 + t ^ 2) + 2 * log (1 + t ^ 2) / (2 * (1 + t ^ 2)))
      ≤ t * ((1 + t ^ 2)⁻¹ + 2 * log (1 + t ^ 2) / (2 * (1 + t ^ 2))) := by gcongr
    _ = t * (1 + log (1 + t ^ 2)) / (1 + t ^ 2) := by field_simp
    _ ≤ 39 / 50 := (div_le_iff₀ h2).2 h5

end Intervals

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LabelEntropyCertificateLeft
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LabelEntropyCertificateMiddle
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.LabelEntropyCertificateRight
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignEntropyCertificateLeft
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignEntropyCertificateRight
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignLabelRecoveryCriterion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact recovery from labels without noise, with `5 / 4` examples per weight

The weights are random signs, and the labels are the signs of Gaussian fields. For `α ≥ 5 / 4`
examples per weight the replica-symmetric free entropy is at most `-log 2`, which is the value for
weights that are known exactly.

The proof evaluates the criterion of `SignLabelRecoveryCriterion.lean`. It uses certified bounds for
the mean entropy of a label at `23` points and for the entropy of a random sign at `13` points. The
point with the number `p` of the first kind is `t = p / 256`, and the point with the number `m` of
the second kind is `r = (m / 16)²`.

## Main results

* `ProbabilityTheory.glmRSFreeEntropy_sign_label_le_neg_log_two`: the bound for `α ≥ 5 / 4`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395. The
  threshold is given there as a numerical value, about `1.249`.
-/

public section

open MeasureTheory Real Set
open TauCeti.Probability (rademacherMeasure)

namespace ProbabilityTheory

/-- The entropy of a random sign without any observation is `log 2 < 726818 / 2²⁰`. -/
private theorem sign_entropy_zero_le :
    log 2 + ∫ z, log (cosh ((((0 : ℕ) : ℝ) / 16) ^ 2 + √((((0 : ℕ) : ℝ) / 16) ^ 2) * z))
      ∂gaussianReal 0 1 - (((0 : ℕ) : ℝ) / 16) ^ 2 ≤
        ((726818 : ℤ) : ℝ) / 2 ^ 20 - (((0 : ℕ) : ℝ) / 16) ^ 2 := by
  simp only [CharP.cast_eq_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sqrt_zero, zero_mul, add_zero, cosh_zero, log_one, integral_zero, sub_zero]
  norm_num
  linarith [log_two_lt_d9]

/-- A bound `I ≤ u / 2²⁰` as a lower bound for `-2 I`. -/
private theorem neg_two_mul_div_le_of_le {I : ℝ} {u : ℤ} (h : I ≤ u / 2 ^ 20) :
    -(2 * (u / 2 ^ 20)) ≤ -(2 * I) := by linarith

/-- **One step of the covering argument.** The mean entropy of a label is known at `d / 256`, and
the entropy of a random sign at `(m / 16)²` and `(n / 16)²`. The first value of `r` is used on
`[a / 256, d / 256]` and the second one on `[d / 256, b / 256]`. -/
private theorem exists_sign_label_le_step {a b d m n : ℕ} {u v w : ℤ} {t : ℝ}
    (hH : ∫ v, cdf (gaussianReal 0 1) (d / 256 * v) *
      log (cdf (gaussianReal 0 1) (d / 256 * v)) ∂gaussianReal 0 1 ≤ u / 2 ^ 20)
    (hm : log 2 + ∫ z, log (cosh ((m / 16) ^ 2 + √((m / 16) ^ 2) * z)) ∂gaussianReal 0 1 -
      (m / 16) ^ 2 ≤ v / 2 ^ 20 - (m / 16) ^ 2)
    (hn : log 2 + ∫ z, log (cosh ((n / 16) ^ 2 + √((n / 16) ^ 2) * z)) ∂gaussianReal 0 1 -
      (n / 16) ^ 2 ≤ w / 2 ^ 20 - (n / 16) ^ 2)
    (h : (v / 2 ^ 20 - (m / 16) ^ 2 + (m / 16) ^ 2 / (2 * (1 + (a / 256) ^ 2)) ≤
        (5 / 4 * -(2 * ((u : ℝ) / 2 ^ 20)) : ℝ) ∧ 0 < (d : ℝ) ∧
          0 ≤ (w / 2 ^ 20 - (n / 16) ^ 2 : ℝ)) ∧
      d / 256 * ((w / 2 ^ 20 - (n / 16) ^ 2) * (1 + (d / 256) ^ 2) + (n / 16) ^ 2 / 2) ≤
        (5 / 4 * (d / 256 * -(2 * ((u : ℝ) / 2 ^ 20))) * (1 + (d / 256) ^ 2) : ℝ) ∧
      b / 256 * ((w / 2 ^ 20 - (n / 16) ^ 2) * (1 + (b / 256) ^ 2) + (n / 16) ^ 2 / 2) ≤
        (5 / 4 * (d / 256 * -(2 * ((u : ℝ) / 2 ^ 20))) * (1 + (b / 256) ^ 2) : ℝ) ∧
      5 / 4 * (d / 256 * -(2 * ((u : ℝ) / 2 ^ 20))) ≤
        ((w / 2 ^ 20 - (n / 16) ^ 2) * (2 * (d / 256) + b / 256) : ℝ))
    (ht : t ∈ Icc (a / 256 : ℝ) (b / 256)) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(5 / 4 * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  obtain ⟨⟨h1, hd, hw⟩, h2, h3, h4⟩ := h
  have hH' := neg_two_mul_div_le_of_le hH
  rcases le_total t (d / 256) with h | h
  · exact exists_sign_label_le_of_mem_Icc_left (by norm_num) (by positivity) ⟨ht.1, h⟩
      (by positivity) hm hH' h1
  · exact exists_sign_label_le_of_mem_Icc_right (by norm_num) (by positivity) le_rfl (by positivity)
      ⟨h, ht.2⟩ (by positivity) hn hw hH' h2 h3 h4

/-- The inequality of the criterion for `α = 5 / 4` and `t ∈ [0, 349 / 256]`. -/
private theorem exists_sign_label_le_left {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 349 / 256) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(5 / 4 * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have S₁ := log_two_add_integral_log_cosh_sub_le_table_left
  have S₂ := log_two_add_integral_log_cosh_sub_le_table_right
  have H := integral_cdf_mul_log_cdf_le_table_left
  rcases le_total t (217 / 256) with h | h0
  · exact exists_sign_label_le_step (a := 0) (H (199, -291281, 4, -64, 128) (by simp))
      sign_entropy_zero_le (S₁ (12, 1084731) (by simp)) (by norm_num) ⟨by simpa using h0, h⟩
  rcases le_total t (261 / 256) with h | h0
  · exact exists_sign_label_le_step (H (247, -266597, 4, -64, 128) (by simp))
      (S₁ (13, 1156574) (by simp)) (S₁ (15, 1325037) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (288 / 256) with h | h0
  · exact exists_sign_label_le_step (H (277, -251993, 4, -63, 127) (by simp))
      (S₁ (15, 1325037) (by simp)) (S₁ (16, 1422211) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (307 / 256) with h | h0
  · exact exists_sign_label_le_step (H (298, -242268, 4, -59, 123) (by simp))
      (S₁ (16, 1422211) (by simp)) (S₁ (17, 1528327) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (321 / 256) with h | h0
  · exact exists_sign_label_le_step (H (314, -235156, 4, -56, 120) (by simp))
      (S₁ (17, 1528327) (by simp)) (S₁ (17, 1528327) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (332 / 256) with h | h0
  · exact exists_sign_label_le_step (H (326, -229995, 4, -54, 118) (by simp))
      (S₁ (18, 1643578) (by simp)) (S₁ (18, 1643578) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (341 / 256) with h | h0
  · exact exists_sign_label_le_step (H (336, -225807, 4, -52, 116) (by simp))
      (S₁ (18, 1643578) (by simp)) (S₁ (18, 1643578) (by simp)) (by norm_num) ⟨h0, h⟩
  exact exists_sign_label_le_step (H (344, -222532, 4, -51, 115) (by simp))
    (S₁ (18, 1643578) (by simp)) (S₂ (19, 1768125) (by simp)) (by norm_num) ⟨h0, ht⟩

/-- The inequality of the criterion for `α = 5 / 4` and `t ∈ [349 / 256, 398 / 256]`. -/
private theorem exists_sign_label_le_middle {t : ℝ} (h0 : 349 / 256 ≤ t) (ht : t ≤ 398 / 256) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(5 / 4 * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have S₂ := log_two_add_integral_log_cosh_sub_le_table_right
  have H := integral_cdf_mul_log_cdf_le_table_middle
  rcases le_total t (356 / 256) with h | h0
  · exact exists_sign_label_le_step (H (352, -219322, 4, -50, 114) (by simp))
      (S₂ (19, 1768125) (by simp)) (S₂ (19, 1768125) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (362 / 256) with h | h0
  · exact exists_sign_label_le_step (H (358, -216958, 4, -49, 113) (by simp))
      (S₂ (19, 1768125) (by simp)) (S₂ (19, 1768125) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (368 / 256) with h | h0
  · exact exists_sign_label_le_step (H (364, -214630, 4, -48, 112) (by simp))
      (S₂ (19, 1768125) (by simp)) (S₂ (19, 1768125) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (374 / 256) with h | h0
  · exact exists_sign_label_le_step (H (370, -212338, 4, -47, 111) (by simp))
      (S₂ (19, 1768125) (by simp)) (S₂ (20, 1902097) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (380 / 256) with h | h0
  · exact exists_sign_label_le_step (H (376, -210082, 4, -46, 110) (by simp))
      (S₂ (20, 1902097) (by simp)) (S₂ (20, 1902097) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (386 / 256) with h | h0
  · exact exists_sign_label_le_step (H (382, -207861, 4, -46, 110) (by simp))
      (S₂ (20, 1902097) (by simp)) (S₂ (20, 1902097) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (392 / 256) with h | h0
  · exact exists_sign_label_le_step (H (388, -205676, 4, -45, 109) (by simp))
      (S₂ (20, 1902097) (by simp)) (S₂ (20, 1902097) (by simp)) (by norm_num) ⟨h0, h⟩
  exact exists_sign_label_le_step (H (394, -203525, 4, -44, 108) (by simp))
    (S₂ (20, 1902097) (by simp)) (S₂ (20, 1902097) (by simp)) (by norm_num) ⟨h0, ht⟩

/-- The inequality of the criterion for `α = 5 / 4` and `t ∈ [398 / 256, ∞)`. -/
private theorem exists_sign_label_le_right {t : ℝ} (h0 : 398 / 256 ≤ t) :
    ∃ r, 0 ≤ r ∧ log 2 + ∫ z, log (cosh (r + √r * z)) ∂gaussianReal 0 1 - r +
      r / (2 * (1 + t ^ 2)) ≤ -(5 / 4 * (2 * ∫ v, cdf (gaussianReal 0 1) (t * v) *
        log (cdf (gaussianReal 0 1) (t * v)) ∂gaussianReal 0 1)) := by
  have S₂ := log_two_add_integral_log_cosh_sub_le_table_right
  have H := integral_cdf_mul_log_cdf_le_table_right
  rcases le_total t (405 / 256) with h | h0
  · exact exists_sign_label_le_step (H (400, -201408, 4, -44, 108) (by simp))
      (S₂ (20, 1902097) (by simp)) (S₂ (21, 2045593) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (413 / 256) with h | h0
  · exact exists_sign_label_le_step (H (407, -198982, 4, -43, 107) (by simp))
      (S₂ (21, 2045593) (by simp)) (S₂ (21, 2045593) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (422 / 256) with h | h0
  · exact exists_sign_label_le_step (H (415, -196264, 4, -42, 106) (by simp))
      (S₂ (21, 2045593) (by simp)) (S₂ (21, 2045593) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (435 / 256) with h | h0
  · exact exists_sign_label_le_step (H (425, -192947, 4, -41, 105) (by simp))
      (S₂ (21, 2045593) (by simp)) (S₂ (22, 2198685) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (453 / 256) with h | h0
  · exact exists_sign_label_le_step (H (438, -188767, 4, -40, 104) (by simp))
      (S₂ (22, 2198685) (by simp)) (S₂ (22, 2198685) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (488 / 256) with h | h0
  · exact exists_sign_label_le_step (H (458, -182617, 4, -38, 102) (by simp))
      (S₂ (22, 2198685) (by simp)) (S₂ (23, 2361418) (by simp)) (by norm_num) ⟨h0, h⟩
  rcases le_total t (782 / 256) with h | h0
  · exact exists_sign_label_le_step (H (497, -171638, 5, -70, 198) (by simp))
      (S₂ (23, 2361418) (by simp)) (S₂ (26, 2907586) (by simp)) (by norm_num) ⟨h0, h⟩
  have H' := neg_two_mul_div_le_of_le (H (497, -171638, 5, -70, 198) (by simp))
  rcases le_total t 6 with h | h0
  · exact exists_sign_label_le_of_mem_Icc_right (d := 497 / 256) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨h0, h⟩ (by positivity) (S₂ (30, 3770081) (by simp)) (by norm_num)
      H' (by norm_num) (by norm_num) (by norm_num)
  · exact exists_sign_label_le_of_six_le (d := 497 / 256) (by norm_num) (by norm_num)
      (by norm_num) h0 H' (by norm_num)

/-- **Exact recovery in the replica-symmetric formula.** The weights are random signs, the labels
are the signs of Gaussian fields, and there are `α ≥ 5 / 4` examples per weight. Then the
replica-symmetric free entropy is at most `-log 2`, the value for weights that are known exactly. -/
theorem glmRSFreeEntropy_sign_label_le_neg_log_two {α : ℝ} (hα : 5 / 4 ≤ α) :
    glmRSFreeEntropy rademacherMeasure .count
      (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) α ≤ -log 2 := by
  refine glmRSFreeEntropy_sign_label_le_of_forall (by linarith) fun t ht => ?_
  obtain ⟨r, hr, h⟩ := (le_total t (349 / 256)).elim (exists_sign_label_le_left ht) fun h0 =>
    (le_total t (398 / 256)).elim (exists_sign_label_le_middle h0) exists_sign_label_le_right
  refine ⟨r, hr, h.trans (neg_le_neg ?_)⟩
  have hI : ∫ v, cdf (gaussianReal 0 1) (t * v) * log (cdf (gaussianReal 0 1) (t * v))
      ∂gaussianReal 0 1 ≤ 0 := integral_nonpos fun v =>
    mul_nonpos_of_nonneg_of_nonpos (cdf_nonneg _ _) (log_nonpos (cdf_nonneg _ _) (cdf_le_one _ _))
  exact mul_le_mul_of_nonpos_right hα (by linarith)

end ProbabilityTheory

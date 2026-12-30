/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Quantile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Isoperimetric inequalities and concentration

An isoperimetric inequality says that the `ε`-neighbourhood of every set of measure at least `1 / 2`
has measure at least `1 - α ε`. This is equivalent to the bound `α t` for the probability that a
`1`-Lipschitz function exceeds its median by at least `t`, for any function `α`.

For Gaussian tails `C exp (-t² / (2 c))`, tail bounds about the median and tail bounds about the
mean are equivalent, up to the constants. This holds for every random variable.

## Main results

* `MeasureTheory.forall_measureReal_compl_thickening_le_iff`: isoperimetry and concentration of
  Lipschitz functions about a median.
* `MeasureTheory.le_integral_add_of_measureReal_le_sub_le` and
  `MeasureTheory.measureReal_integral_add_le_le_of_median`: from a median to the mean.
* `MeasureTheory.le_add_sqrt_of_measureReal_le_sub_le` and
  `MeasureTheory.measureReal_median_add_le_le_of_integral`: from the mean to a median.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.2.
-/

open Metric Real Set

public section

namespace MeasureTheory

section Isoperimetry

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Isoperimetric inequalities are concentration inequalities.** The complement of the open
`ε`-neighbourhood of every measurable set of measure at least `1 / 2` has measure at most `α ε` for
all `ε > 0`, if and only if every `1`-Lipschitz function is at least `m + t` with probability at
most `α t` for all `t > 0`, whenever it is at most `m` with probability at least `1 / 2`. -/
theorem forall_measureReal_compl_thickening_le_iff [IsFiniteMeasure μ] {α : ℝ → ℝ} :
    (∀ A, MeasurableSet A → 1 / 2 ≤ μ.real A → ∀ ε, 0 < ε → μ.real (thickening ε A)ᶜ ≤ α ε) ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → ∀ m, 1 / 2 ≤ μ.real {x | f x ≤ m} →
        ∀ t, 0 < t → μ.real {x | m + t ≤ f x} ≤ α t := by
  refine ⟨fun h f hf m hm t ht ↦ ?_, fun h A _ hA ε hε ↦ ?_⟩
  · refine (measureReal_mono ?_).trans
      (h _ (measurableSet_le hf.continuous.measurable measurable_const) hm t ht)
    intro x hx hxt
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxt
    have h1 := (le_abs_self _).trans (hf.dist_le_mul x y)
    simp only [mem_ofPred_eq, NNReal.coe_one, one_mul] at hx hy h1
    linarith
  · have hne : A.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by norm_num [h0] at hA
    refine (measureReal_mono fun x hx ↦ ?_).trans (h (infDist · A) (lipschitz_infDist_pt A) 0
      (hA.trans (measureReal_mono fun x hx ↦ (infDist_zero_of_mem hx).le)) ε hε)
    simpa [mem_thickening_iff_infDist_lt hne] using hx

end Isoperimetry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {a c m t C : ℝ}

/-- **The mean is not much smaller than a median.** If `X ≤ m - t` has probability at most
`C exp (-t² / (2 c))` for all `t > 0`, then `m ≤ E X + C √(π c / 2)`. The number `m` need not be a
median. -/
theorem le_integral_add_of_measureReal_le_sub_le (hX : Integrable X μ) (hc : 0 < c)
    (h : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c))) :
    m ≤ ∫ ω, X ω ∂μ + C * √(π * c / 2) := by
  have hpos : Integrable (fun ω ↦ max (m - X ω) 0) μ := ((integrable_const m).sub hX).pos_part
  have hexp : IntegrableOn (fun t ↦ C * exp (-(1 / (2 * c)) * t ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul C).integrableOn
  have h1 : ∫ ω, max (m - X ω) 0 ∂μ ≤ C * √(π * c / 2) := by
    rw [hpos.integral_eq_integral_meas_le (ae_of_all _ fun ω ↦ le_max_right _ _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg) hexp
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_))).trans_eq ?_
    · refine (measureReal_mono fun ω hω ↦ ?_).trans ((h t ht).trans_eq ?_)
      · have := (le_max_iff.1 hω).resolve_right ht.not_ge
        simp only [mem_ofPred_eq]
        linarith
      · ring_nf
    · rw [integral_const_mul, integral_gaussian_Ioi]
      have h2 : π * c / 2 = π / (1 / (2 * c)) / 2 ^ 2 := by
        field
      rw [h2, sqrt_div (x := π / (1 / (2 * c))) (by positivity), sqrt_sq zero_le_two]
  have h2 : m - ∫ ω, X ω ∂μ ≤ ∫ ω, max (m - X ω) 0 ∂μ := by
    have h3 : ∫ ω, (m - X ω) ∂μ = m - ∫ ω, X ω ∂μ := by
      rw [integral_sub (integrable_const _) hX, integral_const, probReal_univ, one_smul]
    rw [← h3]
    exact integral_mono ((integrable_const m).sub hX) hpos fun ω ↦ le_max_left _ _
  linarith

omit [IsProbabilityMeasure μ] in
/-- A random variable with Gaussian tails on both sides of a number `m` is integrable. -/
theorem integrable_of_gaussian_tails [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hc : 0 < c) (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | m + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) :
    Integrable X μ := by
  obtain ⟨hi, -⟩ := integral_exp_mul_sq_le_of_measureReal_abs_ge_le (hX.sub_const m)
    (c := 1 / (4 * c)) (b := 1 / (2 * c)) (C := 2 * C) (by positivity) (by gcongr; norm_num)
    fun t ht ↦ by
      calc μ.real {ω | t ≤ |X ω - m|}
          ≤ μ.real ({ω | X ω ≤ m - t} ∪ {ω | m + t ≤ X ω}) := measureReal_mono fun ω hω ↦ by
            simp only [mem_ofPred_eq] at hω
            rcases le_abs.1 hω with h | h
            · exact Or.inr (by simp only [mem_ofPred_eq]; linarith)
            · exact Or.inl (by simp only [mem_ofPred_eq]; linarith)
        _ ≤ C * exp (-t ^ 2 / (2 * c)) + C * exp (-t ^ 2 / (2 * c)) :=
            (measureReal_union_le _ _).trans (add_le_add (hl t ht) (hu t ht))
        _ = 2 * C * exp (-(1 / (2 * c) * t ^ 2)) := by ring_nf
  have h1 : Integrable (fun ω ↦ X ω - m) μ :=
    ((integrable_const 1).add (hi.const_mul (4 * c))).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      have h2 := add_one_le_exp (1 / (4 * c) * (X ω - m) ^ 2)
      have h3 : 4 * c * (1 / (4 * c) * (X ω - m) ^ 2) = (X ω - m) ^ 2 := by field
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * c)
      simp only [Pi.add_apply, norm_eq_abs]
      nlinarith [sq_abs (X ω - m), sq_nonneg (|X ω - m| - 1)])
  simpa only [Pi.add_def, sub_add_cancel] using h1.add (integrable_const m)

/-- **From a median to the mean.** If `X` has the tail bounds `C exp (-t² / (2 c))` on both sides of
a number `m`, then `X` is at least `E X + t` with probability at most
`exp (π C² / 4) exp (-t² / (8 c))`. -/
theorem measureReal_integral_add_le_le_of_median (hX : AEMeasurable X μ) (hc : 0 < c)
    (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ m - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | m + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω, X ω ∂μ + t ≤ X ω} ≤ exp (C ^ 2 * π / 4) * exp (-t ^ 2 / (8 * c)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hu 1 one_pos)) (exp_pos _)
  have hm := le_integral_add_of_measureReal_le_sub_le
    (integrable_of_gaussian_tails hX hc hl hu) hc hl
  set s := C * √(π * c / 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ^ 2 = C ^ 2 * π / 2 * c := by
    rw [hs, mul_pow, sq_sqrt (by positivity)]
    ring
  rw [← exp_add]
  rcases le_or_gt t s with hts | hts
  · refine measureReal_le_one.trans (one_le_exp ?_)
    have : t ^ 2 / (8 * c) ≤ C ^ 2 * π / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ ht hts 2, sq_nonneg s]
    rw [neg_div]
    linarith
  · have hC1 : C ≤ exp (C ^ 2 * π / 6) :=
      (by linarith [add_one_le_exp (C - 1)] : C ≤ exp (C - 1)).trans
        (exp_le_exp.2 (by nlinarith [pi_gt_three, sq_nonneg (C - 2), sq_nonneg C]))
    refine (measureReal_mono ?_).trans ((hu (t - s) (sub_pos.2 hts)).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      linarith
    · refine (mul_le_mul_of_nonneg_right hC1 (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      have h1 : C ^ 2 * π / 4 + -t ^ 2 / (8 * c) - (C ^ 2 * π / 6 + -(t - s) ^ 2 / (2 * c)) =
          (3 / 8 * (t - 4 / 3 * s) ^ 2 + (C ^ 2 * π / 2 * c - s ^ 2) / 6) / c := by
        field
      rw [hs2, sub_self, zero_div, add_zero] at h1
      have h2 : 0 ≤ 3 / 8 * (t - 4 / 3 * s) ^ 2 / c := by positivity
      linarith

omit [IsProbabilityMeasure μ] in
/-- **The mean is not much larger than a median.** If `X ≤ m` has probability at least `1 / 2`, and
`X ≤ a - t` has probability at most `C exp (-t² / (2 c))` for all `t > 0`, then
`a ≤ m + √(2 c log (2 C))`. The number `a` need not be the mean. -/
theorem le_add_sqrt_of_measureReal_le_sub_le (hc : 0 < c) (hm : 1 / 2 ≤ μ.real {ω | X ω ≤ m})
    (h : ∀ t, 0 < t → μ.real {ω | X ω ≤ a - t} ≤ C * exp (-t ^ 2 / (2 * c))) :
    a ≤ m + √(2 * c * log (2 * C)) := by
  rcases le_or_gt a m with ham | ham
  · linarith [sqrt_nonneg (2 * c * log (2 * C))]
  have h1 := hm.trans (by simpa only [sub_sub_cancel] using h (a - m) (sub_pos.2 ham))
  rw [← sub_le_iff_le_add', mul_comm 2 C]
  simpa only [div_div_eq_mul_div, div_one] using
    le_sqrt_two_mul_log_of_le_mul_exp hc one_half_pos h1

/-- **From the mean to a median.** If `X ≤ m` has probability at least `1 / 2`, and `X` has the tail
bounds `C exp (-t² / (2 c))` on both sides of a number `a`, for example of its mean, then `X` is at
least `m + t` with probability at most `2 C exp (-t² / (8 c))`. -/
theorem measureReal_median_add_le_le_of_integral (hc : 0 < c)
    (hm : 1 / 2 ≤ μ.real {ω | X ω ≤ m})
    (hl : ∀ t, 0 < t → μ.real {ω | X ω ≤ a - t} ≤ C * exp (-t ^ 2 / (2 * c)))
    (hu : ∀ t, 0 < t → μ.real {ω | a + t ≤ X ω} ≤ C * exp (-t ^ 2 / (2 * c))) (ht : 0 < t) :
    μ.real {ω | m + t ≤ X ω} ≤ 2 * C * exp (-t ^ 2 / (8 * c)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hu 1 one_pos)) (exp_pos _)
  have ham := le_add_sqrt_of_measureReal_le_sub_le hc hm hl
  set b := √(2 * c * log (2 * C)) with hb
  rcases le_or_gt (2 * b) t with hbt | hbt
  · refine (measureReal_mono ?_).trans ((hu (t / 2) (half_pos ht)).trans ?_)
    · intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      linarith
    · rw [show -(t / 2) ^ 2 / (2 * c) = -t ^ 2 / (8 * c) by field]
      nlinarith [mul_nonneg hC (exp_pos (-t ^ 2 / (8 * c))).le]
  · have hlog : 0 < 2 * c * log (2 * C) := sqrt_pos.1 (by linarith)
    have hC0 : 0 < 2 * C := by
      refine lt_of_le_of_ne (by positivity) fun h0 ↦ ?_
      rw [← h0, log_zero, mul_zero] at hlog
      exact lt_irrefl _ hlog
    refine measureReal_le_one.trans ?_
    have h1 : t ^ 2 / (8 * c) ≤ log (2 * C) := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ ht.le hbt.le 2
      rw [mul_pow, hb, sq_sqrt hlog.le] at this
      linarith
    calc (1 : ℝ) = 2 * C * exp (-log (2 * C)) := by
          rw [exp_neg, exp_log hC0, mul_inv_cancel₀ hC0.ne']
      _ ≤ _ := by
          rw [neg_div]
          gcongr

end MeasureTheory

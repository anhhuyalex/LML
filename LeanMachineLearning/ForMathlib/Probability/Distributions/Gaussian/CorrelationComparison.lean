/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Standard Gaussian pairs with nearby correlations

Let `z` and `y` be independent standard Gaussian variables. The pair `(z, s z + √(1 - s ^ 2) y)` is
a standard Gaussian pair with the correlation `s`. This file compares the laws of the pairs for two
correlations `r` and `s` on a bounded set. If both numbers are at most `L` in absolute value, the
ratio of the densities is at most a constant times `exp (C L ^ 2 |r - s|)`. So the laws are
comparable as long as `L ^ 2 |r - s|` is bounded. No integrability of the test functions is needed.

For `N` patterns the fields have the size `√(log N)`, and the overlap of two configurations of `N`
signs is a multiple of `2 / N` up to a shift. So the comparison holds for all overlaps at a distance
`O(1 / log N)`.

## Main results

* `ProbabilityTheory.gaussianReal_map_correlated`: the conditional law of the second variable.
* `ProbabilityTheory.abs_sq_sub_mul_div_sub_le`: the difference of the exponents.
* `ProbabilityTheory.restrict_gaussianReal_mul_le_smul`: the conditional laws given `z`.
* `ProbabilityTheory.setLIntegral_correlated_gaussian_le`: the laws of the pairs, with a parameter.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **The conditional law** of the second variable of a standard Gaussian pair with the correlation
`s`, given that the first variable is `z`. -/
theorem gaussianReal_map_correlated (s z : ℝ) :
    (gaussianReal 0 1).map (fun y => s * z + √(1 - s ^ 2) * y) =
      gaussianReal (s * z) (1 - s ^ 2).toNNReal := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt']

/-- **The difference of the exponents** of the conditional densities of a standard Gaussian pair for
two correlations `r` and `s` with `r ^ 2, s ^ 2 ≤ 1 - c`, at a point `(z, w)` with `|z|, |w| ≤ L`.
-/
theorem abs_sq_sub_mul_div_sub_le {r s z w L c : ℝ} (hc : 0 < c) (hr : c ≤ 1 - r ^ 2)
    (hs : c ≤ 1 - s ^ 2) (hz : |z| ≤ L) (hw : |w| ≤ L) :
    |(w - s * z) ^ 2 / (2 * (1 - s ^ 2)) - (w - r * z) ^ 2 / (2 * (1 - r ^ 2))| ≤
      4 * L ^ 2 * |s - r| / c ^ 2 := by
  have hs0 : 0 < 1 - s ^ 2 := hc.trans_le hs
  have hr0 : 0 < 1 - r ^ 2 := hc.trans_le hr
  have hL : 0 ≤ L := (abs_nonneg z).trans hz
  have e : (w - s * z) ^ 2 / (2 * (1 - s ^ 2)) - (w - r * z) ^ 2 / (2 * (1 - r ^ 2)) =
      (s - r) * ((w ^ 2 + z ^ 2) * (s + r) / 2 - z * w * (1 + r * s)) /
        ((1 - s ^ 2) * (1 - r ^ 2)) := by
    field_simp
    ring
  have h1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h2 : |r| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h3 : w ^ 2 ≤ L ^ 2 := sq_le_sq.2 (hw.trans (le_abs_self L))
  have h4 : z ^ 2 ≤ L ^ 2 := sq_le_sq.2 (hz.trans (le_abs_self L))
  have h5 : |(w ^ 2 + z ^ 2) * (s + r) / 2| ≤ 2 * L ^ 2 := by
    have : |s + r| ≤ 2 := (abs_add_le s r).trans (by linarith)
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 + z ^ 2), abs_two]
    nlinarith [mul_le_mul (by linarith : w ^ 2 + z ^ 2 ≤ 2 * L ^ 2) this (abs_nonneg _)
      (by positivity)]
  have h6 : |z * w * (1 + r * s)| ≤ 2 * L ^ 2 := by
    have h7 : |z * w| ≤ L ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hz hw (abs_nonneg _) hL
    have h8 : |1 + r * s| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      linarith [(mul_le_mul h2 h1 (abs_nonneg s) zero_le_one).trans_eq (one_mul 1)]
    rw [abs_mul]
    linarith [mul_le_mul h7 h8 (abs_nonneg _) (by positivity)]
  have h9 : c ^ 2 ≤ (1 - s ^ 2) * (1 - r ^ 2) := by
    rw [sq]
    exact mul_le_mul hs hr hc.le hs0.le
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hs0 hr0)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) h9
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)

/-- **The densities of the conditional laws** for two correlations `r` and `s` at a point `(z, w)`
with `|z|, |w| ≤ L`. -/
theorem gaussianPDFReal_mul_le {r s z w L c : ℝ} (hc : 0 < c) (hr : c ≤ 1 - r ^ 2)
    (hs : c ≤ 1 - s ^ 2) (hz : |z| ≤ L) (hw : |w| ≤ L) :
    gaussianPDFReal (r * z) (1 - r ^ 2).toNNReal w ≤
      (√c)⁻¹ * Real.exp (4 * L ^ 2 * |s - r| / c ^ 2) *
        gaussianPDFReal (s * z) (1 - s ^ 2).toNNReal w := by
  have hs0 : 0 < 1 - s ^ 2 := hc.trans_le hs
  have hr0 : 0 < 1 - r ^ 2 := hc.trans_le hr
  have h1 : (√(2 * Real.pi * (1 - r ^ 2)))⁻¹ ≤ (√c)⁻¹ * (√(2 * Real.pi * (1 - s ^ 2)))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul hc.le]
    refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
    have : c * (1 - s ^ 2) ≤ 1 - r ^ 2 :=
      (mul_le_of_le_one_right hc.le (by nlinarith [sq_nonneg s])).trans hr
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * Real.pi)]
  have h2 := (abs_le.1 (abs_sq_sub_mul_div_sub_le hc hr hs hz hw)).2
  have h3 : Real.exp (-(w - r * z) ^ 2 / (2 * (1 - r ^ 2))) ≤
      Real.exp (4 * L ^ 2 * |s - r| / c ^ 2) * Real.exp (-(w - s * z) ^ 2 / (2 * (1 - s ^ 2))) := by
    rw [← Real.exp_add, neg_div, neg_div]
    exact Real.exp_le_exp.2 (by linarith)
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hs0.le, Real.coe_toNNReal _ hr0.le]
  calc _ ≤ (√c)⁻¹ * (√(2 * Real.pi * (1 - s ^ 2)))⁻¹ * (Real.exp (4 * L ^ 2 * |s - r| / c ^ 2) *
        Real.exp (-(w - s * z) ^ 2 / (2 * (1 - s ^ 2)))) := by gcongr
    _ = _ := by ring

/-- **The conditional laws for two correlations.** On `[-L, L]` the conditional law of the second
variable given `z ∈ [-L, L]` for the correlation `r` is at most a constant times the one for `s`. -/
theorem restrict_gaussianReal_mul_le_smul {r s z L c : ℝ} (hc : 0 < c) (hr : c ≤ 1 - r ^ 2)
    (hs : c ≤ 1 - s ^ 2) (hz : |z| ≤ L) :
    (gaussianReal (r * z) (1 - r ^ 2).toNNReal).restrict (Icc (-L) L) ≤
      ENNReal.ofReal ((√c)⁻¹ * Real.exp (4 * L ^ 2 * |s - r| / c ^ 2)) •
        gaussianReal (s * z) (1 - s ^ 2).toNNReal := by
  have hs0 : (1 - s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (hc.trans_le hs)).ne'
  have hr0 : (1 - r ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (hc.trans_le hr)).ne'
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, gaussianReal_apply _ hr0, smul_apply, smul_eq_mul]
  rw [gaussianReal_apply _ hs0, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  refine (setLIntegral_mono (by fun_prop) fun w hw => ?_).trans
    (lintegral_mono_set inter_subset_left)
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_mul_le hc hr hs hz (abs_le.2 hw.2))

/-- **Standard Gaussian pairs with nearby correlations.** Let `h ≥ 0` be measurable, with a
parameter `θ` of any law `ν`. Let `r ^ 2, s ^ 2 ≤ 1 - c` with `c > 0`. The integral of `h` over the
pairs with the correlation `r` for which both variables are in `[-L, L]` is at most `c ^ (-1 / 2)
exp (4 L ^ 2 |s - r| / c ^ 2)` times the integral of `h` for the correlation `s`. -/
theorem setLIntegral_correlated_gaussian_le {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {r s L c : ℝ} (hc : 0 < c) (hr : c ≤ 1 - r ^ 2) (hs : c ≤ 1 - s ^ 2)
    {h : (Θ × ℝ) × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in {p | |p.1.2| ≤ L ∧ |r * p.1.2 + √(1 - r ^ 2) * p.2| ≤ L},
        h (p.1, r * p.1.2 + √(1 - r ^ 2) * p.2)
          ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) ≤
      ENNReal.ofReal ((√c)⁻¹ * Real.exp (4 * L ^ 2 * |s - r| / c ^ 2)) *
        ∫⁻ p, h (p.1, s * p.1.2 + √(1 - s ^ 2) * p.2)
          ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) := by
  have hm (t : ℝ) : Measurable fun p : (Θ × ℝ) × ℝ => h (p.1, t * p.1.2 + √(1 - t ^ 2) * p.2) := by
    fun_prop
  have hS : MeasurableSet
      {p : (Θ × ℝ) × ℝ | |p.1.2| ≤ L ∧ |r * p.1.2 + √(1 - r ^ 2) * p.2| ≤ L} := by
    refine MeasurableSet.inter (s₁ := {p : (Θ × ℝ) × ℝ | |p.1.2| ≤ L})
      (s₂ := {p : (Θ × ℝ) × ℝ | |r * p.1.2 + √(1 - r ^ 2) * p.2| ≤ L}) ?_ ?_
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_indicator hS, lintegral_prod _ ((hm r).indicator hS).aemeasurable,
    lintegral_prod _ (hm s).aemeasurable, ← lintegral_const_mul _ (hm s).lintegral_prod_right']
  refine lintegral_mono fun q => ?_
  by_cases hq : |q.2| ≤ L
  · have hhq : Measurable fun w => h (q, w) := by fun_prop
    have e (t : ℝ) : ∫⁻ w, h (q, w) ∂gaussianReal (t * q.2) (1 - t ^ 2).toNNReal =
        ∫⁻ y, h (q, t * q.2 + √(1 - t ^ 2) * y) ∂gaussianReal 0 1 := by
      rw [← gaussianReal_map_correlated, lintegral_map hhq (by fun_prop)]
    have e' : ∫⁻ y, {p : (Θ × ℝ) × ℝ | |p.1.2| ≤ L ∧ |r * p.1.2 + √(1 - r ^ 2) * p.2| ≤ L}.indicator
        (fun p => h (p.1, r * p.1.2 + √(1 - r ^ 2) * p.2)) (q, y) ∂gaussianReal 0 1 =
          ∫⁻ w in Icc (-L) L, h (q, w) ∂gaussianReal (r * q.2) (1 - r ^ 2).toNNReal := by
      rw [← lintegral_indicator measurableSet_Icc, ← gaussianReal_map_correlated,
        lintegral_map (hhq.indicator measurableSet_Icc) (by fun_prop)]
      refine lintegral_congr fun y => ?_
      simp only [indicator, mem_ofPred_eq, hq, true_and, mem_Icc, ← abs_le]
    rw [e', ← e s]
    exact (lintegral_mono' (restrict_gaussianReal_mul_le_smul hc hr hs hq) le_rfl).trans_eq
      (lintegral_smul_measure _ _)
  · simp [indicator, hq]

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalities

/-!
# Convexity of powers of the `Lᵖ` norm in the reciprocal exponent

The logarithm of `‖f‖_{1/s}` is a convex function of `s`, so every power `‖f‖_{1/s} ^ q` with
`q ≥ 0` is convex too. The slope of this function from the point `1 / p` is monotone. So
`(‖f‖_p ^ q - ‖f‖_r ^ q) / (1 / r - 1 / p)` is nondecreasing in `r ∈ (0, p)`. For `p = q = 2` this
is the quotient in the family of inequalities of Latała and Oleszkiewicz, which connects the
Poincaré inequality (`r = 1`) with the logarithmic Sobolev inequality (`r → 2`).

## Main results

* `MeasureTheory.convexOn_lpNorm_inv_rpow`: the convexity.
* `MeasureTheory.monotoneOn_lpNorm_rpow_sub_div`: the monotonicity of the quotient.
* `MeasureTheory.monotoneOn_integral_sq_sub_rpow_integral_div`: the case `p = q = 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 14.3.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace MeasureTheory

variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup F] {f : Ω → F}

/-- **Powers of the `Lᵖ` norm are convex in `1 / p`:** `s ↦ ‖f‖_{1/s} ^ q` is convex on every
convex set of positive numbers where the norms are finite. -/
theorem convexOn_lpNorm_inv_rpow {S : Set ℝ} (hS : Convex ℝ S) (hS0 : ∀ s ∈ S, 0 < s)
    (hf : ∀ s ∈ S, MemLp f (ENNReal.ofReal s⁻¹) μ) {q : ℝ} (hq : 0 ≤ q) :
    ConvexOn ℝ S fun s ↦ lpNorm f (ENNReal.ofReal s⁻¹) μ ^ q := by
  refine ⟨hS, fun s hs t ht a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hinv {s : ℝ} (hs : 0 < s) : (ENNReal.ofReal s⁻¹)⁻¹ = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 hs), inv_inv]
  have hst := hS0 _ (hS hs ht ha hb hab)
  have h := lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow (p := ENNReal.ofReal ((1 - b) • s + b • t)⁻¹)
    (hf s hs) (hf t ht) ⟨hb, by linarith⟩ (by
      rw [hinv hst, hinv (hS0 s hs), hinv (hS0 t ht), ← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha (hS0 s hs).le)
          (mul_nonneg hb (hS0 t ht).le)]
      rfl)
  refine (rpow_le_rpow lpNorm_nonneg h hq).trans ?_
  rw [mul_rpow (rpow_nonneg lpNorm_nonneg _) (rpow_nonneg lpNorm_nonneg _),
    ← rpow_mul lpNorm_nonneg, ← rpow_mul lpNorm_nonneg]
  rw [mul_comm (1 - b), mul_comm b, rpow_mul lpNorm_nonneg, rpow_mul lpNorm_nonneg]
  exact geom_mean_le_arith_mean2_weighted ha hb (rpow_nonneg lpNorm_nonneg _)
    (rpow_nonneg lpNorm_nonneg _) hab

/-- **Monotonicity of a normalized difference of `Lᵖ` norms:** for `f ∈ Lᵖ` of a finite measure and
`q ≥ 0`, the quotient `(‖f‖_p ^ q - ‖f‖_r ^ q) / (1 / r - 1 / p)` is nondecreasing in `r ∈ (0, p)`.
-/
theorem monotoneOn_lpNorm_rpow_sub_div [IsFiniteMeasure μ] {p : ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) {q : ℝ} (hq : 0 ≤ q) :
    MonotoneOn (fun r ↦ (lpNorm f (ENNReal.ofReal p) μ ^ q - lpNorm f (ENNReal.ofReal r) μ ^ q) /
      (r⁻¹ - p⁻¹)) (Ioo 0 p) := by
  intro r hr t ht hrt
  have hp : 0 < p := hr.1.trans hr.2
  have hc := convexOn_lpNorm_inv_rpow (f := f) (μ := μ) (convex_Ici p⁻¹)
    (fun s hs ↦ (inv_pos.2 hp).trans_le hs) (fun s hs ↦ hf.mono_exponent
      (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ hp hs))) hq
  have hm {s : ℝ} (hs : s ∈ Ioo 0 p) : p⁻¹ < s⁻¹ := (inv_lt_inv₀ hp hs.1).2 hs.2
  have h := hc.secant_mono (a := p⁻¹) self_mem_Ici (hm ht).le (hm hr).le (hm ht).ne' (hm hr).ne'
    ((inv_le_inv₀ ht.1 hr.1).2 hrt)
  simp only [inv_inv] at h
  have e (s : ℝ) : (lpNorm f (ENNReal.ofReal p) μ ^ q - lpNorm f (ENNReal.ofReal s) μ ^ q) /
      (s⁻¹ - p⁻¹) = -((lpNorm f (ENNReal.ofReal s) μ ^ q - lpNorm f (ENNReal.ofReal p) μ ^ q) /
      (s⁻¹ - p⁻¹)) := by rw [← neg_div, neg_sub]
  dsimp only
  rw [e, e]
  exact neg_le_neg h

/-- **A family of `Φ`-entropies** (Boucheron, Lugosi and Massart, Exercise 14.3): for `f ∈ L²` of a
finite measure, `2 r (∫ ‖f‖² - (∫ ‖f‖ ^ r) ^ (2 / r)) / (2 - r)` is nondecreasing in `r ∈ (0, 2)`.
The book states this for a probability measure and `r ∈ [1, 2)`. -/
theorem monotoneOn_integral_sq_sub_rpow_integral_div [IsFiniteMeasure μ] (hf : MemLp f 2 μ) :
    MonotoneOn (fun r ↦ 2 * r * (∫ x, ‖f x‖ ^ 2 ∂μ - (∫ x, ‖f x‖ ^ r ∂μ) ^ (2 / r)) / (2 - r))
      (Ioo 0 2) := by
  rw [← ENNReal.ofReal_ofNat] at hf
  refine (monotoneOn_lpNorm_rpow_sub_div hf zero_le_two).congr fun r hr ↦ ?_
  have hp := (ENNReal.ofReal_pos.2 hr.1).ne'
  have h2 : 2 - r ≠ 0 := (sub_pos.2 hr.2).ne'
  have hr0 := hr.1.ne'
  have e : lpNorm f (ENNReal.ofReal r) μ ^ (2 : ℝ) = (∫ x, ‖f x‖ ^ r ∂μ) ^ (2 / r) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.1.le, ← rpow_mul (by positivity), inv_mul_eq_div]
  dsimp only
  rw [e, ENNReal.ofReal_ofNat, rpow_ofNat,
    sq_lpNorm_two_eq_integral_norm_sq hf.aestronglyMeasurable]
  field_simp

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfIntegralMax
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrictConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Uniqueness of the minimizer for a quadratic function

For the function `b y² / 2` the value of a monotone path `q` is `(b / 2) ∫ 1 / D(t) dt` over
`[0, 1]`, with `D t = 1 - b ∫ (1 - max (q u) t) du`. The number `D t` is affine in the law of the
path, and `x ↦ 1 / x` is strictly convex on the positive numbers. So the value is convex in the law.
It is strictly convex for `b > 0`, because the numbers `∫ max (q u) t du` for `t` in `[0, 1]`
determine the law of `q`. The Ising entropy is convex in the law. So the sum of the entropy and of a
positive multiple of the value has at most one minimizer.

## Main results

* `SpinGlasses.quadraticPathValue_lt_of_map_eq`: strict convexity of the value in the law.
* `SpinGlasses.ae_eq_of_quadraticPathValue_add_isingEntropy_le`: two minimizers are equal almost
  everywhere.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

variable {b α P : ℝ} {q p p' : ℝ → ℝ}

/-- The denominator depends only on the law of the path. -/
theorem IsMonotonePath.quadraticPathDenom_eq_integral_map (b : ℝ) (h : IsMonotonePath 1 q) (t : ℝ) :
    quadraticPathDenom b q t = 1 - b * (1 - ∫ x, max x t ∂𝓛[q]) := by
  rw [h.quadraticPathDenom_eq, integral_map h.aemeasurable (by fun_prop),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- `max x t` is integrable for the law of a monotone path. -/
private theorem IsMonotonePath.integrable_max_map (h : IsMonotonePath 1 q) (t : ℝ) :
    Integrable (fun x => max x t) 𝓛[q] := by
  refine (integrable_map_measure (by fun_prop) h.aemeasurable).2 ?_
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (h.intervalIntegrable_max_const t))

/-- **The denominator is affine in the law of the path.** -/
theorem quadraticPathDenom_eq_of_map_eq (b : ℝ) (hq : IsMonotonePath 1 q) (hp : IsMonotonePath 1 p)
    (hp' : IsMonotonePath 1 p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p']) (t : ℝ) :
    quadraticPathDenom b q t =
      1 / 2 * quadraticPathDenom b p t + 1 / 2 * quadraticPathDenom b p' t := by
  simp only [hq.quadraticPathDenom_eq_integral_map, hp.quadraticPathDenom_eq_integral_map,
    hp'.quadraticPathDenom_eq_integral_map]
  rw [hlaw, integral_ofReal_smul_add_ofReal_smul one_half_pos.le one_half_pos.le
    (hp.integrable_max_map t) (hp'.integrable_max_map t), smul_eq_mul, smul_eq_mul]
  ring

/-- If two laws are different and `b ≠ 0`, then the denominators differ at a point of `[0, 1]`. -/
private theorem exists_quadraticPathDenom_ne (hb : b ≠ 0) (hp : IsMonotonePath 1 p)
    (hp' : IsMonotonePath 1 p') (hne : 𝓛[p] ≠ 𝓛[p']) :
    ∃ t ∈ Icc (0 : ℝ) 1, quadraticPathDenom b p t ≠ quadraticPathDenom b p' t := by
  by_contra! h
  have := hp.isProbabilityMeasure_map
  have := hp'.isProbabilityMeasure_map
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∫ x, max x t ∂𝓛[p] = ∫ x, max x t ∂𝓛[p'] := by
    have := h t ht
    rw [hp.quadraticPathDenom_eq_integral_map, hp'.quadraticPathDenom_eq_integral_map] at this
    linarith [mul_left_cancel₀ hb (sub_right_injective this)]
  refine hne (Measure.ext_of_forall_integral_max (hp.integrable_max_map 0)
    (hp'.integrable_max_map 0) fun t => ?_)
  rcases le_total t 0 with ht | ht
  · -- below `0` the maximum is `x`, as for `t = 0`
    have e {r : ℝ → ℝ} (hr : IsMonotonePath 1 r) : ∫ x, max x t ∂𝓛[r] = ∫ x, max x 0 ∂𝓛[r] :=
      integral_congr_ae (hr.ae_map_mem_Icc.mono fun x hx => by
        simp only [max_eq_left hx.1, max_eq_left (ht.trans hx.1)])
    rw [e hp, e hp', h1 0 (by simp)]
  rcases le_total t 1 with ht1 | ht1
  · exact h1 t ⟨ht, ht1⟩
  · have e {r : ℝ → ℝ} (hr : IsMonotonePath 1 r) : ∫ x, max x t ∂𝓛[r] = ∫ _x, t ∂𝓛[r] :=
      integral_congr_ae (hr.ae_map_mem_Icc.mono fun x hx => max_eq_right (hx.2.trans ht1))
    rw [e hp, e hp']
    simp

/-- **The value is strictly convex in the law of the path.** Let `b > 0`, and let the denominators
of the paths `p` and `p'` be positive at `0`. If the laws are different and the law of `q` is their
average, then the value of `q` is below the average of the two values. -/
theorem quadraticPathValue_lt_of_map_eq (hb : 0 < b) (hq : IsMonotonePath 1 q)
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p') (h0 : 0 < quadraticPathDenom b p 0)
    (h0' : 0 < quadraticPathDenom b p' 0)
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (hne : 𝓛[p] ≠ 𝓛[p']) :
    quadraticPathValue b q < 1 / 2 * quadraticPathValue b p + 1 / 2 * quadraticPathValue b p' := by
  have hD := quadraticPathDenom_eq_of_map_eq b hq hp hp' hlaw
  have hinv : StrictConvexOn ℝ (Ioi 0) fun x : ℝ => x⁻¹ := by
    simpa only [zpow_neg_one] using strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  have hpos {t : ℝ} (ht : 0 ≤ t) := (hp.quadraticPathDenom_pos hb.le h0 ht).2
  have hpos' {t : ℝ} (ht : 0 ≤ t) := (hp'.quadraticPathDenom_pos hb.le h0' ht).2
  have hposq {t : ℝ} (ht : 0 ≤ t) : 0 < quadraticPathDenom b q t := by
    rw [hD]
    linarith [hpos ht, hpos' ht]
  have hc {r : ℝ → ℝ} (hr : IsMonotonePath 1 r)
      (h : ∀ {t : ℝ}, 0 ≤ t → 0 < quadraticPathDenom b r t) :
      ContinuousOn (fun t => (quadraticPathDenom b r t)⁻¹) (Icc 0 1) :=
    (hr.continuous_quadraticPathDenom hb.le).continuousOn.inv₀ fun t ht => (h ht.1).ne'
  obtain ⟨c, hc1, hcne⟩ := exists_quadraticPathDenom_ne hb.ne' hp hp' hne
  have key := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one' ℝ) (hc hq hposq)
    (((hc hp hpos).const_mul (1 / 2)).fun_add ((hc hp' hpos').const_mul (1 / 2)))
    (fun t ht => by
      have := hinv.convexOn.2 (hpos ht.1.le) (hpos' ht.1.le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [hD, smul_eq_mul] using this)
    ⟨c, hc1, by
      have := hinv.2 (hpos hc1.1) (hpos' hc1.1) hcne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [hD, smul_eq_mul] using this⟩
  rw [intervalIntegral.integral_add (((hc hp hpos).const_mul (1 / 2)).intervalIntegrable_of_Icc
    zero_le_one) (((hc hp' hpos').const_mul (1 / 2)).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  simp only [quadraticPathValue_def]
  linarith [mul_lt_mul_of_pos_left key (half_pos hb)]

/-- **Two minimizers are equal almost everywhere.** Let `b ≥ 0` and `α > 0`, and let `P` be a lower
bound of `α W(q) + S(q)` over the monotone paths `q` with a positive denominator, where `W` is
`quadraticPathValue b` and `S` is the Ising entropy. If `p` and `p'` are two such paths at which
the sum is at most `P`, then `p = p'` almost everywhere. -/
theorem ae_eq_of_quadraticPathValue_add_isingEntropy_le (hb : 0 ≤ b) (hα : 0 < α)
    (hP : ∀ q, IsMonotonePath 1 q → 0 < quadraticPathDenom b q 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q)
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p') (h0 : 0 < quadraticPathDenom b p 0)
    (h0' : 0 < quadraticPathDenom b p' 0)
    (h : ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p ≤ P)
    (h' : ((α * quadraticPathValue b p' : ℝ) : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  rcases hb.eq_or_lt with rfl | hb
  · -- the first term is zero, and the entropy is strictly convex
    simp only [quadraticPathValue_def, zero_div, zero_mul, mul_zero, EReal.coe_zero, zero_add]
      at h h' hP
    exact ae_eq_of_add_isingEntropy_le_of_forall_le_half_add (V := fun _ => 0) le_rfl
      (by simp) (by simp) (fun q hq => by simpa using hP q hq (by simp [quadraticPathDenom_def]))
      hp hp' (by simpa using h) (by simpa using h')
  refine ae_eq_of_add_isingEntropy_le_of_forall_map_eq (V := fun q => α * quadraticPathValue b q)
    hp hp' (fun q hq hlaw hne => ⟨?_, hP q hq ?_⟩) h h'
  · linarith [mul_lt_mul_of_pos_left
      (quadraticPathValue_lt_of_map_eq hb hq hp hp' h0 h0' hlaw hne) hα]
  · rw [quadraticPathDenom_eq_of_map_eq b hq hp hp' hlaw]
    linarith

end SpinGlasses

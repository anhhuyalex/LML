/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio

/-!
# The inverse Mills ratio of a widely spread Gaussian variable

Let `A v = p v / P (ξ ≥ v)` be the inverse Mills ratio of a standard Gaussian variable `ξ` with
density `p`. It differs from the positive part of `v` by a bounded amount. So for large `x` the
second moment of `A (T √(1 + x) - √x z)`, for `z` standard Gaussian, is close to `x` times the
second moment of the positive part of `z + T`.

## Main results

* `ProbabilityTheory.max_zero_le_gaussianPDFReal_div_measureReal_Ici` and
  `ProbabilityTheory.exists_gaussianPDFReal_div_measureReal_Ici_le_max_add`: the comparison of
  the inverse Mills ratio with the positive part.
* `ProbabilityTheory.integral_max_sub_zero_sq_eq`: reflection of the positive part.
* `ProbabilityTheory.tendsto_integral_sq_inverse_mills_div_atTop`: the limit.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- The inverse Mills ratio is at least the positive part. -/
theorem max_zero_le_gaussianPDFReal_div_measureReal_Ici (v : ℝ) : max v 0 ≤ mills v :=
  max_le ((le_div_iff₀ (measureReal_gaussianReal_Ici_pos v)).2
    (mul_measureReal_gaussianReal_Ici_le v)) (gaussianPDFReal_div_measureReal_Ici_nonneg v)

/-- The inverse Mills ratio exceeds the positive part by at most a constant. -/
theorem exists_gaussianPDFReal_div_measureReal_Ici_le_max_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, mills v ≤ max v 0 + C := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le
  refine ⟨C, hC0, fun v => ?_⟩
  rcases le_total v 0 with hv | hv
  · have h0 := hC 0
    rw [abs_zero, add_zero] at h0
    rw [max_eq_right hv, zero_add]
    exact (monotone_gaussianPDFReal_div_measureReal_Ici hv).trans h0
  · rw [max_eq_left hv, add_comm]
    exact (hC v).trans_eq (by rw [abs_of_nonneg hv])

/-- The square of the positive part of a shifted Gaussian variable is integrable. -/
theorem integrable_max_add_zero_sq_gaussianReal (T : ℝ) :
    Integrable (fun z => max (z + T) 0 ^ 2) (gaussianReal 0 1) := by
  have h : MemLp (fun z : ℝ => z + T) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).add (memLp_const T)
  refine h.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (z + T)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2

/-- Reflection: the positive parts of `T - z` and `z + T` have the same second moment. -/
theorem integral_max_sub_zero_sq_eq (T : ℝ) :
    ∫ z, max (T - z) 0 ^ 2 ∂(gaussianReal 0 1) = ∫ z, max (z + T) 0 ^ 2 ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← hmap]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [sub_eq_neg_add]

/-- The argument of the inverse Mills ratio, with the factor `√x` taken out. -/
private theorem mul_sqrt_one_add_add_eq (T : ℝ) {x : ℝ} (hx : 0 < x) (z : ℝ) :
    T * Real.sqrt (1 + x) + -Real.sqrt x * z =
      Real.sqrt x * (T * Real.sqrt (1 + x⁻¹) - z) := by
  have h1 : Real.sqrt (1 + x) = Real.sqrt x * Real.sqrt (1 + x⁻¹) := by
    rw [← Real.sqrt_mul hx.le]
    congr 1
    field_simp
    ring
  rw [h1]
  ring

/-- The inverse Mills ratio at `√x w`, divided by `√x`, is close to the positive part of `w`. -/
private theorem inverse_mills_sqrt_mul_div_sqrt_bounds {C : ℝ}
    (hC : ∀ v, mills v ≤ max v 0 + C) {x : ℝ} (hx : 0 < x) (w : ℝ) :
    max w 0 ≤ mills (Real.sqrt x * w) / Real.sqrt x ∧
      mills (Real.sqrt x * w) / Real.sqrt x ≤ max w 0 + C / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hmax : max (Real.sqrt x * w) 0 = max w 0 * Real.sqrt x := by
    rw [mul_comm (Real.sqrt x), max_mul_of_nonneg _ _ hs.le, zero_mul]
  constructor
  · rw [le_div_iff₀ hs, ← hmax]
    exact max_zero_le_gaussianPDFReal_div_measureReal_Ici _
  · rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', ← hmax]
    exact hC _

/-- **The second moment of the inverse Mills ratio of a widely spread Gaussian variable.**
As `x → ∞`, `x⁻¹ 𝔼 A (T √(1 + x) - √x z) ^ 2 → 𝔼 (z + T)₊ ^ 2`. -/
theorem tendsto_integral_sq_inverse_mills_div_atTop (T : ℝ) :
    Tendsto (fun x => (∫ z, mills (T * Real.sqrt (1 + x) + -Real.sqrt x * z) ^ 2
      ∂(gaussianReal 0 1)) / x) atTop (𝓝 (∫ z, max (z + T) 0 ^ 2 ∂(gaussianReal 0 1))) := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussianPDFReal_div_measureReal_Ici_le_max_add
  rw [← integral_max_sub_zero_sq_eq]
  set w : ℝ → ℝ → ℝ := fun x z => T * Real.sqrt (1 + x⁻¹) - z with hw
  have harg {x : ℝ} (hx : 0 < x) (z : ℝ) :
      T * Real.sqrt (1 + x) + -Real.sqrt x * z = Real.sqrt x * w x z :=
    mul_sqrt_one_add_add_eq T hx z
  have hbounds {x : ℝ} (hx : 0 < x) (z : ℝ) :=
    inverse_mills_sqrt_mul_div_sqrt_bounds hC hx (w x z)
  have heq : (fun x => ∫ z, (mills (Real.sqrt x * w x z) / Real.sqrt x) ^ 2 ∂(gaussianReal 0 1))
      =ᶠ[atTop] fun x => (∫ z, mills (T * Real.sqrt (1 + x) + -Real.sqrt x * z) ^ 2
        ∂(gaussianReal 0 1)) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [div_pow, Real.sq_sqrt hx.le, integral_div, harg hx]
  refine Tendsto.congr' heq ?_
  have hdom : Integrable (fun z => (|T| * 2 + |z| + C) ^ 2) (gaussianReal 0 1) := by
    have h : MemLp (fun z : ℝ => |T| * 2 + |z| + C) 2 (gaussianReal 0 1) :=
      ((memLp_const _).add (memLp_id_gaussianReal 2).abs).add (memLp_const C)
    exact h.integrable_sq
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun x => ?_) ?_ hdom (ae_of_all _ fun z => ?_)
  · have hmm := monotone_gaussianPDFReal_div_measureReal_Ici.measurable
    exact ((hmm.comp (by fun_prop : Measurable fun z => Real.sqrt x * w x z)).div_const
      _).pow_const 2 |>.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with x hx
    refine ae_of_all _ fun z => ?_
    have hx0 : 0 < x := one_pos.trans_le hx
    obtain ⟨h1, h2⟩ := hbounds hx0 z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ ((le_max_right _ _).trans h1) (h2.trans (add_le_add ?_ ?_)) 2
    · have h3 : Real.sqrt (1 + x⁻¹) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith only [inv_le_one_of_one_le₀ hx]
      refine max_le ?_ (by positivity)
      have h4 : T * Real.sqrt (1 + x⁻¹) ≤ |T| * 2 :=
        mul_le_mul (le_abs_self T) h3 (Real.sqrt_nonneg _) (abs_nonneg _)
      linarith only [h4, neg_abs_le z, hw]
    · exact div_le_self hC0 (Real.one_le_sqrt.2 hx)
  · have hwt : Tendsto (fun x => w x z) atTop (𝓝 (T - z)) := by
      have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x⁻¹)) atTop (𝓝 1) := by
        have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
        rw [add_zero] at this
        simpa using this.sqrt
      simpa using (h1.const_mul T).sub_const z
    have hmax := hwt.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hCt : Tendsto (fun x => max (w x z) 0 + C / Real.sqrt x) atTop
        (𝓝 (max (T - z) 0)) := by
      simpa using hmax.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hCt ?_ ?_).pow 2
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hbounds hx z).1
    · filter_upwards [eventually_gt_atTop 0] with x hx using (hbounds hx z).2

end ProbabilityTheory

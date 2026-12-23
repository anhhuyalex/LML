/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.TwoZeros
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormConvex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.L2Space

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The interval of the overlaps at which hard constraints can be satisfied

For a point of the unit sphere with overlap `x` with a fixed direction, one constraint has the form
`x S + √(1 - x²) Z ≥ κ`, where `S` is the part of the data in the fixed direction. The number
`1 - x² - α 𝔼 (κ - x S - √(1 - x²) Z)₊²` decides whether the constraints can be satisfied at the
overlap `x`. This file shows that it is positive on an interval, whose endpoints are the only zeros
in `[-1, 1]`. This is a part of Theorem 3.1 of Chen and El Alaoui.

The reason is that `√α ‖(κ - x S - √(1 - x²) Z)₊‖₂ - √(1 - x²)` is a convex function of `x` if
`α 𝔼 Z² ≤ 1`. The variables `S` and `Z` need only finite second moments. No independence and no
Gaussian law is used.

## Main results

* `SpinGlasses.convex_setOf_hardConstraint_overlap`: the set of these overlaps is convex.
* `SpinGlasses.exists_hardConstraint_overlap_endpoints`: its endpoints are the only zeros.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory Set

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S Z : Ω → ℝ} {κ α : ℝ}

/-- The mean square `𝔼 (κ - x S - √(1 - x²) Z)₊²` of the excess of one constraint. -/
local notation "excess[" κ ", " S ", " Z ", " P ", " x "]" =>
  ∫ ω, max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0 ^ 2 ∂P

private theorem one_sub_sq_nonneg {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ 1 - x ^ 2 :=
  sub_nonneg.2 ((sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx))

/-- The half circle is concave. -/
private theorem concaveOn_sqrt_one_sub_sq : ConcaveOn ℝ (Icc (-1) 1) fun x : ℝ => √(1 - x ^ 2) := by
  refine ⟨convex_Icc _ _, fun x hx y hy l m hl hm hlm => Real.le_sqrt_of_sq_le ?_⟩
  have hx2 := Real.sq_sqrt (one_sub_sq_nonneg hx)
  have hy2 := Real.sq_sqrt (one_sub_sq_nonneg hy)
  obtain rfl : m = 1 - l := by linarith only [hlm]
  simp only [smul_eq_mul]
  have h := mul_nonneg (mul_nonneg hl hm)
    (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (√(1 - x ^ 2) - √(1 - y ^ 2))))
  linear_combination h + l * hx2 + (1 - l) * hy2

/-- Comparison of an `L²` norm with `t` in terms of the mean square. -/
private theorem sqrt_mul_lpNorm_sub_iff {A : Ω → ℝ} (hA : MemLp A 2 P) (hα : 0 ≤ α) {t : ℝ}
    (ht : 0 ≤ t) : (√α * lpNorm A 2 P - t < 0 ↔ α * ∫ ω, A ω ^ 2 ∂P < t ^ 2) ∧
      (√α * lpNorm A 2 P - t = 0 ↔ α * ∫ ω, A ω ^ 2 ∂P = t ^ 2) := by
  have h : lpNorm A 2 P ^ 2 = ∫ ω, A ω ^ 2 ∂P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hA.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have h1 : α * ∫ ω, A ω ^ 2 ∂P = (√α * lpNorm A 2 P) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα, h]
  have h0 : 0 ≤ √α * lpNorm A 2 P := mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  rw [h1, sub_neg, sub_eq_zero, sq_lt_sq₀ h0 ht, sq_eq_sq₀ h0 ht]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem convexOn_max_zero : ConvexOn ℝ univ fun y : ℝ => max y 0 :=
  (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

variable [IsFiniteMeasure P]

private theorem memLp_excess (hS : MemLp S 2 P) (hZ : MemLp Z 2 P) (x t : ℝ) :
    MemLp (fun ω => max (κ - x * S ω - t * Z ω) 0) 2 P :=
  (((memLp_const κ).sub (hS.const_mul x)).sub (hZ.const_mul t)).pos_part

/-- The convex function of the overlap whose sign decides. -/
private theorem convexOn_overlap (hS : MemLp S 2 P) (hZ : MemLp Z 2 P) (hα : 0 ≤ α)
    (hαZ : α * ∫ ω, Z ω ^ 2 ∂P ≤ 1) : ConvexOn ℝ (Icc (-1) 1) fun x : ℝ =>
      √α * lpNorm (fun ω => max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0) 2 P - √(1 - x ^ 2) := by
  have hZ1 : √α * lpNorm Z 2 P ≤ 1 := by
    by_contra! h
    have h1 := (sqrt_mul_lpNorm_sub_iff hZ hα zero_le_one)
    rw [one_pow] at h1
    rcases hαZ.lt_or_eq with h2 | h2
    · linarith only [h, h1.1.2 h2]
    · linarith only [h, h1.2.2 h2]
  refine convexOn_const_mul_lpNorm_comp_sub (s := Icc (-1 : ℝ) 1) (U := fun x ω => κ - x * S ω)
    (t := fun x => √(1 - x ^ 2)) (φ := fun y => max y 0) one_le_two (fun ω => ?_)
    concaveOn_sqrt_one_sub_sq convexOn_max_zero (fun _ _ h => max_le_max_right 0 h)
    (fun y => le_max_right y 0) (LipschitzWith.id.max_const 0) hZ
    (fun x _ => memLp_excess hS hZ x _) (Real.sqrt_nonneg _) hZ1
  refine ⟨convex_Icc _ _, fun x _ y _ l m _ _ hlm => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination -κ * hlm

/-- That function is continuous, because the `L²` norm of the excess is a convex function of the two
coefficients of `S` and `Z`. -/
private theorem continuous_overlap (hS : MemLp S 2 P) (hZ : MemLp Z 2 P) : Continuous fun x : ℝ =>
    √α * lpNorm (fun ω => max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0) 2 P - √(1 - x ^ 2) := by
  have h := convexOn_const_mul_lpNorm_comp_sub (p := 2) (μ := P) (s := (univ : Set (ℝ × ℝ)))
    (U := fun p ω => κ - p.1 * S ω - p.2 * Z ω) (t := fun _ => 0) (Z := 0) (a := 1) one_le_two
    (fun ω => ⟨convex_univ, fun x _ y _ l m _ _ hlm => le_of_eq (by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination -κ * hlm)⟩)
    (concaveOn_const 0 convex_univ) convexOn_max_zero (fun _ _ h => max_le_max_right 0 h)
    (fun y => le_max_right y 0) (LipschitzWith.id.max_const 0) MemLp.zero
    (fun p _ => by simpa using memLp_excess hS hZ p.1 p.2) zero_le_one (by simp)
  have h1 := h.locallyLipschitz.continuous.comp
    (by fun_prop : Continuous fun x : ℝ => (x, √(1 - x ^ 2)))
  simp only [Function.comp_def, zero_mul, sub_zero, one_mul] at h1
  fun_prop

/-- **The overlaps at which the constraints can be satisfied form an interval in `(-1, 1)`.** Here
`S` and `Z` have finite second moments and `α 𝔼 Z² ≤ 1`. -/
theorem convex_setOf_hardConstraint_overlap (hS : MemLp S 2 P) (hZ : MemLp Z 2 P) (hα : 0 ≤ α)
    (hαZ : α * ∫ ω, Z ω ^ 2 ∂P ≤ 1) :
    Convex ℝ {x : ℝ | α * excess[κ, S, Z, P, x] < 1 - x ^ 2} ∧
      {x : ℝ | α * excess[κ, S, Z, P, x] < 1 - x ^ 2} ⊆ Ioo (-1) 1 := by
  have hsub : {x : ℝ | α * excess[κ, S, Z, P, x] < 1 - x ^ 2} ⊆ Ioo (-1) 1 := fun x hx =>
    abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 (sub_pos.1 ((mul_nonneg hα
      (integral_nonneg fun ω => sq_nonneg _)).trans_lt hx)))
  refine ⟨?_, hsub⟩
  convert (convexOn_overlap (κ := κ) hS hZ hα hαZ).convex_lt 0 using 1
  ext x
  refine ⟨fun hx => ⟨Ioo_subset_Icc_self (hsub hx), ?_⟩, fun hx => ?_⟩
  · have h0 := one_sub_sq_nonneg (Ioo_subset_Icc_self (hsub hx))
    refine (sqrt_mul_lpNorm_sub_iff (memLp_excess hS hZ _ _) hα (Real.sqrt_nonneg _)).1.2 ?_
    rwa [Real.sq_sqrt h0]
  · have h0 := one_sub_sq_nonneg hx.1
    have h1 := (sqrt_mul_lpNorm_sub_iff (memLp_excess hS hZ _ _) hα (Real.sqrt_nonneg _)).1.1 hx.2
    rwa [Real.sq_sqrt h0] at h1

omit [IsFiniteMeasure P] in
/-- The mean square of a positive part is positive if the variable is positive with positive
probability. -/
private theorem integral_max_sq_pos {A : Ω → ℝ} (hA : MemLp A 2 P) (h : P {ω | 0 < A ω} ≠ 0) :
    0 < ∫ ω, max (A ω) 0 ^ 2 ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => sq_nonneg _) hA.pos_part.integrable_sq]
  refine (pos_iff_ne_zero.2 h).trans_le (measure_mono fun ω hω => ?_)
  rw [mem_ofPred_eq] at hω
  exact pow_ne_zero 2 (hω.trans_le (le_max_left _ _)).ne'

/-- **The endpoints of the interval of the overlaps.** Let `S` and `Z` have finite second moments,
let `α > 0` and `α 𝔼 Z² ≤ 1`, and let `S < κ` and `-S < κ` have positive probability. If
`1 - x² - α 𝔼 (κ - x S - √(1 - x²) Z)₊²` is positive at one point `c`, then it has exactly two zeros
in `[-1, 1]`. They lie in `(-1, 1)`, on both sides of `c`, and the function is positive exactly
between them. -/
theorem exists_hardConstraint_overlap_endpoints (hS : MemLp S 2 P) (hZ : MemLp Z 2 P) (hα : 0 < α)
    (hαZ : α * ∫ ω, Z ω ^ 2 ∂P ≤ 1) (hSκ : P {ω | S ω < κ} ≠ 0) (hSκ' : P {ω | -S ω < κ} ≠ 0)
    {c : ℝ} (hc : α * excess[κ, S, Z, P, c] < 1 - c ^ 2) :
    ∃ x₁ x₂ : ℝ, -1 < x₁ ∧ x₁ < c ∧ c < x₂ ∧ x₂ < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      (α * excess[κ, S, Z, P, x] < 1 - x ^ 2 ↔ x ∈ Ioo x₁ x₂) ∧
        (α * excess[κ, S, Z, P, x] = 1 - x ^ 2 ↔ x = x₁ ∨ x = x₂) := by
  have key (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      (√α * lpNorm (fun ω => max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0) 2 P - √(1 - x ^ 2) < 0 ↔
        α * excess[κ, S, Z, P, x] < 1 - x ^ 2) ∧
      (√α * lpNorm (fun ω => max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0) 2 P - √(1 - x ^ 2) = 0 ↔
        α * excess[κ, S, Z, P, x] = 1 - x ^ 2) := by
    have h := sqrt_mul_lpNorm_sub_iff (memLp_excess (κ := κ) hS hZ x (√(1 - x ^ 2))) hα.le
      (Real.sqrt_nonneg (1 - x ^ 2))
    rwa [Real.sq_sqrt (one_sub_sq_nonneg hx)] at h
  have hc' := Ioo_subset_Icc_self ((convex_setOf_hardConstraint_overlap hS hZ hα.le hαZ).2 hc)
  have hpos (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hx1 : x ^ 2 = 1)
      (h : P {ω | 0 < κ - x * S ω} ≠ 0) :
      0 < √α * lpNorm (fun ω => max (κ - x * S ω - √(1 - x ^ 2) * Z ω) 0) 2 P -
        √(1 - x ^ 2) := by
    have h1 := mul_pos hα (integral_max_sq_pos ((memLp_const κ).sub (hS.const_mul x)) h)
    refine lt_of_not_ge fun h2 => ?_
    have h3 : α * excess[κ, S, Z, P, x] ≤ 1 - x ^ 2 :=
      h2.lt_or_eq.elim (fun h => ((key x hx).1.1 h).le) fun h => ((key x hx).2.1 h).le
    simp only [hx1, sub_self, Real.sqrt_zero, zero_mul, sub_zero] at h3
    exact h3.not_gt h1
  obtain ⟨x₁, x₂, h1, h2, h3, h4, h5⟩ := (convexOn_overlap (κ := κ) hS hZ hα.le
    hαZ).exists_two_zeros (continuous_overlap hS hZ).continuousOn hc'
    (hpos (-1) (by simp) (by norm_num) (by
      convert hSκ' using 3; simp only [neg_mul, one_mul, sub_pos]))
    (hpos 1 (by simp) (one_pow 2) (by convert hSκ using 3; simp only [one_mul, sub_pos]))
    ((key c hc').1.2 hc)
  exact ⟨x₁, x₂, h1, h2, h3, h4, fun x hx => ⟨(key x hx).1.symm.trans (h5 x hx).1,
    (key x hx).2.symm.trans (h5 x hx).2⟩⟩

end SpinGlasses

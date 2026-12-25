/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# The mean of the squares of independent Gaussian variables

If `g₁, …, g_n` are independent with law `N(0, v)`, then `(g₁² + ⋯ + g_n²) / n` has the law of
`v χ²_n / n`. This file collects the moments of `χ²_k / k` for a real number `k > 0` of degrees of
freedom.

## Main results

* `ProbabilityTheory.map_sum_sq_div_card_pi_gaussianReal`: the law of the mean of the squares.
* `ProbabilityTheory.integral_div_rpow_chiSquaredMeasure`: for real `s > -k / 2` the moment of order
  `s` is `(2 / k) ^ s Γ(k / 2 + s) / Γ(k / 2)`.
* `ProbabilityTheory.integral_div_pow_chiSquaredMeasure`: the moment of order `m` is
  `∏ s < m, (1 + 2 s / k)`.
* `ProbabilityTheory.variance_div_chiSquaredMeasure`: the variance is `2 / k`.
* `ProbabilityTheory.integral_div_sub_one_pow_four_chiSquaredMeasure`: the fourth central moment is
  `12 / k ^ 2 + 48 / k ^ 3`.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {k : ℝ}

instance isProbabilityMeasure_chiSquaredMeasure_natCast (n : ℕ) :
    IsProbabilityMeasure (chiSquaredMeasure (n : ℝ)) :=
  isProbabilityMeasure_chiSquaredMeasure n.cast_nonneg

/-- The mean of the squares of independent variables with law `N(0, v)` is distributed like
`v χ²_n / n`. -/
theorem map_sum_sq_div_card_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    (Measure.pi fun _ : ι => gaussianReal 0 v).map (fun y => (∑ i, y i ^ 2 : ℝ) / Fintype.card ι) =
      (chiSquaredMeasure (Fintype.card ι)).map fun x : ℝ => (v : ℝ) * (x / Fintype.card ι) := by
  have h := congrArg (fun μ : Measure ℝ => μ.map fun x => x / (Fintype.card ι : ℝ))
    (map_sum_sq_pi_gaussianReal (ι := ι) v)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def, mul_div_assoc] using h

/-- Real moments of `χ²_k / k`, for every order above `-k / 2`. -/
theorem integral_div_rpow_chiSquaredMeasure (hk : 0 < k) {s : ℝ} (hs : -(k / 2) < s) :
    ∫ x, (x / k) ^ s ∂chiSquaredMeasure k =
      (2 / k) ^ s * Real.Gamma (k / 2 + s) / Real.Gamma (k / 2) := by
  have h : ∀ᵐ x ∂chiSquaredMeasure k, (x / k) ^ s = (k ^ s)⁻¹ * x ^ s := by
    filter_upwards [ae_nonneg_chiSquaredMeasure k] with x hx
    rw [Real.div_rpow hx hk.le, div_eq_inv_mul]
  rw [integral_congr_ae h, integral_const_mul, integral_rpow_chiSquaredMeasure hk hs,
    Real.div_rpow zero_le_two hk.le]
  ring

/-- All powers of `χ²_k / k` are integrable. -/
theorem integrable_div_pow_chiSquaredMeasure (hk : 0 ≤ k) (m : ℕ) :
    Integrable (fun x => (x / k) ^ m) (chiSquaredMeasure k) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp only [chiSquaredMeasure_zero, div_zero]
    exact integrable_const _
  · simp only [div_pow]
    refine Integrable.div_const ?_ _
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_chiSquaredMeasure_iff hk m).2 (by
        linarith [half_pos hk, Nat.cast_nonneg (α := ℝ) m])

/-- **Moments of `χ²_k / k`:** the moment of order `m` is `∏ s < m, (1 + 2 s / k)`. -/
theorem integral_div_pow_chiSquaredMeasure (hk : 0 < k) (m : ℕ) :
    ∫ x, (x / k) ^ m ∂chiSquaredMeasure k = ∏ s ∈ Finset.range m, (1 + 2 * s / k) := by
  have h := integral_div_rpow_chiSquaredMeasure hk (s := m) (by
    linarith [half_pos hk, Nat.cast_nonneg (α := ℝ) m])
  simp only [Real.rpow_natCast] at h
  rw [h]
  have hG := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  clear h
  induction m with
  | zero => simp [hG]
  | succ m ih =>
    have hkm : k / 2 + m ≠ 0 := by positivity
    have hΓ : Real.Gamma (k / 2 + (m + 1 : ℕ)) = (k / 2 + m) * Real.Gamma (k / 2 + m) := by
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hkm]
    rw [Finset.prod_range_succ, ← ih, hΓ, pow_succ]
    field_simp

/-- The variance of `χ²_k / k` is `2 / k`. -/
theorem variance_div_chiSquaredMeasure (hk : 0 ≤ k) :
    variance (fun x => x / k) (chiSquaredMeasure k) = 2 / k := by
  have h : (fun x : ℝ => x / k) = fun x => k⁻¹ * id x := funext fun x => div_eq_inv_mul x k
  rw [h, variance_const_mul, variance_id_chiSquaredMeasure hk]
  rcases hk.eq_or_lt with rfl | hk
  · simp
  · field_simp

/-- `χ²_k / k` is positive almost surely. -/
theorem ae_pos_div_chiSquaredMeasure (hk : 0 < k) : ∀ᵐ x ∂chiSquaredMeasure k, 0 < x / k := by
  filter_upwards [ae_pos_chiSquaredMeasure hk] with x hx
  exact div_pos hx hk

/-- `χ²_k / k` has moments of all orders. -/
theorem memLp_div_chiSquaredMeasure (hk : 0 ≤ k) {m : ℕ} (hm : m ≠ 0) :
    MemLp (fun x => x / k) m (chiSquaredMeasure k) := by
  refine (integrable_norm_rpow_iff (by fun_prop) (by simpa using hm)
    (ENNReal.natCast_ne_top m)).1 ?_
  simpa [Real.rpow_natCast] using (integrable_div_pow_chiSquaredMeasure hk m).norm

/-- The second central moment of `χ²_k / k` is `2 / k`. -/
theorem integral_div_sub_one_sq_chiSquaredMeasure (hk : 0 < k) :
    ∫ x, (x / k - 1) ^ 2 ∂chiSquaredMeasure k = 2 / k := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [← variance_div_chiSquaredMeasure hk.le, variance_eq_integral (by fun_prop)]
  have h1 : ∫ x, x / k ∂chiSquaredMeasure k = 1 := by
    simpa using integral_div_pow_chiSquaredMeasure hk 1
  rw [h1]

/-- The fourth central moment of `χ²_k / k` is `12 / k ^ 2 + 48 / k ^ 3`. -/
theorem integral_div_sub_one_pow_four_chiSquaredMeasure (hk : 0 < k) :
    ∫ x, (x / k - 1) ^ 4 ∂chiSquaredMeasure k = 12 / k ^ 2 + 48 / k ^ 3 := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hi (m : ℕ) := integrable_div_pow_chiSquaredMeasure hk.le m
  have h (x : ℝ) : (x / k - 1) ^ 4 =
      ∑ m ∈ Finset.range 5, (-1) ^ m * (Nat.choose 4 m : ℝ) * (x / k) ^ m := by
    simp [Finset.sum_range_succ, Nat.choose]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun m _ => (hi m).const_mul _]
  simp_rw [integral_const_mul, integral_div_pow_chiSquaredMeasure hk]
  simp [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]
  field_simp
  ring

/-- The mean square of independent standard Gaussian variables is integrated by the law
`χ²_n / n`. -/
theorem integral_meanSq_pi_gaussianReal {κ : Type*} [Fintype κ] {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ g, F ((∑ j, g j ^ 2) / Fintype.card κ) ∂Measure.pi (fun _ : κ => gaussianReal 0 1) =
      ∫ y, F (y / Fintype.card κ) ∂chiSquaredMeasure (Fintype.card κ) := by
  have h := map_sum_sq_div_card_pi_gaussianReal (ι := κ) 1
  simp only [NNReal.coe_one, one_mul] at h
  rw [← integral_map (φ := fun g : κ → ℝ => (∑ j, g j ^ 2 : ℝ) / Fintype.card κ)
    (Measurable.aemeasurable (by fun_prop)) hF.aestronglyMeasurable, h,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- The powers of the mean square of independent standard Gaussian variables are integrable. -/
theorem integrable_meanSq_pow_pi_gaussianReal {κ : Type*} [Fintype κ] (k : ℕ) :
    Integrable (fun g : κ → ℝ => ((∑ j, g j ^ 2) / (Fintype.card κ : ℝ)) ^ k)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h := map_sum_sq_div_card_pi_gaussianReal (ι := κ) 1
  simp only [NNReal.coe_one, one_mul] at h
  refine (integrable_map_measure (f := fun g : κ → ℝ => (∑ j, g j ^ 2 : ℝ) / Fintype.card κ)
    (g := fun y : ℝ => y ^ k) (by fun_prop) (Measurable.aemeasurable (by fun_prop))).1 ?_
  rw [h]
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2
    (integrable_div_pow_chiSquaredMeasure (Nat.cast_nonneg _) k)

end ProbabilityTheory

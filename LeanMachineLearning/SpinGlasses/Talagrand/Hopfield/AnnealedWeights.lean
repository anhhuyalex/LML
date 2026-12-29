/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GaussianIntegral
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The weight of one pattern in the annealed Hopfield model

Let `ε i` be `N` independent uniform signs and `σ` a spin configuration. The factor of one pattern
in the annealed partition function of the Hopfield model is `u_N(b) = 𝔼 exp (b (∑ i, ε i σ i)² / (2
N))`.

* `SpinGlasses.integral_exp_sq_sum_units_eq_integral_cosh_pow`: `u_N(b) = 𝔼 cosh(√(b/N) z)^N`, with
  a standard Gaussian variable `z`. In particular it does not depend on `σ`.
* `SpinGlasses.tendsto_integral_cosh_pow_atTop`: `u_N(b) → (1 - b)^(-1/2)` for `0 ≤ b < 1`.
* `SpinGlasses.exists_inverse_temperature_pair_weight_le`: the inequality for the truncated second
  moment. For the overlap `r` of two replicas there is `b ≤ β` such that `exp ((β - b) / (1 - β))
  ((1 - b)² - b² r²)^(-1/2) ≤ (1 - β)^(-1) exp ((β / (1 - β))² r² / 2)`. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SpinGlasses

/-- **The weight of one pattern as a Gaussian integral.** -/
theorem integral_exp_sq_sum_units_eq_integral_cosh_pow {ι : Type*} [Fintype ι] (σ : ι → ℤˣ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ ε : ι → ℤˣ, Real.exp (b / (2 * Fintype.card ι) *
        (∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2)
        ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) =
      ∫ z, Real.cosh (√(b / Fintype.card ι) * z) ^ Fintype.card ι ∂gaussianReal 0 1 := by
  classical
  have h1 := sum_exp_sq_add_eq_card_pow_mul_integral_cosh_pow (ι := ι) (h := 0)
    (div_nonneg hb (Nat.cast_nonneg (Fintype.card ι)))
  simp only [zero_mul, add_zero] at h1
  rw [integral_pi_uniformOn_univ, smul_eq_mul,
    ← Fintype.sum_equiv (Equiv.mulRight σ) (fun ε => Real.exp (b / Fintype.card ι / 2 *
      (∑ i, ((ε i : ℤ) : ℝ)) ^ 2)) _ fun ε => ?_, h1]
  · simp [Fintype.card_units_int]
  · have h2 (i : ι) : (((Equiv.mulRight σ ε) i : ℤˣ) : ℤ) * ((σ i : ℤˣ) : ℤ) =
        ((ε i : ℤˣ) : ℤ) := by
      simp only [Equiv.coe_mulRight, Pi.mul_apply, ← Units.val_mul, mul_assoc, Int.units_mul_self,
        mul_one]
    have h3 : ∑ i, (((Equiv.mulRight σ ε) i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = ∑ i, ((ε i : ℤ) : ℝ) :=
      Finset.sum_congr rfl fun i _ => by exact_mod_cast h2 i
    rw [h3]
    congr 1
    ring

/-- **The limit of the weight of one pattern** is the Gaussian value: for `0 ≤ b < 1`,
`𝔼 cosh(√(b/n) z)^n → (1 - b)^(-1/2)`. -/
theorem tendsto_integral_cosh_pow_atTop {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    Tendsto (fun n : ℕ => ∫ z, Real.cosh (√(b / n) * z) ^ n ∂gaussianReal 0 1) atTop
      (𝓝 (√(1 - b))⁻¹) := by
  have hval : ∫ z, Real.exp (b / 2 * z ^ 2) ∂gaussianReal 0 1 = (√(1 - b))⁻¹ := by
    rw [integral_exp_mul_sq_gaussianReal (by linarith)]
    congr 3
    ring
  have hsq (n : ℕ) (z : ℝ) : (√(b / n) * z) ^ 2 / 2 = b / 2 * z ^ 2 / n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hup {n : ℕ} (hn : 0 < n) (z : ℝ) : Real.cosh (√(b / n) * z) ^ n ≤
      Real.exp (b / 2 * z ^ 2) := by
    have hnr : (n : ℝ) ≠ 0 := by positivity
    refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n).trans
      (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, hsq]
    congr 1
    field_simp
  rw [← hval]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => Real.exp (b / 2 * z ^ 2))
    (Eventually.of_forall fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun n hn => ae_of_all _ fun z => ?_)
    (integrable_exp_mul_sq_gaussianReal (by linarith)) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (pow_nonneg (Real.cosh_pos _).le _)]
    exact hup hn z
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.tendsto_one_add_div_pow_exp (b / 2 * z ^ 2)) tendsto_const_nhds
      (Eventually.of_forall fun n => ?_) ((eventually_gt_atTop 0).mono fun n hn => hup hn z)
    rw [← hsq]
    exact pow_le_pow_left₀ (by positivity) (Real.one_add_sq_div_two_le_cosh _) n

/-- For `V ≥ 1`, `exp (V - 1) ≤ √V exp (V (V - 1) / 2)`. -/
private theorem exp_sub_one_le_sqrt_mul_exp {V : ℝ} (hV : 1 ≤ V) :
    Real.exp (V - 1) ≤ √V * Real.exp (V * (V - 1) / 2) := by
  have hV0 : 0 < V := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hV0
  have h2 : 0 ≤ V⁻¹ * (V - 1) ^ 3 := mul_nonneg (inv_nonneg.2 hV0.le)
    (pow_nonneg (sub_nonneg.2 hV) 3)
  have h3 : V⁻¹ * (V - 1) ^ 3 = V ^ 2 - 3 * V + 3 - V⁻¹ := by
    field_simp
    ring
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hV0, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

/-- **The inequality of the truncated second moment.** Let `0 ≤ β < 1` and `|r| ≤ 1`, and let `V ≥
1` be the solution of `V (V - 1) = (β / (1 - β))² r²`. For `b = 1 - (1 - β) V` the quadratic form
`x² + y²` of two standard Gaussian variables with covariance `r` has the square-exponential moment
`((1 - b)² - b² r²)^(-1/2)`, and the loss `exp ((β - b) / (1 - β))` from the truncation leaves the
factor `exp ((β / (1 - β))² r² / 2)`. -/
theorem exists_inverse_temperature_pair_weight_le {β r : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hr : r ^ 2 ≤ 1) :
    ∃ b, 0 ≤ b ∧ b ≤ β ∧ b * (1 + r) < 1 ∧ b * (1 - r) < 1 ∧
      Real.exp ((β - b) / (1 - β)) * (√((1 - b) ^ 2 - b ^ 2 * r ^ 2))⁻¹ ≤
        (1 - β)⁻¹ * Real.exp ((β / (1 - β)) ^ 2 * r ^ 2 / 2) := by
  have hδ : 0 < 1 - β := by linarith
  set y := β / (1 - β) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyδ : (1 - β) * (1 + y) = 1 := by rw [hy]; field_simp; ring
  set V := (1 + √(1 + 4 * (y ^ 2 * r ^ 2))) / 2 with hV
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * (y ^ 2 * r ^ 2))
  have hs1 : 1 ≤ √(1 + 4 * (y ^ 2 * r ^ 2)) := Real.one_le_sqrt.2 (by
    linarith [mul_nonneg (sq_nonneg y) (sq_nonneg r)])
  have hVV : V * (V - 1) = y ^ 2 * r ^ 2 := by rw [hV]; linarith
  have hV1 : 1 ≤ V := by rw [hV]; linarith
  have hVy : V ≤ 1 + y := by
    by_contra! h
    have h1 : (1 + y) * y < V * (V - 1) :=
      mul_lt_mul'' h (by linarith) (by linarith) hy0
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg y)]
  set W := 1 + y - V with hW
  have hW0 : 0 ≤ W := by linarith
  have hWy : W ≤ y := by linarith
  have hb : 1 - (1 - β) * V = (1 - β) * W := by rw [hW]; linear_combination -hyδ
  -- the discriminant
  have hdisc : (1 - β) ^ 2 * V ≤ ((1 - β) * V) ^ 2 - ((1 - β) * W) ^ 2 * r ^ 2 := by
    have h1 : W ^ 2 * r ^ 2 ≤ y ^ 2 * r ^ 2 := by gcongr
    have h2 : V ≤ V ^ 2 - W ^ 2 * r ^ 2 := by linarith
    calc _ ≤ (1 - β) ^ 2 * (V ^ 2 - W ^ 2 * r ^ 2) := by gcongr
      _ = _ := by ring
  have hpos : 0 < (1 - β) ^ 2 * V := by positivity
  have habs : |(1 - β) * W * r| < (1 - β) * V :=
    abs_lt_of_sq_lt_sq (by rw [mul_pow]; linarith) (by positivity)
  obtain ⟨h3, h4⟩ := abs_lt.1 habs
  refine ⟨1 - (1 - β) * V, by rw [hb]; positivity,
    by linarith [mul_nonneg hδ.le (sub_nonneg.2 hV1)], by rw [mul_add, hb]; linarith,
    by rw [mul_sub, hb]; linarith, ?_⟩
  rw [sub_sub_cancel, hb]
  have hexp : (β - (1 - β) * W) / (1 - β) = V - 1 := by
    rw [div_eq_iff hδ.ne', hW]
    linear_combination -hyδ
  rw [hexp, ← hVV]
  have hsqrt : (1 - β) * √V ≤ √(((1 - β) * V) ^ 2 - ((1 - β) * W) ^ 2 * r ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rwa [mul_pow, Real.sq_sqrt (by linarith)]
  have hVpos : 0 < √V := Real.sqrt_pos.2 (by linarith)
  have hone := exp_sub_one_le_sqrt_mul_exp hV1
  calc _ ≤ √V * Real.exp (V * (V - 1) / 2) * ((1 - β) * √V)⁻¹ := by gcongr
    _ = _ := by field_simp

end SpinGlasses

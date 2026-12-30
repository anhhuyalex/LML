/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hyperbolic cosine moments of a Gaussian

For `g ∼ 𝒩(m, v)` and real `w, h, t`:

* `ProbabilityTheory.integrable_cosh_pow_mul_tanh_sq_gaussianReal`:
  `cosh^n (w g + h) tanh² (w g + h)` is integrable (`Real.cosh_pow_mul_tanh_sq_le` is the
  bound `tanh² ≤ 1`);
* `ProbabilityTheory.integral_cosh_rpow_gaussianReal_pos`: `0 < 𝔼 cosh^t (w g + h)`, also for
  natural exponents (`integral_cosh_pow_gaussianReal_pos`);
* `ProbabilityTheory.integral_prod_two_mul_cosh_rpow_pi`: for i.i.d. coordinates indexed by a finite
  type `ι`, `𝔼 (∏ᵢ 2 cosh (w gᵢ + h))^t = (2^t 𝔼 cosh^t (w g + h))^{|ι|}`, and its normalized
  logarithm;
* `ProbabilityTheory.integrable_log_cosh_affine_prod`: `log cosh (a g + h)` is integrable for an
  independent `h` with a finite first moment.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

/-- `cosh^n x * tanh² x ≤ cosh^n x`, since `tanh² ≤ 1`. -/
theorem Real.cosh_pow_mul_tanh_sq_le (n : ℕ) (x : ℝ) :
    Real.cosh x ^ n * Real.tanh x ^ 2 ≤ Real.cosh x ^ n :=
  (mul_le_mul_of_nonneg_left (Real.tanh_sq_lt_one _).le
    (pow_nonneg (Real.cosh_pos _).le _)).trans_eq (mul_one _)

namespace ProbabilityTheory

variable {m : ℝ} {v : ℝ≥0}

/-- For any `n, w, h`, `z ↦ cosh^n (w z + h)` is integrable against any real Gaussian. -/
theorem integrable_cosh_pow_gaussianReal (n : ℕ) (w h : ℝ) :
    Integrable (fun z : ℝ => Real.cosh (w * z + h) ^ n) (gaussianReal m v) := by
  simpa only [Real.rpow_natCast] using integrable_cosh_rpow_affine_gaussianReal n w h

/-- For any `n, w, h`, `z ↦ cosh^n (w z + h) tanh² (w z + h)` is integrable against any real
Gaussian. -/
theorem integrable_cosh_pow_mul_tanh_sq_gaussianReal (n : ℕ) (w h : ℝ) :
    Integrable (fun z : ℝ => Real.cosh (w * z + h) ^ n * Real.tanh (w * z + h) ^ 2)
      (gaussianReal m v) := by
  refine (integrable_cosh_pow_gaussianReal n w h).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact Continuous.aestronglyMeasurable
      (((Real.continuous_cosh.comp (by fun_prop)).pow n).mul
        ((Real.continuous_tanh.comp (by fun_prop)).pow 2))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _),
      abs_of_nonneg (sq_nonneg _)]
    exact Real.cosh_pow_mul_tanh_sq_le n _

/-- Positivity of the real-power cosh moment: `0 < 𝔼 cosh^t (w g + h)` for every `t : ℝ`. -/
theorem integral_cosh_rpow_gaussianReal_pos (t w h : ℝ) :
    0 < ∫ z : ℝ, Real.cosh (w * z + h) ^ t ∂(gaussianReal m v) := by
  refine (integral_pos_iff_support_of_nonneg
    (fun z => Real.rpow_nonneg (Real.cosh_pos _).le _)
    (integrable_cosh_rpow_affine_gaussianReal t w h)).2 ?_
  have hs : Function.support (fun z : ℝ => Real.cosh (w * z + h) ^ t) = Set.univ :=
    Set.eq_univ_of_forall fun z => (Real.rpow_pos_of_pos (Real.cosh_pos _) t).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- Positivity of the natural-power cosh moment: `0 < 𝔼 cosh^n (w g + h)`. -/
theorem integral_cosh_pow_gaussianReal_pos (n : ℕ) (w h : ℝ) :
    0 < ∫ z : ℝ, Real.cosh (w * z + h) ^ n ∂(gaussianReal m v) := by
  simpa only [Real.rpow_natCast] using integral_cosh_rpow_gaussianReal_pos (m := m) (v := v) n w h

/-- **Decoupled endpoint with a real exponent.** For the product of independent coordinates
`2 cosh (w zᵢ + h)`, `i ∈ ι`, the `t`-th moment under the i.i.d. Gaussian law factorizes as
`𝔼 (∏ᵢ 2 cosh (w zᵢ + h))^t = (2^t 𝔼 cosh^t (w z + h))^{|ι|}`, for every real `t`. -/
theorem integral_prod_two_mul_cosh_rpow_pi {ι : Type*} [Fintype ι] (t w h : ℝ) :
    ∫ z : ι → ℝ, (∏ i, 2 * Real.cosh (w * z i + h)) ^ t
        ∂(Measure.pi fun _ : ι => gaussianReal m v) =
      (2 ^ t * ∫ z : ℝ, Real.cosh (w * z + h) ^ t ∂(gaussianReal m v)) ^ Fintype.card ι := by
  have hf (z : ι → ℝ) : (∏ i, 2 * Real.cosh (w * z i + h)) ^ t =
      ∏ i, (2 ^ t * Real.cosh (w * z i + h) ^ t) := by
    rw [← Real.finsetProd_rpow _ _ fun i _ => by positivity]
    exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (by norm_num) (Real.cosh_pos _).le
  simp_rw [hf]
  rw [integral_fintype_prod_eq_prod (fun _ : ι => fun x : ℝ => 2 ^ t * Real.cosh (w * x + h) ^ t),
    Finset.prod_const, Finset.card_univ, integral_const_mul]

/-- The normalized logarithm of the decoupled endpoint:
`|ι|⁻¹ log 𝔼 (∏ᵢ 2 cosh (w zᵢ + h))^t = t log 2 + log 𝔼 cosh^t (w z + h)` for nonempty `ι`. -/
theorem inv_mul_log_integral_prod_two_mul_cosh_rpow_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    (t w h : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z : ι → ℝ, (∏ i, 2 * Real.cosh (w * z i + h)) ^ t
        ∂(Measure.pi fun _ : ι => gaussianReal m v)) =
      t * Real.log 2 + Real.log (∫ z : ℝ, Real.cosh (w * z + h) ^ t ∂(gaussianReal m v)) := by
  rw [integral_prod_two_mul_cosh_rpow_pi, Real.log_pow,
    Real.log_mul (Real.rpow_pos_of_pos two_pos t).ne'
      (integral_cosh_rpow_gaussianReal_pos t w h).ne',
    Real.log_rpow two_pos]
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- `(log cosh (a z + h))^j` is integrable for a Gaussian `z` and an independent `h` with a finite
`j`-th moment. -/
theorem integrable_pow_log_cosh_affine_prod {μ : Measure ℝ} [IsFiniteMeasure μ] {j : ℕ}
    (hμ : MemLp id j μ) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.log (Real.cosh (a * p.2 + p.1)) ^ j)
      (μ.prod (gaussianReal m v)) := by
  have h : MemLp (fun p : ℝ × ℝ => a * p.2 + p.1) j (μ.prod (gaussianReal m v)) :=
    (((memLp_id_gaussianReal (j : ℝ≥0)).comp_snd μ).const_mul a).add (hμ.comp_fst _)
  exact integrable_pow_log_cosh_of_integrable_abs_pow h.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using h.integrable_norm_pow')

/-- `log cosh (a z + h)` is integrable for a Gaussian `z` and an independent `h` with a finite first
moment. -/
theorem integrable_log_cosh_affine_prod {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.log (Real.cosh (a * p.2 + p.1)))
      (μ.prod (gaussianReal m v)) := by
  simpa only [pow_one] using integrable_pow_log_cosh_affine_prod (j := 1)
    (by rw [Nat.cast_one]; exact memLp_one_iff_integrable.2 hμ) a

end ProbabilityTheory

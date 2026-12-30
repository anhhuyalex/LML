/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SteinLipschitz
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# The Poincaré inequality for the Poisson law

For `π ~ Po(r)` and every `h : ℕ → ℝ`, `Var h(π) ≤ r 𝔼 (h (π + 1) - h π)²`, where both sides may be
infinite.

For a bounded `h` let `g` be the bounded solution of the Stein equation
`r g (n + 1) - n g n = h n - 𝔼 h(π)`. Multiply the equation by its right-hand side and use the
Chen-Stein identity `𝔼 π f(π) = r 𝔼 f(π + 1)`: this gives `Var h(π) = - r 𝔼 g (π + 1) (Δh)(π)`,
where `Δh n = h (n + 1) - h n`. If `Δh` is computed from the equation, the same identity gives
`Var h(π) ≥ r 𝔼 g (π + 1)²`. The two together imply the inequality. A general `h` is truncated.

## Main results

* `ProbabilityTheory.evariance_poissonMeasure_le`: the Poincaré inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.12 (d), where
  the inequality is a consequence of the local Poincaré inequality of the Poisson process.
-/

open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

public section

namespace ProbabilityTheory

variable {r : ℝ≥0}

private theorem integrable_of_abs_le {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C) :
    Integrable f (poissonMeasure r) :=
  .of_bound .of_discrete C (ae_of_all _ hf)

private theorem abs_mul_le {u v : ℕ → ℝ} {C D : ℝ} (hu : ∀ n, |u n| ≤ C) (hv : ∀ n, |v n| ≤ D)
    (n : ℕ) : |u n * v n| ≤ C * D := abs_mul_le_mul_of_abs_le (hu n) (hv n)

/-- The Chen-Stein identity for a bounded function. -/
private theorem integrable_and_integral_natCast_mul {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C) :
    Integrable (fun n : ℕ ↦ (n : ℝ) * f n) (poissonMeasure r) ∧
      ∫ n, (n : ℝ) * f n ∂poissonMeasure r = r * ∫ n, f (n + 1) ∂poissonMeasure r := by
  have h : Integrable (fun n ↦ f (n + 1)) (poissonMeasure r) :=
    integrable_of_abs_le fun n ↦ hf (n + 1)
  exact ⟨integrable_smul_poissonMeasure h, by
    simpa using TauCeti.Probability.integral_natCast_smul_poissonMeasure r f⟩

variable {g H : ℕ → ℝ} {C D : ℝ}

/-- The second moment of the right-hand side of a Stein equation. -/
private theorem integral_sq_eq_of_stein (hg : ∀ n, |g n| ≤ C) (hH : ∀ n, |H n| ≤ D)
    (h : ∀ n, r * g (n + 1) - n * g n = H n) :
    ∫ n, H n ^ 2 ∂poissonMeasure r =
      r * -∫ n, g (n + 1) * (H (n + 1) - H n) ∂poissonMeasure r := by
  have e (n : ℕ) : H n ^ 2 = r * (g (n + 1) * H n) - n * (g n * H n) := by
    linear_combination -(H n) * h n
  have i1 := integrable_of_abs_le (r := r) (abs_mul_le (fun n ↦ hg (n + 1)) hH)
  have i2 := integrable_of_abs_le (r := r) (abs_mul_le (fun n ↦ hg (n + 1)) fun n ↦ hH (n + 1))
  obtain ⟨i3, hs⟩ := integrable_and_integral_natCast_mul (r := r) (abs_mul_le hg hH)
  rw [integral_congr_ae (ae_of_all _ e), integral_sub (i1.const_mul _) i3, integral_const_mul, hs]
  rw [← mul_sub, ← integral_sub i1 i2, ← integral_neg]
  congr 2 with n
  ring

/-- The energy of the solution of a Stein equation is at most its correlation with the increments
of the right-hand side. -/
private theorem integral_sq_le_of_stein (hg : ∀ n, |g n| ≤ C)
    (h : ∀ n, r * g (n + 1) - n * g n = H n) : ∫ n, g (n + 1) ^ 2 ∂poissonMeasure r ≤
      -∫ n, g (n + 1) * (H (n + 1) - H n) ∂poissonMeasure r := by
  let f (n : ℕ) : ℝ := g (n + 1) * g (n + 1) - g n * g (n + 1)
  let q (n : ℕ) : ℝ := g (n + 1) * g (n + 1) - g (n + 1) * g (n + 2)
  have hq (i j n : ℕ) : |g (n + i) * g (n + j)| ≤ C * C :=
    abs_mul_le (fun n ↦ hg (n + i)) (fun n ↦ hg (n + j)) n
  have hf (n : ℕ) : |f n| ≤ C * C + C * C := (abs_sub _ _).trans (add_le_add (hq 1 1 n) (hq 0 1 n))
  have i1 : Integrable (fun n ↦ g (n + 1) ^ 2) (poissonMeasure r) :=
    integrable_of_abs_le fun n ↦ (congrArg abs (sq _)).trans_le (hq 1 1 n)
  have i2 : Integrable (fun n ↦ f (n + 1)) (poissonMeasure r) :=
    integrable_of_abs_le fun n ↦ hf (n + 1)
  have i3 : Integrable q (poissonMeasure r) :=
    integrable_of_abs_le fun n ↦ (abs_sub _ _).trans (add_le_add (hq 1 1 n) (hq 1 2 n))
  obtain ⟨i4, hs⟩ := integrable_and_integral_natCast_mul (r := r) hf
  have e (n : ℕ) : -(g (n + 1) * (H (n + 1) - H n)) = g (n + 1) ^ 2 + (n * f n + r * q n) := by
    have := h (n + 1)
    push_cast at this
    simp only [f, q]
    linear_combination g (n + 1) * this - g (n + 1) * h n
  have h0 : 0 ≤ ∫ n, (f (n + 1) + q n) ∂poissonMeasure r := by
    refine integral_nonneg fun n ↦ ?_
    simp only [f, q, Pi.zero_apply]
    linarith [sq_nonneg (g (n + 2) - g (n + 1)), sub_sq (g (n + 2)) (g (n + 1)),
      sq (g (n + 2)), sq (g (n + 1))]
  rw [← integral_neg, integral_congr_ae (ae_of_all _ e),
    integral_add i1 (i4.fun_add (i3.const_mul _))]
  rw [integral_add i4 (i3.const_mul _), hs]
  rw [integral_const_mul, ← mul_add, ← integral_add i2 i3]
  exact le_add_of_nonneg_right (mul_nonneg r.coe_nonneg h0)

/-- The Poincaré inequality for a bounded function, with Bochner integrals. -/
private theorem integral_sub_sq_poissonMeasure_le {h : ℕ → ℝ} {M : ℝ≥0} (hM : ∀ n, |h n| ≤ M) :
    ∫ n, (h n - ∫ n, h n ∂poissonMeasure r) ^ 2 ∂poissonMeasure r ≤
      r * ∫ n, (h (n + 1) - h n) ^ 2 ∂poissonMeasure r := by
  have hd (n : ℕ) : |h (n + 1) - h n| ≤ ((M + M : ℝ≥0) : ℝ) :=
    (abs_sub _ _).trans (add_le_add (hM _) (hM _))
  obtain ⟨g, hg, hgh⟩ := exists_poisson_stein_solution (f := h) r hd
  set m := ∫ n, h n ∂poissonMeasure r
  have hH (n : ℕ) : |h n - m| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM n) le_rfl)
  have h2 := integral_sq_le_of_stein (r := r) hg hgh
  rw [integral_sq_eq_of_stein hg hH hgh]
  simp only [sub_sub_sub_cancel_right] at h2 ⊢
  refine mul_le_mul_of_nonneg_left ?_ r.coe_nonneg
  have i1 := integrable_of_abs_le (r := r)
    (abs_mul_le (fun n ↦ hg (n + 1)) fun n ↦ hg (n + 1))
  have i2 := integrable_of_abs_le (r := r) (abs_mul_le hd hd)
  simp only [← sq] at i1 i2
  have h3 : -(2 * ∫ n, g (n + 1) * (h (n + 1) - h n) ∂poissonMeasure r) ≤
      ∫ n, g (n + 1) ^ 2 ∂poissonMeasure r + ∫ n, (h (n + 1) - h n) ^ 2 ∂poissonMeasure r := by
    rw [← integral_const_mul, ← integral_neg, ← integral_add i1 i2]
    refine integral_mono ((integrable_of_abs_le
      (abs_mul_le (fun n ↦ hg (n + 1)) hd)).const_mul 2).neg (i1.add i2) fun n ↦ ?_
    linarith [sq_nonneg (g (n + 1) + (h (n + 1) - h n)), add_sq (g (n + 1)) (h (n + 1) - h n)]
  linarith

/-- **The Poincaré inequality for the Poisson law.** For `π ~ Po(r)` and every function `h` on `ℕ`,
`Var h(π) ≤ r 𝔼 (h (π + 1) - h π)²`. Both sides may be infinite. -/
theorem evariance_poissonMeasure_le (r : ℝ≥0) (h : ℕ → ℝ) :
    evariance h (poissonMeasure r) ≤
      r * ∫⁻ n, ENNReal.ofReal ((h (n + 1) - h n) ^ 2) ∂poissonMeasure r := by
  refine evariance_le_of_forall_truncation_le .of_discrete fun k ↦ ?_
  let g (k n : ℕ) : ℝ := max (-k) (min k (h n))
  change evariance (g k) _ ≤ _
  have hk (n : ℕ) : |g k n| ≤ ((k : ℝ≥0) : ℝ) := abs_max_neg_min_left_le k.cast_nonneg _
  have hL : MemLp (g k) 2 (poissonMeasure r) := .of_bound .of_discrete k (ae_of_all _ hk)
  have hd (n : ℕ) : |g k (n + 1) - g k n| ≤ |h (n + 1) - h n| := by
    simp only [g]
    grind
  have hi : Integrable (fun n ↦ (g k (n + 1) - g k n) ^ 2) (poissonMeasure r) :=
    .of_bound .of_discrete ((k + k) ^ 2) (ae_of_all _ fun n ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hk (n + 1)) (hk n))) 2)
  rw [← ofReal_variance hL, variance_eq_integral .of_discrete]
  refine (ENNReal.ofReal_le_ofReal (integral_sub_sq_poissonMeasure_le hk)).trans ?_
  rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n ↦ sq_nonneg _)]
  exact mul_le_mul_right (lintegral_mono fun n ↦ ENNReal.ofReal_le_ofReal (sq_le_sq.2 (hd n))) _

end ProbabilityTheory

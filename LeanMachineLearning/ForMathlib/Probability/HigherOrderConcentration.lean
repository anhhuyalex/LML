/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Probability.LogSobolevMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.MomentTail

/-!
# Concentration of functions with a bounded higher derivative

A function on the line whose derivative of some order is bounded, such as a polynomial, need not be
Lipschitz, and its exponential moments can be infinite. Its moments are still controlled: the `L^q`
Poincaré inequality can be applied repeatedly to the derivatives, and Markov's inequality for a
moment of the best order gives a tail bound. The results hold for every probability measure on `ℝ`
that satisfies a logarithmic Sobolev inequality.

## Main results

* `ProbabilityTheory.memLp_and_lpNorm_sub_integral_le_sum_iteratedDeriv`: the moments in terms of
  the means of the derivatives.
* `ProbabilityTheory.measureReal_le_abs_sub_integral_le_exp_of_iteratedDeriv`: the tail bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.6.
-/

public section

open MeasureTheory Real Filter Finset
open scoped ContDiff ENNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {C q : ℝ}

/-- **Moments of a function in terms of its derivatives.** Let `μ` be a probability measure on `ℝ`
that satisfies the logarithmic Sobolev inequality with constant `C`, and let `r = √(C (q - 1))`. If
the derivative of order `d + 1` of the smooth function `f` is in `L^q`, then `f ∈ L^q` and
`‖f - E f‖_q ≤ ∑_{k=1}^{d} r^k |E f^{(k)}| + r^{d+1} ‖f^{(d+1)}‖_q`. -/
theorem memLp_and_lpNorm_sub_integral_le_sum_iteratedDeriv (h : μ.LogSobolevInequality C)
    (hC : 0 ≤ C) (hq : 2 ≤ q) (d : ℕ) (hf : ContDiff ℝ ∞ f)
    (hd : MemLp (iteratedDeriv (d + 1) f) (ENNReal.ofReal q) μ) :
    MemLp f (ENNReal.ofReal q) μ ∧
      lpNorm (fun x => f x - ∫ y, f y ∂μ) (ENNReal.ofReal q) μ ≤
        ∑ k ∈ range d, √(C * (q - 1)) ^ (k + 1) * |∫ x, iteratedDeriv (k + 1) f x ∂μ| +
          √(C * (q - 1)) ^ (d + 1) * lpNorm (iteratedDeriv (d + 1) f) (ENNReal.ofReal q) μ := by
  set r := √(C * (q - 1))
  have hr : 0 ≤ C * (q - 1) := mul_nonneg hC (by linarith)
  have key {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : MemLp (deriv g) (ENNReal.ofReal q) μ) :
      MemLp g (ENNReal.ofReal q) μ ∧ lpNorm (fun x => g x - ∫ y, g y ∂μ) (ENNReal.ofReal q) μ ≤
        r * lpNorm (deriv g) (ENNReal.ofReal q) μ := by
    have h1 := h.memLp_and_lpNorm_sub_integral_sq_le hC hq hg
      (by simpa only [← norm_deriv_eq_norm_fderiv] using hg'.norm)
    simp only [← norm_deriv_eq_norm_fderiv, lpNorm_norm hg'.aestronglyMeasurable] at h1
    refine ⟨h1.1, ?_⟩
    rw [← sq_sqrt hr, ← mul_pow] at h1
    exact le_of_sq_le_sq h1.2 (mul_nonneg (sqrt_nonneg _) lpNorm_nonneg)
  induction d generalizing f with
  | zero => simpa [iteratedDeriv_one] using key hf (by simpa [iteratedDeriv_one] using hd)
  | succ d ih =>
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    simp only [iteratedDeriv_succ' (n := d + 1)] at hd ⊢
    obtain ⟨h1, h2⟩ := ih hf' hd
    obtain ⟨h3, h4⟩ := key hf h1
    refine ⟨h3, h4.trans ?_⟩
    have hq1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
    have h5 : lpNorm (deriv f) (ENNReal.ofReal q) μ ≤ |∫ x, deriv f x ∂μ| +
        lpNorm (fun x => deriv f x - ∫ y, deriv f y ∂μ) (ENNReal.ofReal q) μ := by
      have h6 := lpNorm_add_le (f := fun _ : ℝ => ∫ y, deriv f y ∂μ)
        (g := fun x => deriv f x - ∫ y, deriv f y ∂μ) (μ := μ) (memLp_const _) hq1
      rw [lpNorm_const (by positivity) (IsProbabilityMeasure.ne_zero μ)] at h6
      simpa [Pi.add_def] using h6
    rw [sum_range_succ']
    have h8 (k : ℕ) : iteratedDeriv (k + 1 + 1) f = iteratedDeriv (k + 1) (deriv f) :=
      iteratedDeriv_succ'
    simp only [h8, zero_add, iteratedDeriv_one, pow_one]
    refine (mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h2 _))
      (sqrt_nonneg _)).trans_eq ?_
    rw [mul_add, mul_add, mul_sum, sum_congr rfl fun k _ => (by ring :
      r * (r ^ (k + 1) * |∫ x, iteratedDeriv (k + 1) (deriv f) x ∂μ|) =
        r ^ (k + 1 + 1) * |∫ x, iteratedDeriv (k + 1) (deriv f) x ∂μ|)]
    ring

/-- **Concentration of a function with a bounded derivative of order `d + 1`.** Let `μ` be a
probability measure on `ℝ` that satisfies the logarithmic Sobolev inequality with constant `C > 0`,
and let `|f^{(d+1)}| ≤ M`. If `|E f^{(k)}| u^k ≤ t` for `1 ≤ k ≤ d` and `M u^{d+1} ≤ t`, then
`P (|f - E f| ≥ t) ≤ exp (1 - u² / (C (e (d + 1))²))`. -/
theorem measureReal_le_abs_sub_integral_le_exp_of_iteratedDeriv (h : μ.LogSobolevInequality C)
    (hC : 0 < C) (d : ℕ) (hf : ContDiff ℝ ∞ f) {M t u : ℝ}
    (hM : ∀ x, |iteratedDeriv (d + 1) f x| ≤ M) (ht : 0 < t) (hu : 0 ≤ u)
    (hk : ∀ k ∈ range d, |∫ x, iteratedDeriv (k + 1) f x ∂μ| * u ^ (k + 1) ≤ t)
    (hMu : M * u ^ (d + 1) ≤ t) :
    μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|} ≤ exp (1 - u ^ 2 / (C * (exp 1 * (d + 1)) ^ 2)) := by
  set s := u ^ 2 / (C * (exp 1 * (d + 1)) ^ 2) with hs
  rcases le_or_gt s 1 with hs1 | hs1
  · exact measureReal_le_one.trans (one_le_exp (by linarith))
  have hq : 2 ≤ 1 + s := by linarith
  have hr : √(C * (1 + s - 1)) = u / (exp 1 * (d + 1)) := by
    rw [add_sub_cancel_left, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hs]
    field_simp
  have hcont : Continuous (iteratedDeriv (d + 1) f) :=
    hf.continuous_iteratedDeriv _ (by exact_mod_cast le_top)
  have hd : MemLp (iteratedDeriv (d + 1) f) (ENNReal.ofReal (1 + s)) μ :=
    .of_bound hcont.aestronglyMeasurable M (ae_of_all _ hM)
  obtain ⟨h1, h2⟩ := memLp_and_lpNorm_sub_integral_le_sum_iteratedDeriv h hC.le hq d hf hd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hMq : lpNorm (iteratedDeriv (d + 1) f) (ENNReal.ofReal (1 + s)) μ ≤ M := by
    have h3 := lpNorm_mono_real (f := iteratedDeriv (d + 1) f) (μ := μ)
      (p := ENNReal.ofReal (1 + s)) (memLp_const M) hM
    rw [lpNorm_const (by simpa using by linarith) (IsProbabilityMeasure.ne_zero μ)] at h3
    simpa only [probReal_univ, one_rpow, mul_one, norm_of_nonneg hM0] using h3
  have hD : (1 : ℝ) ≤ exp 1 * (d + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hterm {a : ℝ} (k : ℕ) (ha : a * u ^ (k + 1) ≤ t) (ha0 : 0 ≤ a) :
      (u / (exp 1 * (d + 1))) ^ (k + 1) * a ≤ t / (exp 1 * (d + 1)) := by
    rw [div_pow, div_mul_eq_mul_div, mul_comm _ a]
    exact div_le_div₀ ht.le ha (by positivity) (le_self_pow₀ hD (by simp))
  have hsum : exp 1 * lpNorm (fun x => f x - ∫ y, f y ∂μ) (ENNReal.ofReal (1 + s)) μ ≤ t := by
    rw [hr] at h2
    have h3 := h2.trans (add_le_add (sum_le_sum fun k hkd => hterm k (hk k hkd) (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left hMq (by positivity)).trans (hterm d hMu hM0)))
    rw [sum_const, card_range, nsmul_eq_mul, ← add_one_mul] at h3
    refine (mul_le_mul_of_nonneg_left h3 (exp_pos 1).le).trans_eq ?_
    field_simp
  refine (measureReal_le_exp_neg_of_exp_one_mul_lpNorm_le (by linarith) ht
    (h1.sub (memLp_const _)) hsum).trans (exp_le_exp.2 (by linarith))

end ProbabilityTheory

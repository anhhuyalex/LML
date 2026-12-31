/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.NormMoments
public import TauCeti.Probability.Distributions.Gaussian.Stein.SecondOrder
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TracialPolynomial
import TauCeti.Algebra.Polynomial.Eval.Monotone
import TauCeti.Algebra.Polynomial.Eval.Sign
import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane

/-!
# Normal approximation of traces of polynomials of Gaussian elements

Let `Z` be a standard Gaussian vector and `A` a linear map to a normed algebra with a continuous
trace `τ`, for example to matrices. The random variable `τ (p (A Z))`, for a polynomial `p`, is
close to a normal one in the Wasserstein distance when its variance is not too small. This is
Chatterjee's second-order Poincaré inequality, with the derivatives of `x ↦ τ (p (A x))` bounded by
a second seminorm `F` which plays the role of the Hilbert–Schmidt norm.

For a symmetric `N × N` matrix with independent entries of variance `1 / N` one has `F 1 = √N`,
`K = √(2 / N)` and `E ‖A Z‖` is bounded, so the distance is of order `1 / N`: the eigenvalue
statistic `∑ p (λᵢ)` satisfies a central limit theorem without any normalization by `√N`.

## Main results

* `ContDiff.wassersteinEDist_map_standardize_stdGaussian_le`: the second-order Poincaré inequality
  for a function which is not centred and has any positive variance.
* `ProbabilityTheory.wassersteinEDist_map_standardize_map_aeval_le`: the bound for traces.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
* R. van Handel, *Probability in High Dimension*, Theorem 9.20, Lemma 9.26 and Proposition 9.25.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial TauCeti
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma iteratedFDeriv_two_mul_sub_const {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c m : ℝ) (x : E) :
    iteratedFDeriv ℝ 2 (fun x => c * (f x - m)) x = c • iteratedFDeriv ℝ 2 f x := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := 2) (a := c)
    (hf.sub contDiff_const : ContDiff ℝ 2 fun x => f x - m).contDiffAt (x := x)
  rw [iteratedFDeriv_sub_const one_le_two] at h
  exact h

private lemma fderiv_mul_sub_const {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c m : ℝ) (x : E) :
    fderiv ℝ (fun x => c * (f x - m)) x = c • fderiv ℝ f x := by
  rw [fderiv_const_mul ((hf.differentiable two_ne_zero x).sub_const _), fderiv_sub_const]

private lemma integral_norm_smul_pow_four_rpow {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure Ω) (g : Ω → G) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, ‖c • g x‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ) = c * (∫ x, ‖g x‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg hc, integral_const_mul]
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity)]
  congr 1
  simpa using Real.pow_rpow_inv_natCast hc four_ne_zero

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The second-order Poincaré inequality for a standardized function.** Let `f` be a `C²` function
whose second derivative grows at most polynomially, and let `V > 0` be the variance of `f (Z)`, for
a standard Gaussian vector `Z`. The Wasserstein distance from the law of `(f (Z) - E f (Z)) / √V` to
`N(0, 1)` is at most `3 / √(2π) V⁻¹ (E ‖∇² f (Z)‖⁴)^{1/4} (E ‖∇ f (Z)‖⁴)^{1/4}`. -/
theorem ContDiff.wassersteinEDist_map_standardize_stdGaussian_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hf2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hv : Var[f; stdGaussian E] ≠ 0) :
    wassersteinEDist 1 ((stdGaussian E).map fun x =>
        (√Var[f; stdGaussian E])⁻¹ * (f x - ∫ y, f y ∂stdGaussian E)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(2 * Real.pi) * (Var[f; stdGaussian E])⁻¹ *
        (∫ x, ‖iteratedFDeriv ℝ 2 f x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) *
          (∫ x, ‖fderiv ℝ f x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ)) := by
  set V := Var[f; stdGaussian E] with hV
  set c := (√V)⁻¹ with hc
  have hV0 : 0 < V := (variance_nonneg f _).lt_of_ne' hv
  have hc0 : 0 ≤ c := by positivity
  have hmem : MemLp f 2 (stdGaussian E) := by
    refine (evariance_lt_top_iff_memLp hf.continuous.aestronglyMeasurable).1 ?_
    refine lt_top_iff_ne_top.2 fun h => hv ?_
    rw [hV, variance, h, ENNReal.toReal_top]
  have hint : Integrable f (stdGaussian E) := hmem.integrable one_le_two
  have h2 := iteratedFDeriv_two_mul_sub_const hf c (∫ y, f y ∂stdGaussian E)
  have hcc : c * c = V⁻¹ := by rw [hc, ← mul_inv, Real.mul_self_sqrt hV0.le]
  have key := (contDiff_const.mul (hf.sub contDiff_const) :
    ContDiff ℝ 2 fun x => c * (f x - ∫ y, f y ∂stdGaussian E)).wassersteinEDist_map_stdGaussian_le
      ?_ ?_ ?_
  · simp only [h2, fderiv_mul_sub_const hf] at key
    rw [integral_norm_smul_pow_four_rpow _ (iteratedFDeriv ℝ 2 f) hc0,
      integral_norm_smul_pow_four_rpow _ (fderiv ℝ f) hc0] at key
    refine key.trans_eq (congrArg _ ?_)
    rw [← hcc]
    ring
  · obtain ⟨C, m, hC⟩ := hf2
    refine ⟨c * C, m, fun x => ?_⟩
    rw [h2, norm_smul, Real.norm_of_nonneg hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) hc0
  · rw [integral_const_mul, integral_sub hint (integrable_const _)]
    simp
  · simp only [mul_pow, integral_const_mul]
    rw [← variance_eq_integral hint.aemeasurable, sq, hcc]
    exact inv_mul_cancel₀ hV0.ne'

namespace ProbabilityTheory

/-- If `‖g‖ ≤ c r (‖A x‖)` for a polynomial `r` with nonnegative coefficients, the fourth moment of
`g` is bounded by the mean of `‖A x‖`. -/
private lemma integral_norm_pow_four_rpow_le {G V : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A : E →L[ℝ] V} {g : E → G} (hgc : Continuous g)
    {r : ℝ[X]} (hr : ∀ k, 0 ≤ r.coeff k) {d : ℕ} (hd : r.natDegree ≤ d) {M : ℝ≥0}
    (hM : ∫ x, ‖A x‖ ∂stdGaussian E ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x, ‖g x‖ ≤ c * r.eval ‖A x‖) :
    (∫ x, ‖g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) ≤
      c * r.eval ((kahaneConst 1 (4 * d) * M : ℝ≥0) : ℝ) := by
  set B := r.eval ((kahaneConst 1 (4 * d) * M : ℝ≥0) : ℝ)
  have hB : 0 ≤ B := eval_nonneg_of_coeff_nonneg hr (NNReal.coe_nonneg _)
  have h1 : eLpNorm g (.ofReal 4) (stdGaussian E) ≤ ENNReal.ofReal (c * B) := by
    refine (eLpNorm_mono_real hgc.aestronglyMeasurable hg).trans ?_
    refine (eLpNorm_const_smul c (fun x => r.eval ‖A x‖) _ _).trans_le ?_
    rw [ENNReal.ofReal_mul hc, Real.eNorm_of_nonneg hc]
    gcongr
    exact eLpNorm_eval_norm_stdGaussian_le A hr hd (by norm_num) hM
  have h2 := integral_norm_rpow_le_toReal_rpow_of_eLpNorm_le four_pos ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  have h3 : ∫ x, ‖g x‖ ^ 4 ∂stdGaussian E ≤ (c * B) ^ 4 := by exact_mod_cast h2
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h3 (by norm_num)).trans_eq ?_
  simpa using Real.pow_rpow_inv_natCast (by positivity : 0 ≤ c * B) four_ne_zero

/-- **Normal approximation of the trace of a polynomial of a Gaussian element.** Let `Z` be a
standard Gaussian vector, `A` a linear map to a normed algebra, `τ` a trace, and `F` a seminorm with
`|τ (a b)| ≤ F a F b`, `F (a b) ≤ ‖a‖ F b` and `F (a b) ≤ F a ‖b‖`. Suppose that `F (A x) ≤ K ‖x‖`,
that `E ‖A Z‖ ≤ M`, and that the coefficients of `q` dominate the absolute values of those of `p`.
If `V > 0` is the variance of `τ (p (A Z))`, the Wasserstein distance from the standardized law of
`τ (p (A Z))` to `N(0, 1)` is at most `3 / √(2π) F 1 K³ V⁻¹ q'' (κ M) q' (κ M)`, where `κ` is the
Kahane–Khintchine constant for the moments of orders `1` and `4 deg q`. -/
theorem wassersteinEDist_map_standardize_map_aeval_le {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] {F : Seminorm ℝ 𝔸} {τ : 𝔸 →L[ℝ] ℝ} {A : E →L[ℝ] 𝔸}
    {p q : ℝ[X]} {K : ℝ} {M : ℝ≥0} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hF : ∀ a b, ‖τ (a * b)‖ ≤ F a * F b) (hl : ∀ a b, F (a * b) ≤ ‖a‖ * F b)
    (hr : ∀ a b, F (a * b) ≤ F a * ‖b‖) (hK0 : 0 ≤ K) (hK : ∀ x, F (A x) ≤ K * ‖x‖)
    (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) (hM : ∫ x, ‖A x‖ ∂stdGaussian E ≤ M)
    (hv : Var[fun x => τ (aeval (A x) p); stdGaussian E] ≠ 0) :
    wassersteinEDist 1 ((stdGaussian E).map fun x =>
        (√Var[fun x => τ (aeval (A x) p); stdGaussian E])⁻¹ *
          (τ (aeval (A x) p) - ∫ y, τ (aeval (A y) p) ∂stdGaussian E)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(2 * Real.pi) * F 1 * K ^ 3 *
        (Var[fun x => τ (aeval (A x) p); stdGaussian E])⁻¹ *
        (derivative (derivative q)).eval ((kahaneConst 1 (4 * q.natDegree) * M : ℝ≥0) : ℝ) *
          (derivative q).eval ((kahaneConst 1 (4 * q.natDegree) * M : ℝ≥0) : ℝ)) := by
  set f := fun x => τ (aeval (A x) p)
  set L := ((kahaneConst 1 (4 * q.natDegree) * M : ℝ≥0) : ℝ)
  have hf : ContDiff ℝ 2 f := τ.contDiff_map_aeval A p 2
  have hpq1 := norm_coeff_derivative_le_of_norm_coeff_le hpq
  have hq1 (k : ℕ) := (norm_nonneg _).trans (hpq1 k)
  have hq2 (k : ℕ) := (norm_nonneg _).trans (norm_coeff_derivative_le_of_norm_coeff_le hpq1 k)
  have hd1 : (derivative q).natDegree ≤ q.natDegree :=
    (natDegree_derivative_le q).trans (Nat.sub_le _ _)
  have hd2 := (natDegree_derivative_le (derivative q)).trans ((Nat.sub_le _ _).trans hd1)
  have hF1 : 0 ≤ F 1 := apply_nonneg F 1
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have h1 := ContinuousLinearMap.norm_fderiv_map_aeval_le hτ hF hl hK0 hK hpq
  have h2 := ContinuousLinearMap.norm_iteratedFDeriv_two_map_aeval_le hτ hF hl hr hK0 hK hpq
  have hgrowth : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m := by
    refine ⟨K ^ 2 * ((derivative (derivative q)).eval 1 *
      (1 + ‖A‖) ^ (derivative (derivative q)).natDegree), (derivative (derivative q)).natDegree,
      fun x => (h2 x).trans ?_⟩
    have h3 : ‖A x‖ ≤ (1 + ‖A‖) * (1 + ‖x‖) :=
      (A.le_opNorm x).trans (by nlinarith [norm_nonneg A, norm_nonneg x])
    have h4 : 1 ≤ (1 + ‖A‖) * (1 + ‖x‖) := by nlinarith [norm_nonneg A, norm_nonneg x]
    rw [mul_assoc, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (eval_le_eval_of_coeff_nonneg _ (fun k _ => hq2 k) (norm_nonneg _) h3).trans
      (eval_le_eval_one_mul_pow_natDegree_of_coeff_nonneg _ (fun k _ => hq2 k) h4)
  refine (hf.wassersteinEDist_map_standardize_stdGaussian_le hgrowth hv).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h5 := integral_norm_pow_four_rpow_le (hf.continuous_iteratedFDeriv le_rfl) hq2 hd2 hM
    (sq_nonneg K) h2
  have h6 := integral_norm_pow_four_rpow_le (hf.continuous_fderiv two_ne_zero) hq1 hd1 hM
    (by positivity) h1
  have h7 : 0 ≤ (derivative (derivative q)).eval L := eval_nonneg_of_coeff_nonneg hq2 hL
  have hV : 0 ≤ (Var[f; stdGaussian E])⁻¹ := inv_nonneg.2 (variance_nonneg _ _)
  calc _ ≤ 3 / √(2 * Real.pi) * (Var[f; stdGaussian E])⁻¹ *
        (K ^ 2 * (derivative (derivative q)).eval L) * (F 1 * K * (derivative q).eval L) := by
        gcongr
    _ = _ := by ring

end ProbabilityTheory

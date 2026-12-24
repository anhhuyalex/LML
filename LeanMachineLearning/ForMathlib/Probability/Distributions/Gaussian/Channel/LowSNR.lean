/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The Gaussian channel at low signal-to-noise ratio

The observation `o = A z + ξ`, with `ξ` a standard Gaussian vector and `z` distributed as `ν`, has
law of density `D(o) = ∫ exp(⟨o, A z⟩ - ‖A z‖² / 2) ∂ν z` with respect to the standard Gaussian,
and the posterior mean of `z` is `N(o) / D(o)`, where `N(o) = ∫ exp(⟨o, A z⟩ - ‖A z‖² / 2) z ∂ν z`.
If `ν` is centred with covariance `C` and has a square-exponential moment, then as `A → 0`

`𝔼 ⟨u, N / D⟩⟨w, N / D⟩ = ∫ ⟨u, N⟩⟨w, N⟩ / D ∂γ = ⟨A C u, A C w⟩ + o(‖A‖²)`.

The prior may depend on a further variable `y`, and the expansion may be averaged over `y`.

## Main results

* `ProbabilityTheory.tendsto_integral_posteriorMean_outer_lowSNR`: the expansion above, averaged
  over a kernel of priors.

## References

This is the first order term of the minimum mean square error at vanishing signal-to-noise ratio
(Guo, Wu, Shamai and Verdú, *Estimation in Gaussian noise: properties of the minimum mean-square
error*, 2011), stated for matrix-valued ratios. It is proved here by dominated convergence.
-/

public section

open MeasureTheory Filter Real
open scoped Topology RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {Y E F : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The likelihood ratio of the observation `o` for the signal `z`. -/
local notation "ℒ[" A ", " o ", " z "]" => Real.exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2)

/-- `|eᵗ - 1 - t| ≤ t² e^{|t|}`. -/
private lemma abs_exp_sub_one_sub_le (t : ℝ) : |exp t - 1 - t| ≤ t ^ 2 * exp |t| := by
  rcases le_or_gt |t| 1 with h | h
  · exact (abs_exp_sub_one_sub_id_le h).trans
      (le_mul_of_one_le_right (sq_nonneg t) (one_le_exp (abs_nonneg t)))
  have ht : (1 : ℝ) ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h.le
  rw [abs_of_nonneg (by linarith [add_one_le_exp t])]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    nlinarith [exp_pos t]
  · have h1 : exp t ≤ 1 := exp_le_one_iff.2 h0.le
    have h2 : -t ≤ t ^ 2 := by rw [abs_of_neg h0] at h; nlinarith
    exact (by linarith : exp t - 1 - t ≤ t ^ 2).trans
      (le_mul_of_one_le_right (sq_nonneg t) (one_le_exp (abs_nonneg t)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
/-- The remainder of the first order expansion of the likelihood ratio, weighted by `‖z‖`. -/
private lemma norm_mul_abs_likelihood_sub_le {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] F}
    (hA1 : ‖A‖ ≤ 1) (hA : ‖A‖ ^ 2 ≤ c / 2) (o : F) (z : E) :
    ‖z‖ * |ℒ[A, o, z] - 1 - ⟪o, A z⟫| ≤
      ‖A‖ ^ 2 * (‖z‖ * ((‖z‖ + ‖z‖ ^ 2) ^ 2 + ‖z‖ ^ 2 / 2) * exp (c / 2 * ‖z‖ ^ 2)) *
        ((1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c)) := by
  set a := ‖A‖ with ha
  set t : ℝ := ⟪o, A z⟫ - ‖A z‖ ^ 2 / 2 with ht
  have ha0 : 0 ≤ a := norm_nonneg A
  have hAz : ‖A z‖ ≤ a * ‖z‖ := A.le_opNorm z
  have hAz2 : ‖A z‖ ^ 2 ≤ a ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hAz 2
  have hinner : |⟪o, A z⟫| ≤ a * (‖o‖ * ‖z‖) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hAz (norm_nonneg o)).trans_eq (by ring))
  have htabs : |t| ≤ a * (‖o‖ * ‖z‖) + a ^ 2 * ‖z‖ ^ 2 / 2 := by
    refine (abs_sub _ _).trans (add_le_add hinner ?_)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have htlin : |t| ≤ a * ((1 + ‖o‖) * (‖z‖ + ‖z‖ ^ 2)) := by
    refine htabs.trans ?_
    have h1 : a ^ 2 * ‖z‖ ^ 2 ≤ a * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [mul_nonneg ha0 (norm_nonneg z), mul_nonneg ha0 (sq_nonneg ‖z‖),
      mul_nonneg (mul_nonneg ha0 (norm_nonneg o)) (sq_nonneg ‖z‖)]
  have hexp : exp |t| ≤ exp (c / 2 * ‖z‖ ^ 2) * exp (a ^ 2 * ‖o‖ ^ 2 / c) := by
    rw [← exp_add]
    refine exp_le_exp.2 (htabs.trans ?_)
    have hyoung : a * (‖o‖ * ‖z‖) ≤ c / 4 * ‖z‖ ^ 2 + a ^ 2 * ‖o‖ ^ 2 / c := by
      have h := two_mul_le_add_sq (c / 2 * ‖z‖) (a * ‖o‖)
      have he : c / 4 * ‖z‖ ^ 2 + a ^ 2 * ‖o‖ ^ 2 / c
          = ((c / 2 * ‖z‖) ^ 2 + (a * ‖o‖) ^ 2) / c := by field_simp; ring
      rw [he, le_div_iff₀ hc]
      linarith
    have hz : a ^ 2 * ‖z‖ ^ 2 ≤ c / 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    linarith
  have hrem : |exp t - 1 - ⟪o, A z⟫|
      ≤ (a * ((1 + ‖o‖) * (‖z‖ + ‖z‖ ^ 2))) ^ 2 *
          (exp (c / 2 * ‖z‖ ^ 2) * exp (a ^ 2 * ‖o‖ ^ 2 / c))
        + a ^ 2 * ‖z‖ ^ 2 / 2 := by
    have he : exp t - 1 - ⟪o, A z⟫ = (exp t - 1 - t) - ‖A z‖ ^ 2 / 2 := by rw [ht]; ring
    rw [he]
    refine (abs_sub _ _).trans (add_le_add ((abs_exp_sub_one_sub_le t).trans ?_) ?_)
    · refine mul_le_mul ?_ hexp (exp_pos _).le (sq_nonneg _)
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) htlin 2
    · rw [abs_of_nonneg (by positivity)]
      linarith
  refine (mul_le_mul_of_nonneg_left hrem (norm_nonneg z)).trans ?_
  have h1 : 1 ≤ exp (c / 2 * ‖z‖ ^ 2) * exp (a ^ 2 * ‖o‖ ^ 2 / c) * (1 + ‖o‖) ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_exp (by positivity)))
      (one_le_pow₀ (by linarith [norm_nonneg o]))
  nlinarith [mul_le_mul_of_nonneg_left h1
    (by positivity : (0 : ℝ) ≤ a ^ 2 * ‖z‖ * (‖z‖ ^ 2 / 2))]

/-- The weight `‖z‖ ((‖z‖ + ‖z‖²)² + ‖z‖² / 2) e^{c ‖z‖² / 2}` is at most a multiple of
`e^{c ‖z‖²}`. -/
private lemma exists_weight_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2) := by
  set b : ℝ := c / 2 with hb
  have hb0 : 0 < b := by positivity
  have hpow (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      r ^ n ≤ (1 + n.factorial / b ^ n) * exp (b * r ^ 2) := by
    have h1 : (b * r ^ 2) ^ n / n.factorial ≤ exp (b * r ^ 2) :=
      pow_div_factorial_le_exp _ (by positivity) n
    have h2 : (r ^ 2) ^ n ≤ n.factorial / b ^ n * exp (b * r ^ 2) := by
      rw [div_le_iff₀ (by positivity), mul_pow] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : r ^ n ≤ 1 + (r ^ 2) ^ n := by
      rcases le_or_gt r 1 with h | h
      · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (by positivity))
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ h.le (by lia)).trans (le_add_of_nonneg_left zero_le_one)
    have h4 : 1 ≤ exp (b * r ^ 2) := one_le_exp (by positivity)
    nlinarith
  set k : ℕ → ℝ := fun n => 1 + n.factorial / b ^ n with hk
  have hk0 (n : ℕ) : 0 ≤ k n := by positivity
  refine ⟨k 1 + k 2 + 2 * k 3 + 2 * k 4 + k 5, by positivity, fun r hr => ?_⟩
  have hsplit : exp (c * r ^ 2) = exp (b * r ^ 2) * exp (b * r ^ 2) := by
    rw [← exp_add]; congr 1; rw [hb]; ring
  have hone : 1 ≤ exp (b * r ^ 2) := one_le_exp (by positivity)
  have h1 : r ^ 1 ≤ k 1 * exp (b * r ^ 2) := hpow 1 r hr
  have h2 : r ^ 2 ≤ k 2 * exp (b * r ^ 2) := hpow 2 r hr
  have h3 : r ^ 3 ≤ k 3 * exp (b * r ^ 2) := hpow 3 r hr
  have h4 : r ^ 4 ≤ k 4 * exp (b * r ^ 2) := hpow 4 r hr
  have h5 : r ^ 5 ≤ k 5 * exp (b * r ^ 2) := hpow 5 r hr
  rw [pow_one] at h1
  have hpoly : r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) ≤ 2 * r ^ 3 + 2 * r ^ 4 + r ^ 5 := by
    nlinarith [pow_nonneg hr 3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hpoly.trans ?_) (exp_pos _).le
    nlinarith [mul_nonneg (hk0 1) (exp_pos (b * r ^ 2)).le,
      mul_nonneg (hk0 2) (exp_pos (b * r ^ 2)).le]
  · have h6 : k 2 * exp (b * r ^ 2) ≤ (k 1 + k 2 + 2 * k 3 + 2 * k 4 + k 5) * exp (c * r ^ 2) := by
      refine mul_le_mul (by linarith [hk0 1, hk0 3, hk0 4, hk0 5]) ?_ (exp_pos _).le
        (by positivity)
      rw [hsplit]
      exact le_mul_of_one_le_right (exp_pos _).le hone
    exact h2.trans h6
  · exact h1.trans (mul_le_mul_of_nonneg_right
      (by linarith [hk0 2, hk0 3, hk0 4, hk0 5]) (exp_pos _).le)

/-- The normalisation of the posterior. -/
local notation "𝒟[" μ ", " A ", " o "]" => ∫ z, ℒ[A, o, z] ∂μ

/-- The unnormalised posterior mean of `⟪u, z⟫`. -/
local notation "𝒩[" μ ", " A ", " o ", " u "]" => ∫ z, ℒ[A, o, z] * ⟪u, z⟫ ∂μ

/-- The covariance operator of a centred law, applied to `u`. -/
local notation "𝒞[" μ ", " u "]" => ∫ z, ⟪u, z⟫ • z ∂μ

section Prior

variable {μ : Measure E} [IsProbabilityMeasure μ] {c K : ℝ} {A : E →L[ℝ] F} {u : E}

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The likelihood ratio times a function with slower square-exponential growth is integrable. -/
private lemma integrable_likelihood_mul (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) {g : E → ℝ} (hg : Measurable g)
    (hgK : ∀ z, |g z| ≤ K * exp (c / 2 * ‖z‖ ^ 2)) (A : E →L[ℝ] F) (o : F) :
    Integrable (fun z => ℒ[A, o, z] * g z) μ := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hgK 0)) (exp_pos _)
  refine (hint.const_mul (K * exp ((‖A‖ * ‖o‖) ^ 2 / (2 * c)))).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  have h1 : ⟪o, A z⟫ - ‖A z‖ ^ 2 / 2 ≤ (‖A‖ * ‖o‖) ^ 2 / (2 * c) + c / 2 * ‖z‖ ^ 2 := by
    have h2 : ⟪o, A z⟫ ≤ ‖A‖ * ‖o‖ * ‖z‖ :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg o)).trans_eq (by ring))
    have h3 : ‖A‖ * ‖o‖ * ‖z‖ ≤ (‖A‖ * ‖o‖) ^ 2 / (2 * c) + c / 2 * ‖z‖ ^ 2 := by
      have h := two_mul_le_add_sq (‖A‖ * ‖o‖) (c * ‖z‖)
      have he : (‖A‖ * ‖o‖) ^ 2 / (2 * c) + c / 2 * ‖z‖ ^ 2
          = ((‖A‖ * ‖o‖) ^ 2 + (c * ‖z‖) ^ 2) / (2 * c) := by field_simp
      rw [he, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg ‖A z‖]
  rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  refine (mul_le_mul (exp_le_exp.2 h1) (hgK z) (abs_nonneg _) (exp_pos _).le).trans_eq ?_
  have h4 : exp (c / 2 * ‖z‖ ^ 2) * exp (c / 2 * ‖z‖ ^ 2) = exp (c * ‖z‖ ^ 2) := by
    rw [← exp_add]; congr 1; ring
  rw [exp_add, ← h4]; ring

/- `K` is a constant supplied by `exists_weight_le`. -/
variable (hw : ∀ r : ℝ, 0 ≤ r →
  r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
    r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
include hw

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [IsProbabilityMeasure μ] in
private lemma integrable_sq_norm (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) :
    Integrable (fun z : E => ‖z‖ ^ 2) μ :=
  (hint.const_mul K).mono' (by fun_prop) (ae_of_all _ fun z => by
    rw [norm_of_nonneg (sq_nonneg _)]; exact (hw _ (norm_nonneg z)).2.1)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
private lemma norm_covariance_le (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (u : E) :
    ‖𝒞[μ, u]‖ ≤ ‖u‖ * (K * ∫ z, exp (c * ‖z‖ ^ 2) ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hint.const_mul K).const_mul _) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪u, z⟫| * ‖z‖ ≤ ‖u‖ * ‖z‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖u‖ * ‖z‖ ^ 2 := by ring
    _ ≤ ‖u‖ * (K * exp (c * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hw _ (norm_nonneg z)).2.1 (norm_nonneg u)

omit [IsProbabilityMeasure μ] [MeasurableSpace F] [BorelSpace F] in
/-- To first order in `A`, the unnormalised posterior mean is `⟪o, A (C u)⟫`. -/
private lemma abs_numerator_sub_le (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ)
    (hmean : ∫ z, z ∂μ = 0) (hA1 : ‖A‖ ≤ 1) (hA : ‖A‖ ^ 2 ≤ c / 2) (o : F) (u : E) :
    |𝒩[μ, A, o, u] - ⟪o, A 𝒞[μ, u]⟫| ≤
      ‖u‖ * ‖A‖ ^ 2 * (K * ∫ z, exp (c * ‖z‖ ^ 2) ∂μ) *
        ((1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hw ‖(0 : E)‖
    (norm_nonneg _)).2.2) (exp_pos _)
  have hz1 : Integrable (fun z : E => z) μ :=
    (hint.const_mul K).mono' (by fun_prop) (ae_of_all _ fun z =>
      (hw _ (norm_nonneg z)).2.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
        (by nlinarith [sq_nonneg ‖z‖])) hK))
  have hu0 : ∫ z, ⟪u, z⟫ ∂μ = 0 := by rw [integral_inner hz1, hmean, inner_zero_right]
  have hLu : Integrable (fun z => ℒ[A, o, z] * ⟪u, z⟫) μ :=
    integrable_likelihood_mul (K := ‖u‖ * K) hc hint (by fun_prop) (fun z =>
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (hw _ (norm_nonneg z)).2.2 (norm_nonneg u)).trans_eq (by ring))) A o
  have hCu : Integrable (fun z => ⟪u, z⟫ • z) μ :=
    ((integrable_sq_norm hw hint).const_mul ‖u‖).mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [norm_smul, Real.norm_eq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
  have hlin : ⟪o, A 𝒞[μ, u]⟫ = ∫ z, ⟪o, A z⟫ * ⟪u, z⟫ ∂μ := by
    rw [← A.integral_comp_comm hCu, ← integral_inner (A.integrable_comp hCu)]
    simp only [map_smul, real_inner_smul_right, mul_comm]
  have hoAu : Integrable (fun z => ⟪o, A z⟫ * ⟪u, z⟫) μ := by
    refine ((A.integrable_comp hCu).const_inner o).congr (ae_of_all _ fun z => ?_)
    simp only [map_smul, real_inner_smul_right, mul_comm]
  have hsub : 𝒩[μ, A, o, u] - ⟪o, A 𝒞[μ, u]⟫
      = ∫ z, (ℒ[A, o, z] - 1 - ⟪o, A z⟫) * ⟪u, z⟫ ∂μ := by
    have hu1 : Integrable (fun z => ⟪u, z⟫) μ := hz1.const_inner u
    simp only [sub_mul, one_mul]
    rw [integral_sub (by exact hLu.sub hu1) hoAu, integral_sub hLu hu1, hu0, sub_zero, hlin]
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun z => ‖u‖ * ‖A‖ ^ 2 * (K * exp (c * ‖z‖ ^ 2)) *
    ((1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c)))
    (((hint.const_mul K).const_mul _).mul_const _) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    refine (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u z) (abs_nonneg _)).trans ?_
    have h := (norm_mul_abs_likelihood_sub_le hc hA1 hA o z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw _ (norm_nonneg z)).1
        (sq_nonneg _)) (by positivity))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg u)).trans_eq (by ring)
  · rw [integral_mul_const, integral_const_mul, integral_const_mul]

omit [IsProbabilityMeasure μ] [MeasurableSpace F] [BorelSpace F] in
private lemma abs_numerator_le (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ)
    (hmean : ∫ z, z ∂μ = 0) (hA1 : ‖A‖ ≤ 1) (hA : ‖A‖ ^ 2 ≤ c / 2) (o : F) (u : E) :
    |𝒩[μ, A, o, u]| ≤ 2 * ‖u‖ * ‖A‖ * (K * ∫ z, exp (c * ‖z‖ ^ 2) ∂μ) *
        ((1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c)) := by
  set B := K * ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hB
  set W := (1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c) with hW
  have h1 := abs_numerator_sub_le hw hc hint hmean hA1 hA o u
  have hC := norm_covariance_le hw hint u
  have hB0 : 0 ≤ ‖u‖ * B := (norm_nonneg _).trans hC
  have hoW : ‖o‖ ≤ W := by
    have h2 : ‖o‖ ≤ (1 + ‖o‖) ^ 2 := by nlinarith [norm_nonneg o]
    exact h2.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity)))
  have h3 : |⟪o, A 𝒞[μ, u]⟫| ≤ ‖u‖ * ‖A‖ * B * W := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hoW ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hC (norm_nonneg A))) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h4 : ‖u‖ * ‖A‖ ^ 2 * B * W ≤ ‖u‖ * ‖A‖ * B * W := by
    have h5 : ‖A‖ ^ 2 ≤ ‖A‖ := by nlinarith [norm_nonneg A]
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hB0)
      (by positivity : 0 ≤ W)
    linarith
  have h7 := abs_sub_abs_le_abs_sub 𝒩[μ, A, o, u] ⟪o, A 𝒞[μ, u]⟫
  linarith

omit [MeasurableSpace F] [BorelSpace F] in
/-- The normalisation is bounded below, by Jensen's inequality. -/
private lemma inv_denominator_le (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ)
    (hmean : ∫ z, z ∂μ = 0) (hA : ‖A‖ ^ 2 ≤ c) (o : F) :
    0 < 𝒟[μ, A, o] ∧ (𝒟[μ, A, o])⁻¹ ≤ ∫ z, exp (c * ‖z‖ ^ 2) ∂μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hw ‖(0 : E)‖
    (norm_nonneg _)).2.2) (exp_pos _)
  have hz1 : Integrable (fun z : E => z) μ :=
    (hint.const_mul K).mono' (by fun_prop) (ae_of_all _ fun z =>
      (hw _ (norm_nonneg z)).2.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
        (by nlinarith [sq_nonneg ‖z‖])) hK))
  have hL : Integrable (fun z => ℒ[A, o, z]) μ := by
    simpa using integrable_likelihood_mul (K := 1) (g := fun _ => 1) hc hint measurable_const
      (fun z => by rw [abs_one, one_mul]; exact one_le_exp (by positivity)) A o
  have hsq : Integrable (fun z => ‖A z‖ ^ 2 / 2) μ := by
    refine ((integrable_sq_norm hw hint).const_mul (‖A‖ ^ 2)).mono' (by fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [norm_of_nonneg (by positivity), ← mul_pow]
    exact (half_le_self (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm z) 2)
  have hoA : Integrable (fun z => ⟪o, A z⟫) μ := (A.integrable_comp hz1).const_inner o
  have hmeant : ∫ z, (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) ∂μ = -∫ z, ‖A z‖ ^ 2 / 2 ∂μ := by
    rw [integral_sub hoA hsq, integral_inner (A.integrable_comp hz1), A.integral_comp_comm hz1,
      hmean, map_zero, inner_zero_right, zero_sub]
  have hjensen : exp (-∫ z, ‖A z‖ ^ 2 / 2 ∂μ) ≤ 𝒟[μ, A, o] := by
    rw [← hmeant]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hoA.sub hsq) hL
  refine ⟨(exp_pos _).trans_le hjensen, (inv_anti₀ (exp_pos _) hjensen).trans ?_⟩
  rw [← exp_neg, neg_neg]
  have hle (z : E) : ‖A z‖ ^ 2 / 2 ≤ c * ‖z‖ ^ 2 := by
    have h1 : ‖A z‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm z) 2
    have h2 := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖z‖)
    linarith [sq_nonneg ‖A z‖]
  have hexp : Integrable (fun z => exp (‖A z‖ ^ 2 / 2)) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (hle z))
  refine (convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hsq hexp).trans ?_
  exact integral_mono hexp hint fun z => exp_le_exp.2 (hle z)

end Prior

/-- `(1 + r)⁴ e^{b r²}` is integrable against the standard Gaussian for `b` small. -/
private lemma exists_integrable_weight :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≤ b₀,
      Integrable (fun o : F => (1 + ‖o‖) ^ 4 * exp (b * ‖o‖ ^ 2)) (stdGaussian F) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian F)
  refine ⟨C / 2, by positivity, fun b hb => ?_⟩
  refine (hint.const_mul (exp (16 / (C / 2)))).mono' (by fun_prop) (ae_of_all _ fun o => ?_)
  rw [norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖o‖) ^ 4 ≤ exp (4 * ‖o‖) := by
    rw [show (4 : ℝ) * ‖o‖ = (4 : ℕ) * ‖o‖ by norm_num, exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ‖o‖]) 4
  have h2 : 4 * ‖o‖ + b * ‖o‖ ^ 2 ≤ 16 / (C / 2) + C * ‖o‖ ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖o‖)
    have h4 : 4 * ‖o‖ ≤ 16 / (C / 2) + C / 2 * ‖o‖ ^ 2 := by
      have h := two_mul_le_add_sq 4 (C / 2 * ‖o‖)
      have he : 16 / (C / 2) + C / 2 * ‖o‖ ^ 2 = (4 ^ 2 + (C / 2 * ‖o‖) ^ 2) / (C / 2) := by
        field_simp; ring
      rw [he, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (C / 2 * ‖o‖ - 4), mul_nonneg hC.le (norm_nonneg o)]
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add]
  exact exp_le_exp.2 h2

/-- The covariance of two linear functionals of a standard Gaussian vector. -/
private lemma integral_inner_mul_inner_stdGaussian (p q : F) :
    ∫ o, ⟪o, p⟫ * ⟪o, q⟫ ∂(stdGaussian F) = ⟪p, q⟫ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h := covarianceBilin_apply (IsGaussian.memLp_two_id (μ := stdGaussian F)) p q
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  rw [h]
  simp [integral_id_stdGaussian, real_inner_comm]

/-- The pointwise limit: `⟪u, N/‖A‖⟫⟪w, N/‖A‖⟫ / D` differs from its linearisation by `o(1)`. -/
private lemma tendsto_ratio_sub {α : Type*} {l : Filter α} {a n n' m m' d : α → ℝ} {B : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hd : Tendsto d l (𝓝 1)) (hn' : ∀ᶠ x in l, |n' x| ≤ B)
    (hm : ∀ᶠ x in l, |m x| ≤ B) (hm' : ∀ᶠ x in l, |m' x| ≤ B)
    (h : ∀ᶠ x in l, |n x - m x| ≤ B * a x) (h' : ∀ᶠ x in l, |n' x - m' x| ≤ B * a x) :
    Tendsto (fun x => n x * n' x / d x - m x * m' x) l (𝓝 0) := by
  have hBa : Tendsto (fun x => B * a x) l (𝓝 0) := by simpa using ha.const_mul B
  have h1 : Tendsto (fun x => n x - m x) l (𝓝 0) := squeeze_zero_norm' h hBa
  have h2 : Tendsto (fun x => n' x - m' x) l (𝓝 0) := squeeze_zero_norm' h' hBa
  have hdi : Tendsto (fun x => (d x)⁻¹) l (𝓝 1) := by simpa using hd.inv₀ one_ne_zero
  have hbdd {f g : α → ℝ} (hf : Tendsto f l (𝓝 0)) (hg : ∀ᶠ x in l, |g x| ≤ B) :
      Tendsto (fun x => f x * g x) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => |f x| * B) ?_ (by simpa using hf.abs.mul_const B)
    filter_upwards [hg] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : Tendsto (fun x => (n x - m x) * n' x * (d x)⁻¹) l (𝓝 0) := by
    simpa using (hbdd h1 hn').mul hdi
  have h4 : Tendsto (fun x => (n' x - m' x) * m x * (d x)⁻¹) l (𝓝 0) := by
    simpa using (hbdd h2 hm).mul hdi
  have h5 : Tendsto (fun x => ((d x)⁻¹ - 1) * m x * m' x) l (𝓝 0) := by
    have h0 : Tendsto (fun x => (d x)⁻¹ - 1) l (𝓝 0) := by simpa using hdi.sub_const 1
    exact hbdd (hbdd h0 hm) hm'
  have := (h3.add h4).add h5
  simp only [add_zero] at this
  exact this.congr fun x => by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] in
/-- The normalisation of the posterior tends to one. -/
private lemma tendsto_denominator {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (o : F) :
    Tendsto (fun A : E →L[ℝ] F => 𝒟[μ, A, o]) (𝓝 0) (𝓝 1) := by
  have h1 : (∫ z, ℒ[(0 : E →L[ℝ] F), o, z] ∂μ) = 1 := by simp
  rw [← h1]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => exp (‖o‖ ^ 2 / (2 * c)) * exp (c * ‖z‖ ^ 2))
    (Eventually.of_forall fun A => by fun_prop) ?_ (hint.const_mul _)
    (ae_of_all _ fun z => (Continuous.tendsto (by fun_prop) _))
  filter_upwards [Metric.closedBall_mem_nhds (0 : E →L[ℝ] F) (lt_min one_pos hc)] with A hA
  rw [mem_closedBall_zero_iff, le_min_iff] at hA
  refine ae_of_all _ fun z => ?_
  rw [norm_of_nonneg (exp_pos _).le, ← exp_add]
  refine exp_le_exp.2 ?_
  have h2 : ⟪o, A z⟫ ≤ ‖o‖ * ‖z‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((A.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) hA.1)) (norm_nonneg o))
  have h3 : ‖o‖ * ‖z‖ ≤ ‖o‖ ^ 2 / (2 * c) + c * ‖z‖ ^ 2 := by
    have h := two_mul_le_add_sq ‖o‖ (c * ‖z‖)
    have he : ‖o‖ ^ 2 / (2 * c) + c / 2 * ‖z‖ ^ 2 = (‖o‖ ^ 2 + (c * ‖z‖) ^ 2) / (2 * c) := by
      field_simp
    have h4 : ‖o‖ * ‖z‖ ≤ ‖o‖ ^ 2 / (2 * c) + c / 2 * ‖z‖ ^ 2 := by
      rw [he, le_div_iff₀ (by positivity)]; linarith
    linarith [mul_nonneg hc.le (sq_nonneg ‖z‖)]
  nlinarith [sq_nonneg ‖A z‖]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The expansion for one prior: the limit for fixed `y`, together with a bound which is uniform
in `A` and integrable in `y` after averaging. -/
private lemma lowSNR_fixed {μ : Measure E} [IsProbabilityMeasure μ] {c K b₀ : ℝ} (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hmean : ∫ z, z ∂μ = 0) (u v : E) {A : E →L[ℝ] F} (hA1 : ‖A‖ ≤ 1) (hA : ‖A‖ ^ 2 ≤ c / 2)
    (hAb : 2 * ‖A‖ ^ 2 / c ≤ b₀) (o : F) :
    |𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o] / ‖A‖ ^ 2| ≤
      4 * ‖u‖ * ‖v‖ * K ^ 2 * (∫ z, exp (c * ‖z‖ ^ 2) ∂μ) ^ 3 *
        ((1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)) := by
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  set W := (1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c) with hW
  have hX0 : 0 ≤ X := integral_nonneg fun _ => (exp_pos _).le
  have hD := inv_denominator_le hw hc hint hmean (by linarith [sq_nonneg ‖A‖] : ‖A‖ ^ 2 ≤ c) o
  have hW2 : W ^ 2 ≤ (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2) := by
    rw [hW, mul_pow, ← pow_mul, ← exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    exact le_of_eq_of_le (by push_cast; ring)
      (mul_le_mul_of_nonneg_right hAb (sq_nonneg ‖o‖))
  have hn (x : E) : |𝒩[μ, A, o, x]| ≤ 2 * ‖x‖ * ‖A‖ * (K * X) * W :=
    abs_numerator_le hw hc hint hmean hA1 hA o x
  rcases eq_or_ne A 0 with rfl | hA0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      abs_zero]
    positivity
  have ha : 0 < ‖A‖ ^ 2 := by positivity
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_div, abs_of_pos hD.1, abs_mul, div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul (hn u) (hn v) (abs_nonneg _) (by positivity)) hD.2
    (inv_nonneg.2 hD.1.le) (by positivity)).trans ?_
  refine le_of_eq_of_le (show _ = 4 * ‖u‖ * ‖v‖ * K ^ 2 * X ^ 3 * ‖A‖ ^ 2 * W ^ 2 by ring) ?_
  refine (mul_le_mul_of_nonneg_left hW2 (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
/-- The conditions of smallness on `A` hold near zero. -/
private lemma eventually_small {c b₀ : ℝ} (hc : 0 < c) (hb₀ : 0 < b₀) :
    ∀ᶠ A : E →L[ℝ] F in 𝓝[≠] 0,
      A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀ := by
  have h0 : Tendsto (fun A : E →L[ℝ] F => ‖A‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun A : E →L[ℝ] F => ‖A‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa using h0.pow 2
  have h3 : Tendsto (fun A : E →L[ℝ] F => 2 * ‖A‖ ^ 2 / c) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (h2.const_mul 2).div_const c
  filter_upwards [self_mem_nhdsWithin, h0.eventually (ge_mem_nhds one_pos),
    h2.eventually (ge_mem_nhds (half_pos hc)), h3.eventually (ge_mem_nhds hb₀)]
    with A hA0 hA1 hA hAb
  exact ⟨hA0, hA1, hA, hAb⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- Bounds on the rescaled numerator, on its linearisation and on their difference. -/
private lemma abs_rescaled_numerator_le {μ : Measure E} {c K : ℝ}
    (hc : 0 < c) (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hmean : ∫ z, z ∂μ = 0) {A : E →L[ℝ] F} (hA0 : A ≠ 0) (hA1 : ‖A‖ ≤ 1)
    (hA : ‖A‖ ^ 2 ≤ c / 2) (o : F) (x : E) {B : ℝ}
    (hB : 2 * ‖x‖ * (K * ∫ z, exp (c * ‖z‖ ^ 2) ∂μ) * ((1 + ‖o‖) ^ 2 * exp (‖o‖ ^ 2)) ≤ B) :
    |𝒩[μ, A, o, x] / ‖A‖| ≤ B ∧ |⟪o, A 𝒞[μ, x]⟫ / ‖A‖| ≤ B ∧
      |𝒩[μ, A, o, x] / ‖A‖ - ⟪o, A 𝒞[μ, x]⟫ / ‖A‖| ≤ B * ‖A‖ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  set W₀ := (1 + ‖o‖) ^ 2 * exp (‖o‖ ^ 2) with hW₀
  have hX0 : 0 ≤ X := integral_nonneg fun _ => (exp_pos _).le
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hoW : ‖o‖ ≤ W₀ := by
    have h2 : ‖o‖ ≤ (1 + ‖o‖) ^ 2 := by nlinarith [norm_nonneg o]
    exact h2.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity)))
  have hW : (1 + ‖o‖) ^ 2 * exp (‖A‖ ^ 2 * ‖o‖ ^ 2 / c) ≤ W₀ := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
    rw [div_le_iff₀ hc, mul_comm (‖o‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hxB : ‖x‖ * (K * X) * W₀ ≤ B := le_trans (le_of_le_of_eq
    (le_mul_of_one_le_left (by positivity) one_le_two) (by ring)) hB
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    refine (abs_numerator_le hw hc hint hmean hA1 hA o x).trans ?_
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans ?_
    exact le_of_eq_of_le (show _ = 2 * ‖x‖ * (K * X) * W₀ * ‖A‖ by ring)
      (mul_le_mul_of_nonneg_right hB (norm_nonneg A))
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    have h1 : |⟪o, A 𝒞[μ, x]⟫| ≤ ‖x‖ * (K * X) * ‖o‖ * ‖A‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_covariance_le hw hint x) (norm_nonneg A)))
        (norm_nonneg o)).trans_eq (by ring))
    refine h1.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hxB) (norm_nonneg A))
    exact mul_le_mul_of_nonneg_left hoW (by positivity)
  · rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    refine (abs_numerator_sub_le hw hc hint hmean hA1 hA o x).trans ?_
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans ?_
    exact le_of_eq_of_le (show _ = ‖x‖ * (K * X) * W₀ * ‖A‖ * ‖A‖ by ring)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB (norm_nonneg A))
        (norm_nonneg A))

omit [MeasurableSpace F] [BorelSpace F] in
/-- The pointwise limit of the integrand, for a fixed observation. -/
private lemma tendsto_ratio_at {μ : Measure E} [IsProbabilityMeasure μ] {c K : ℝ} (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hmean : ∫ z, z ∂μ = 0) (u v : E) {b₀ : ℝ}
    (hsmall : ∀ᶠ A : E →L[ℝ] F in 𝓝[≠] 0,
      A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀) (o : F) :
    Tendsto (fun A : E →L[ℝ] F =>
      (𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]
        - ⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫) / ‖A‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  set B := 2 * (‖u‖ + ‖v‖) * (K * X) * ((1 + ‖o‖) ^ 2 * exp (‖o‖ ^ 2)) with hB
  have hX0 : 0 ≤ X := integral_nonneg fun _ => (exp_pos _).le
  have hB' {x : E} (hx : ‖x‖ ≤ ‖u‖ + ‖v‖) :
      2 * ‖x‖ * (K * X) * ((1 + ‖o‖) ^ 2 * exp (‖o‖ ^ 2)) ≤ B := by
    rw [hB]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx zero_le_two) (mul_nonneg hK hX0)) (by positivity)
  have hu := fun (A : E →L[ℝ] F)
      (h : A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀) =>
    abs_rescaled_numerator_le hc hint hK hw hmean h.1 h.2.1 h.2.2.1 o u
      (hB' (le_add_of_nonneg_right (norm_nonneg v)))
  have hv := fun (A : E →L[ℝ] F)
      (h : A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀) =>
    abs_rescaled_numerator_le hc hint hK hw hmean h.1 h.2.1 h.2.2.1 o v
      (hB' (le_add_of_nonneg_left (norm_nonneg u)))
  have h := tendsto_ratio_sub (l := 𝓝[≠] (0 : E →L[ℝ] F)) (a := fun A => ‖A‖)
    (n := fun A => 𝒩[μ, A, o, u] / ‖A‖) (n' := fun A => 𝒩[μ, A, o, v] / ‖A‖)
    (m := fun A => ⟪o, A 𝒞[μ, u]⟫ / ‖A‖) (m' := fun A => ⟪o, A 𝒞[μ, v]⟫ / ‖A‖)
    (d := fun A => 𝒟[μ, A, o]) (B := B) (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
    ((tendsto_denominator hc hint o).mono_left nhdsWithin_le_nhds)
    (hsmall.mono fun A h => (hv A h).1)
    (hsmall.mono fun A h => (hu A h).2.1) (hsmall.mono fun A h => (hv A h).2.1)
    (hsmall.mono fun A h => (hu A h).2.2) (hsmall.mono fun A h => (hv A h).2.2)
  exact h.congr fun A => by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- The linearised second moment is of order `‖A‖²`. -/
private lemma abs_linear_le {μ : Measure E} {c K b₀ : ℝ} (hb₀ : 0 < b₀)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hX1 : 1 ≤ ∫ z, exp (c * ‖z‖ ^ 2) ∂μ) (u v : E) (A : E →L[ℝ] F) (o : F) :
    |⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫| ≤
      ‖u‖ * ‖v‖ * K ^ 2 * (∫ z, exp (c * ‖z‖ ^ 2) ∂μ) ^ 3 * ‖A‖ ^ 2 *
        ((1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)) := by
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hC (x : E) : |⟪o, A 𝒞[μ, x]⟫| ≤ ‖x‖ * ‖A‖ * (K * X) * ‖o‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_covariance_le hw hint x) (norm_nonneg A)))
      (norm_nonneg o)).trans_eq (by ring))
  have hw0 : ‖o‖ ^ 2 ≤ (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2) := by
    have h1 : ‖o‖ ^ 2 ≤ (1 + ‖o‖) ^ 4 := by
      have h2 : (1 + ‖o‖) ^ 2 ≤ (1 + ‖o‖) ^ 4 :=
        pow_le_pow_right₀ (by linarith [norm_nonneg o]) (by norm_num)
      nlinarith [norm_nonneg o]
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  rw [abs_mul]
  refine (mul_le_mul (hC u) (hC v) (abs_nonneg _) (by positivity)).trans ?_
  refine le_of_eq_of_le
    (show _ = ‖u‖ * ‖v‖ * K ^ 2 * ‖A‖ ^ 2 * (X ^ 2 * ‖o‖ ^ 2) by ring) ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hX1 (by norm_num : 2 ≤ 3))
    hw0 (sq_nonneg _) (by positivity)) (by positivity)).trans_eq (by ring)

/-- For small `A ≠ 0` the second moment of the posterior mean is integrable, and its distance to
the linearisation is the integral of a dominated function. -/
private lemma integrable_ratio_and_sub_eq {μ : Measure E} [IsProbabilityMeasure μ] {c K b₀ : ℝ}
    (hc : 0 < c) (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hmean : ∫ z, z ∂μ = 0) (hb₀ : 0 < b₀)
    (hgauss : Integrable (fun o : F => (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)) (stdGaussian F))
    (u v : E) {A : E →L[ℝ] F} (hA0 : A ≠ 0) (hA1 : ‖A‖ ≤ 1) (hA : ‖A‖ ^ 2 ≤ c / 2)
    (hAb : 2 * ‖A‖ ^ 2 / c ≤ b₀) :
    Integrable (fun o => 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]) (stdGaussian F) ∧
      (∀ o : F, |(𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]
          - ⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫) / ‖A‖ ^ 2| ≤
        5 * ‖u‖ * ‖v‖ * K ^ 2 * (∫ z, exp (c * ‖z‖ ^ 2) ∂μ) ^ 3 *
          ((1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2))) ∧
      (∫ o, 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o] ∂(stdGaussian F)
          - ⟪A 𝒞[μ, u], A 𝒞[μ, v]⟫) / ‖A‖ ^ 2
        = ∫ o, (𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]
          - ⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫) / ‖A‖ ^ 2 ∂(stdGaussian F) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  have ha : 0 < ‖A‖ ^ 2 := by positivity
  have hX1 : 1 ≤ X := by
    have h := integral_mono (integrable_const (1 : ℝ)) hint
      fun z => one_le_exp (by positivity : 0 ≤ c * ‖z‖ ^ 2)
    simpa using h
  have hR (o : F) : |𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]| ≤
      4 * ‖u‖ * ‖v‖ * K ^ 2 * X ^ 3 * ‖A‖ ^ 2 * ((1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)) := by
    have h1 := lowSNR_fixed (b₀ := b₀) hc hint hK hw hmean u v hA1 hA hAb o
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, ← hX] at h1
    exact h1.trans_eq (by ring)
  have hG (o : F) := abs_linear_le hb₀ hint hK hw hX1 u v A o
  have hRm : AEStronglyMeasurable
      (fun o => 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]) (stdGaussian F) := by
    have hm (f : E → ℝ) (hf : Measurable f) :
        StronglyMeasurable fun o : F => ∫ z, ℒ[A, o, z] * f z ∂μ :=
      StronglyMeasurable.integral_prod_right' (f := fun p : F × E => ℒ[A, p.1, p.2] * f p.2)
        (by fun_prop : Measurable _).stronglyMeasurable
    have hD : StronglyMeasurable fun o : F => 𝒟[μ, A, o] := by
      simpa using hm (fun _ => 1) measurable_const
    exact (((hm _ (by fun_prop)).measurable.mul (hm _ (by fun_prop)).measurable).div
      hD.measurable).aestronglyMeasurable
  have hRi := (hgauss.const_mul (4 * ‖u‖ * ‖v‖ * K ^ 2 * X ^ 3 * ‖A‖ ^ 2)).mono' hRm
    (ae_of_all _ hR)
  have hGi : Integrable (fun o => ⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫) (stdGaussian F) :=
    (hgauss.const_mul (‖u‖ * ‖v‖ * K ^ 2 * X ^ 3 * ‖A‖ ^ 2)).mono' (by fun_prop)
      (ae_of_all _ hG)
  refine ⟨hRi, fun o => ?_, by
    rw [integral_div, integral_sub hRi hGi, integral_inner_mul_inner_stdGaussian]⟩
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact (abs_sub _ _).trans ((add_le_add (hR o) (hG o)).trans_eq (by ring))

/-- The expansion for one prior, integrated against the law of the observation: a uniform bound
and the limit. -/
private lemma lowSNR_prior {μ : Measure E} [IsProbabilityMeasure μ] {c K b₀ : ℝ} (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    (hmean : ∫ z, z ∂μ = 0) (hb₀ : 0 < b₀)
    (hgauss : Integrable (fun o : F => (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)) (stdGaussian F))
    (u v : E) :
    (∀ A : E →L[ℝ] F, A ≠ 0 → ‖A‖ ≤ 1 → ‖A‖ ^ 2 ≤ c / 2 → 2 * ‖A‖ ^ 2 / c ≤ b₀ →
      Integrable (fun o => 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]) (stdGaussian F) ∧
      |(∫ o, 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o] ∂(stdGaussian F)
          - ⟪A 𝒞[μ, u], A 𝒞[μ, v]⟫) / ‖A‖ ^ 2| ≤
        5 * ‖u‖ * ‖v‖ * K ^ 2 * (∫ z, exp (c * ‖z‖ ^ 2) ∂μ) ^ 3 *
          ∫ o, (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2) ∂(stdGaussian F)) ∧
    Tendsto (fun A : E →L[ℝ] F =>
      (∫ o, 𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o] ∂(stdGaussian F)
        - ⟪A 𝒞[μ, u], A 𝒞[μ, v]⟫) / ‖A‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂μ with hX
  have hsplit (A : E →L[ℝ] F)
      (h : A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀) :=
    integrable_ratio_and_sub_eq hc hint hK hw hmean hb₀ hgauss u v h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨fun A hA0 hA1 hA hAb => ?_, ?_⟩
  · have h := hsplit A ⟨hA0, hA1, hA, hAb⟩
    refine ⟨h.1, ?_⟩
    rw [h.2.2, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hgauss.const_mul _) (ae_of_all _ h.2.1)
  have hsmall : ∀ᶠ A : E →L[ℝ] F in 𝓝[≠] 0,
      A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 2 ∧ 2 * ‖A‖ ^ 2 / c ≤ b₀ := eventually_small hc hb₀
  refine Tendsto.congr' (hsmall.mono fun A h => ((hsplit A h).2.2).symm) ?_
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun (A : E →L[ℝ] F) o => (𝒩[μ, A, o, u] * 𝒩[μ, A, o, v] / 𝒟[μ, A, o]
      - ⟪o, A 𝒞[μ, u]⟫ * ⟪o, A 𝒞[μ, v]⟫) / ‖A‖ ^ 2) (f := fun _ => (0 : ℝ))
    (μ := stdGaussian F) (l := 𝓝[≠] 0)
    (fun o => 5 * ‖u‖ * ‖v‖ * K ^ 2 * X ^ 3 * ((1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2)))
    (hsmall.mono fun A h => by
      have hm := (hsplit A h).1.aestronglyMeasurable
      simp only [div_eq_mul_inv] at hm ⊢
      exact (hm.sub (by fun_prop)).mul_const _)
    (hsmall.mono fun A h => ae_of_all _ (hsplit A h).2.1) (hgauss.const_mul _)
    (ae_of_all _ (tendsto_ratio_at hc hint hK hw hmean u v hsmall))
  simpa using h

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Lowering the exponent of a square-exponential moment, with Jensen's inequality. -/
private lemma exp_moment_of_le (μ : Measure E) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (hint : Integrable (fun z => exp (c * ‖z‖ ^ 2)) μ) :
    Integrable (fun z => exp (c / 3 * ‖z‖ ^ 2)) μ ∧ 1 ≤ ∫ z, exp (c / 3 * ‖z‖ ^ 2) ∂μ ∧
      (∫ z, exp (c / 3 * ‖z‖ ^ 2) ∂μ) ^ 3 ≤ ∫ z, exp (c * ‖z‖ ^ 2) ∂μ := by
  have h3 (z : E) : exp (c / 3 * ‖z‖ ^ 2) ^ 3 = exp (c * ‖z‖ ^ 2) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hi : Integrable (fun z => exp (c / 3 * ‖z‖ ^ 2)) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  refine ⟨hi, ?_, ?_⟩
  · have h := integral_mono (integrable_const (1 : ℝ)) hi
      fun z => one_le_exp (by positivity : 0 ≤ c / 3 * ‖z‖ ^ 2)
    simpa using h
  · have h := (convexOn_pow 3).map_integral_le (μ := μ) (f := fun z => exp (c / 3 * ‖z‖ ^ 2))
      (continuous_pow 3).continuousOn isClosed_Ici
      (ae_of_all _ fun z => Set.mem_Ici.2 (exp_pos _).le) hi
      (by simpa only [Function.comp_def, h3] using hint)
    simpa only [h3] using h

omit [FiniteDimensional ℝ E] in
/-- Measurability in `y` of the second moment of the posterior mean. -/
private lemma stronglyMeasurable_integral_ratio (ν : Kernel Y E) [IsMarkovKernel ν]
    (A : E →L[ℝ] F) (u v : E) :
    StronglyMeasurable fun y => ∫ o, (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪u, z⟫ ∂ν y)
      * (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪v, z⟫ ∂ν y)
      / (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν y) ∂(stdGaussian F) := by
  have hm (f : E → ℝ) (hf : Measurable f) : StronglyMeasurable fun p : Y × F =>
      ∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * f z ∂ν p.1 :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := ν.comap Prod.fst measurable_fst)
      (f := fun q : (Y × F) × E => exp (⟪q.1.2, A q.2⟫ - ‖A q.2‖ ^ 2 / 2) * f q.2)
      (by fun_prop : Measurable _).stronglyMeasurable
  have hD : StronglyMeasurable fun p : Y × F =>
      ∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν p.1 := by
    simpa using hm (fun _ => 1) measurable_const
  refine StronglyMeasurable.integral_prod_right' (ν := stdGaussian F) (f := fun p : Y × F =>
    (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪u, z⟫ ∂ν p.1)
      * (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪v, z⟫ ∂ν p.1)
      / (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν p.1)) ?_
  exact (((hm _ (by fun_prop)).measurable.mul (hm _ (by fun_prop)).measurable).div
    hD.measurable).stronglyMeasurable

omit [MeasurableSpace F] [BorelSpace F] in
/-- The linearised term of the main theorem: measurability and a bound. -/
private lemma covariance_term (lam : Measure Y) (ν : Kernel Y E) {c K : ℝ}
    (hK : 0 ≤ K)
    (hw : ∀ r : ℝ, 0 ≤ r →
      r * ((r + r ^ 2) ^ 2 + r ^ 2 / 2) * exp (c / 2 * r ^ 2) ≤ K * exp (c * r ^ 2) ∧
        r ^ 2 ≤ K * exp (c * r ^ 2) ∧ r ≤ K * exp (c / 2 * r ^ 2))
    {Z : Y → ℝ} (hgood : ∀ᵐ y ∂lam, Integrable (fun z => exp (c * ‖z‖ ^ 2)) (ν y) ∧
      1 ≤ ∫ z, exp (c * ‖z‖ ^ 2) ∂ν y ∧ (∫ z, exp (c * ‖z‖ ^ 2) ∂ν y) ^ 3 ≤ Z y)
    (u v : E) (A : E →L[ℝ] F) :
    AEStronglyMeasurable
        (fun y => ⟪A (∫ z, ⟪u, z⟫ • z ∂ν y), A (∫ z, ⟪v, z⟫ • z ∂ν y)⟫) lam ∧
      ∀ᵐ y ∂lam, ‖⟪A (∫ z, ⟪u, z⟫ • z ∂ν y), A (∫ z, ⟪v, z⟫ • z ∂ν y)⟫‖ ≤
        ‖u‖ * ‖v‖ * K ^ 2 * ‖A‖ ^ 2 * Z y := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hm (x : E) : StronglyMeasurable fun y => ∫ z, ⟪x, z⟫ • z ∂ν y :=
    StronglyMeasurable.integral_kernel (by fun_prop : Measurable _).stronglyMeasurable
  refine ⟨((A.continuous.comp_stronglyMeasurable (hm u)).inner
    (A.continuous.comp_stronglyMeasurable (hm v))).aestronglyMeasurable, ?_⟩
  filter_upwards [hgood] with y h
  set X := ∫ z, exp (c * ‖z‖ ^ 2) ∂ν y with hX
  have hC (x : E) : ‖A (∫ z, ⟪x, z⟫ • z ∂ν y)‖ ≤ ‖A‖ * (‖x‖ * (K * X)) :=
    (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_covariance_le hw h.1 x) (norm_nonneg A))
  have hX0 : 0 ≤ X := zero_le_one.trans h.2.1
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hC u) (hC v) (norm_nonneg _)
    (by positivity)).trans ?_)
  refine le_of_eq_of_le (show _ = ‖u‖ * ‖v‖ * K ^ 2 * ‖A‖ ^ 2 * X ^ 2 by ring) ?_
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ h.2.1 (by norm_num : 2 ≤ 3)).trans h.2.2) (by positivity)

/-- **The Gaussian channel at low signal-to-noise ratio.** Let `ν y` be a centred law with
covariance `C y`, such that `∫ exp (c ‖z‖²) ∂ν y` is integrable in `y` for some `c > 0`. Observe
`A z` in standard Gaussian noise. Then the second moment of the posterior mean, averaged over `y`,
is `∫ ⟪A (C y u), A (C y v)⟫ + o(‖A‖²)` as `A → 0`. -/
theorem tendsto_integral_posteriorMean_outer_lowSNR (lam : Measure Y) (ν : Kernel Y E)
    [IsMarkovKernel ν] {c : ℝ} (hc : 0 < c) (hmean : ∀ᵐ y ∂lam, ∫ z, z ∂ν y = 0)
    (hint : ∀ᵐ y ∂lam, Integrable (fun z => exp (c * ‖z‖ ^ 2)) (ν y))
    (hX : Integrable (fun y => ∫ z, exp (c * ‖z‖ ^ 2) ∂ν y) lam) (u v : E) :
    Tendsto (fun A : E →L[ℝ] F =>
      (∫ y, ∫ o, (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪u, z⟫ ∂ν y)
            * (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪v, z⟫ ∂ν y)
            / (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν y) ∂(stdGaussian F) ∂lam
        - ∫ y, ⟪A (∫ z, ⟪u, z⟫ • z ∂ν y), A (∫ z, ⟪v, z⟫ • z ∂ν y)⟫ ∂lam) / ‖A‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hc3 : 0 < c / 3 := by positivity
  obtain ⟨K, hK, hw⟩ := exists_weight_le hc3
  obtain ⟨b₀, hb₀, hg⟩ := exists_integrable_weight (F := F)
  set I := ∫ o, (1 + ‖o‖) ^ 4 * exp (b₀ * ‖o‖ ^ 2) ∂(stdGaussian F) with hI
  set X := fun y => ∫ z, exp (c / 3 * ‖z‖ ^ 2) ∂ν y
  set Z := fun y => ∫ z, exp (c * ‖z‖ ^ 2) ∂ν y
  set J := fun (A : E →L[ℝ] F) y => ∫ o, (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪u, z⟫ ∂ν y)
    * (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * ⟪v, z⟫ ∂ν y)
    / (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν y) ∂(stdGaussian F)
  set T := fun (A : E →L[ℝ] F) y =>
    ⟪A (∫ z, ⟪u, z⟫ • z ∂ν y), A (∫ z, ⟪v, z⟫ • z ∂ν y)⟫
  have hgood : ∀ᵐ y ∂lam, Integrable (fun z => exp (c / 3 * ‖z‖ ^ 2)) (ν y) ∧
      (∫ z, z ∂ν y = 0) ∧ 1 ≤ X y ∧ X y ^ 3 ≤ Z y := by
    filter_upwards [hmean, hint] with y hy hiy
    exact ⟨(exp_moment_of_le (ν y) hc hiy).1, hy, (exp_moment_of_le (ν y) hc hiy).2⟩
  have hJm A : AEStronglyMeasurable (J A) lam :=
    (stronglyMeasurable_integral_ratio ν A u v).aestronglyMeasurable
  have hfix := hgood.mono fun y h => lowSNR_prior (μ := ν y) (u := u) (v := v) hc3 h.1 hK hw
    h.2.1 hb₀ (hg b₀ le_rfl)
  have hT (A : E →L[ℝ] F) := covariance_term lam ν hK hw (Z := Z)
    (hgood.mono fun y h => ⟨h.1, h.2.2⟩) u v A
  have hsmall := eventually_small (E := E) (F := F) hc3 hb₀
  have hHb (A : E →L[ℝ] F) (h : A ≠ 0 ∧ ‖A‖ ≤ 1 ∧ ‖A‖ ^ 2 ≤ c / 3 / 2 ∧
      2 * ‖A‖ ^ 2 / (c / 3) ≤ b₀) :
      ∀ᵐ y ∂lam, ‖(J A y - T A y) / ‖A‖ ^ 2‖ ≤ 5 * ‖u‖ * ‖v‖ * K ^ 2 * I * Z y := by
    filter_upwards [hgood, hfix] with y hy hy'
    rw [Real.norm_eq_abs]
    refine (hy'.1 A h.1 h.2.1 h.2.2.1 h.2.2.2).2.trans ?_
    refine le_of_eq_of_le
      (show _ = 5 * ‖u‖ * ‖v‖ * K ^ 2 * I * X y ^ 3 by rw [hI]; ring) ?_
    exact mul_le_mul_of_nonneg_left hy.2.2.2 (mul_nonneg (by positivity)
      (integral_nonneg fun o => by positivity))
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := lam) (l := 𝓝[≠] 0)
    (F := fun (A : E →L[ℝ] F) y => (J A y - T A y) / ‖A‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun y => 5 * ‖u‖ * ‖v‖ * K ^ 2 * I * Z y)
    (Eventually.of_forall fun A => by
      simp only [div_eq_mul_inv]; exact ((hJm A).sub (hT A).1).mul_const _)
    (hsmall.mono hHb) (hX.const_mul _) (hfix.mono fun y h => h.2)
  rw [integral_zero] at hlim
  refine hlim.congr' (hsmall.mono fun A h => ?_)
  have hTi : Integrable (T A) lam := (hX.const_mul _).mono' (hT A).1 (hT A).2
  have hHi : Integrable (fun y => (J A y - T A y) / ‖A‖ ^ 2) lam := by
    refine (hX.const_mul _).mono' ?_ (hHb A h)
    simp only [div_eq_mul_inv]; exact ((hJm A).sub (hT A).1).mul_const _
  have hJi : Integrable (J A) lam := by
    refine ((hHi.mul_const (‖A‖ ^ 2)).add hTi).congr (ae_of_all _ fun y => ?_)
    rw [Pi.add_apply, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h.1)),
      sub_add_cancel]
  rw [integral_div, integral_sub hJi hTi]

end ProbabilityTheory

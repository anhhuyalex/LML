/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The participation ratio `⟪e, K⟫² / ‖K‖²` and its first order expansion

For a symmetric matrix `K`, `e = 1` and the Frobenius inner product, `⟪e, K⟫² / ‖K‖²` is the
dimensionality `tr(K)² / tr(K²)` of a representation with kernel `K`. This function is bounded by
`‖e‖²`, so its first order expansion has a quadratic remainder for **every** perturbation, and the
mean of the ratio differs from the ratio of the mean by at most the relative variance. This makes
(9.6)–(9.7) of Zavatone-Veth's thesis rigorous.

## Main results

* `abs_sq_inner_div_norm_sq_sub_le`: the expansion, with constant `48 ‖e‖²`.
* `abs_integral_sq_inner_div_norm_sq_sub_le`: the mean of the ratio.
* `fderiv_sq_div_bilin`, `fderiv_fderiv_sq_div_bilin_apply`: the first two derivatives of
  `x ↦ τ x ^ 2 / β x x` for a linear form `τ` and a symmetric bilinear form `β`, which is
  `tr(K)² / tr(K²)` also off the symmetric matrices.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sq_inner_div_norm_sq_le (e K : E) : ⟪e, K⟫ ^ 2 / ‖K‖ ^ 2 ≤ ‖e‖ ^ 2 := by
  refine div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _) ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e K) 2

/-- The remainder in scalars, when the perturbation is at most half of the base point. -/
private lemma abs_remainder_le_of_small {N M d t a k : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hdN : d ≤ N / 2) (ht : |t| ≤ M * N) (ha : |a| ≤ M * d) (hk : |k| ≤ N * d) :
    |(t + a) ^ 2 / (N ^ 2 + 2 * k + d ^ 2) - t ^ 2 / N ^ 2 -
        (2 * t * a / N ^ 2 - 2 * t ^ 2 * k / N ^ 4)| ≤ 48 * M ^ 2 * d ^ 2 / N ^ 2 := by
  have hk' := abs_le.1 hk
  have hNd : N * d ≤ N * (N / 2) := mul_le_mul_of_nonneg_left hdN hN.le
  have hy : N ^ 2 / 4 ≤ N ^ 2 + 2 * k + d ^ 2 := by
    nlinarith [sq_nonneg (N / 2 - d)]
  have hy0 : 0 < N ^ 2 + 2 * k + d ^ 2 := (by positivity : (0 : ℝ) < N ^ 2 / 4).trans_le hy
  set b := (2 * k + d ^ 2) / N ^ 2 with hb
  have hbd : |b| ≤ 5 / 2 * d / N := by
    have h : |2 * k + d ^ 2| ≤ 5 / 2 * d * N := by
      refine abs_le.2 ⟨by nlinarith [sq_nonneg d], ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hdN hd]
    rw [hb, abs_div, abs_of_pos (pow_pos hN 2), div_le_div_iff₀ (pow_pos hN 2) hN]
    nlinarith [mul_le_mul_of_nonneg_right h hN.le]
  have hid : (t + a) ^ 2 / (N ^ 2 + 2 * k + d ^ 2) - t ^ 2 / N ^ 2 -
      (2 * t * a / N ^ 2 - 2 * t ^ 2 * k / N ^ 4) =
      (a ^ 2 - t ^ 2 * d ^ 2 / N ^ 2 - 2 * t * a * b + 2 * t ^ 2 * k * b / N ^ 2) /
        (N ^ 2 + 2 * k + d ^ 2) := by
    rw [hb]
    field_simp
    ring
  have h1 : a ^ 2 ≤ M ^ 2 * d ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have ht2 : t ^ 2 ≤ M ^ 2 * N ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h2 : t ^ 2 * d ^ 2 / N ^ 2 ≤ M ^ 2 * d ^ 2 := by
    rw [div_le_iff₀ (pow_pos hN 2)]
    nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg d)]
  have h3 : |2 * t * a * b| ≤ 5 * M ^ 2 * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht zero_le_two) ha (abs_nonneg _)
      (by positivity)) hbd (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h4 : |2 * t ^ 2 * k * b / N ^ 2| ≤ 5 * M ^ 2 * d ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (pow_pos hN 2), div_le_iff₀ (pow_pos hN 2)]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 zero_le_two) hk (abs_nonneg _)
      (by positivity)) hbd (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hnum : |a ^ 2 - t ^ 2 * d ^ 2 / N ^ 2 - 2 * t * a * b + 2 * t ^ 2 * k * b / N ^ 2| ≤
      12 * M ^ 2 * d ^ 2 := by
    have h2' : 0 ≤ t ^ 2 * d ^ 2 / N ^ 2 := by positivity
    have h3' := abs_le.1 h3
    have h4' := abs_le.1 h4
    exact abs_le.2 ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
  rw [hid, abs_div, abs_of_pos hy0, div_le_div_iff₀ hy0 (pow_pos hN 2)]
  refine (mul_le_mul_of_nonneg_right hnum (sq_nonneg N)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 48 * M ^ 2 * d ^ 2)]

/-- **First order expansion of the participation ratio**, for every perturbation `δ`. At
`K₀ + δ = 0` the ratio is read as `0`. -/
theorem abs_sq_inner_div_norm_sq_sub_le (e δ : E) {K₀ : E} (hK : K₀ ≠ 0) :
    |⟪e, K₀ + δ⟫ ^ 2 / ‖K₀ + δ‖ ^ 2 - ⟪e, K₀⟫ ^ 2 / ‖K₀‖ ^ 2 -
        (2 * ⟪e, K₀⟫ * ⟪e, δ⟫ / ‖K₀‖ ^ 2 - 2 * ⟪e, K₀⟫ ^ 2 * ⟪K₀, δ⟫ / ‖K₀‖ ^ 4)| ≤
      48 * ‖e‖ ^ 2 * ‖δ‖ ^ 2 / ‖K₀‖ ^ 2 := by
  have hN : 0 < ‖K₀‖ := norm_pos_iff.2 hK
  have ht := abs_real_inner_le_norm e K₀
  have ha := abs_real_inner_le_norm e δ
  have hk := abs_real_inner_le_norm K₀ δ
  rcases le_or_gt ‖δ‖ (‖K₀‖ / 2) with hsmall | hbig
  · have h := abs_remainder_le_of_small hN (norm_nonneg e) (norm_nonneg δ) hsmall ht ha hk
    rwa [← inner_add_right, ← norm_add_sq_real] at h
  have h1 := sq_inner_div_norm_sq_le e (K₀ + δ)
  have h2 := sq_inner_div_norm_sq_le e K₀
  have h10 : 0 ≤ ⟪e, K₀ + δ⟫ ^ 2 / ‖K₀ + δ‖ ^ 2 := by positivity
  have h20 : 0 ≤ ⟪e, K₀⟫ ^ 2 / ‖K₀‖ ^ 2 := by positivity
  set r := ‖δ‖ / ‖K₀‖ with hr
  have hr2 : 1 / 2 ≤ r := by rw [hr, le_div_iff₀ hN]; linarith
  have h3 : |2 * ⟪e, K₀⟫ * ⟪e, δ⟫ / ‖K₀‖ ^ 2| ≤ 2 * ‖e‖ ^ 2 * r := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos hN 2), div_le_iff₀ (pow_pos hN 2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ht zero_le_two) ha (abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [hr]; field_simp
  have h4 : |2 * ⟪e, K₀⟫ ^ 2 * ⟪K₀, δ⟫ / ‖K₀‖ ^ 4| ≤ 2 * ‖e‖ ^ 2 * r := by
    have ht2 : ⟪e, K₀⟫ ^ 2 ≤ (‖e‖ * ‖K₀‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (pow_pos hN 4), div_le_iff₀ (pow_pos hN 4)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ht2 zero_le_two) hk (abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [hr]; field_simp
  rw [show 48 * ‖e‖ ^ 2 * ‖δ‖ ^ 2 / ‖K₀‖ ^ 2 = 48 * ‖e‖ ^ 2 * r ^ 2 by rw [hr]; ring]
  have h3' := abs_le.1 h3
  have h4' := abs_le.1 h4
  have hr1 : ‖e‖ ^ 2 ≤ ‖e‖ ^ 2 * (4 * r ^ 2) :=
    le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have hr3 : ‖e‖ ^ 2 * r ≤ ‖e‖ ^ 2 * (2 * r ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h0 : 0 ≤ ‖e‖ ^ 2 * r ^ 2 := by positivity
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

variable [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The mean participation ratio is the participation ratio of the mean**, up to the relative
variance of the kernel. -/
theorem abs_integral_sq_inner_div_norm_sq_sub_le (e : E) {K : Ω → E} (hK : MemLp K 2 μ)
    (hK0 : ∫ ω, K ω ∂μ ≠ 0) :
    |∫ ω, ⟪e, K ω⟫ ^ 2 / ‖K ω‖ ^ 2 ∂μ - ⟪e, ∫ ω, K ω ∂μ⟫ ^ 2 / ‖∫ ω, K ω ∂μ‖ ^ 2| ≤
      48 * ‖e‖ ^ 2 * (∫ ω, ‖K ω - ∫ x, K x ∂μ‖ ^ 2 ∂μ) / ‖∫ ω, K ω ∂μ‖ ^ 2 := by
  set K₀ := ∫ ω, K ω ∂μ with hK₀
  have hδ : MemLp (fun ω => K ω - K₀) 2 μ := hK.sub (memLp_const _)
  have hδ1 : Integrable (fun ω => K ω - K₀) μ := hδ.integrable one_le_two
  have hδ0 : ∫ ω, (K ω - K₀) ∂μ = 0 := by
    rw [integral_sub (hK.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, ← hK₀, sub_self]
  set L : E →L[ℝ] ℝ := (2 * ⟪e, K₀⟫ / ‖K₀‖ ^ 2) • innerSL ℝ e -
    (2 * ⟪e, K₀⟫ ^ 2 / ‖K₀‖ ^ 4) • innerSL ℝ K₀ with hL
  have hfi : Integrable (fun ω => ⟪e, K ω⟫ ^ 2 / ‖K ω‖ ^ 2) μ := by
    refine Integrable.of_bound ?_ (‖e‖ ^ 2) (.of_forall fun ω => ?_)
    · exact (((hK.aestronglyMeasurable.const_inner (c := e)).aemeasurable.pow_const 2).div
        (hK.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact sq_inner_div_norm_sq_le e (K ω)
  have hLi : Integrable (fun ω => L (K ω - K₀)) μ := L.integrable_comp hδ1
  have hL0 : ∫ ω, L (K ω - K₀) ∂μ = 0 := by rw [L.integral_comp_comm hδ1, hδ0, map_zero]
  have hbound : ∀ ω, ‖⟪e, K ω⟫ ^ 2 / ‖K ω‖ ^ 2 - ⟪e, K₀⟫ ^ 2 / ‖K₀‖ ^ 2 - L (K ω - K₀)‖ ≤
      48 * ‖e‖ ^ 2 / ‖K₀‖ ^ 2 * ‖K ω - K₀‖ ^ 2 := fun ω => by
    have h := abs_sq_inner_div_norm_sq_sub_le e (K ω - K₀) hK0
    rw [add_sub_cancel] at h
    rw [Real.norm_eq_abs, div_mul_eq_mul_div]
    refine le_of_eq_of_le (congrArg abs ?_) h
    simp only [hL, _root_.sub_apply, _root_.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have h := norm_integral_le_of_norm_le (hδ.norm.integrable_sq.const_mul _) (.of_forall hbound)
  rw [integral_sub (f := fun ω => ⟪e, K ω⟫ ^ 2 / ‖K ω‖ ^ 2 - ⟪e, K₀⟫ ^ 2 / ‖K₀‖ ^ 2)
      (hfi.sub (integrable_const _)) hLi, integral_sub hfi (integrable_const _), integral_const,
    probReal_univ, one_smul, hL0, sub_zero, integral_const_mul, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : F →L[ℝ] ℝ)
  (β : F →L[ℝ] F →L[ℝ] ℝ)

/-- `x ↦ τ x ^ 2 / β x x` is smooth where `β x x ≠ 0`. -/
theorem contDiffAt_sq_div_bilin {x : F} (hx : β x x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y => τ y ^ 2 / β y y) x :=
  (τ.contDiff.contDiffAt.pow 2).div (β.contDiff.contDiffAt.clm_apply contDiffAt_id) hx

private lemma hasFDerivAt_bilin_self (hβ : ∀ x y, β x y = β y x) (x : F) :
    HasFDerivAt (fun y => β y y) ((2 : ℝ) • β x) x := by
  refine (β.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv ?_
  ext h
  simp [hβ h x, two_mul]

/-- The derivative of `x ↦ τ x ^ 2 / β x x`. -/
theorem fderiv_sq_div_bilin (hβ : ∀ x y, β x y = β y x) {x : F} (hx : β x x ≠ 0) :
    fderiv ℝ (fun y => τ y ^ 2 / β y y) x
      = (2 * τ x / β x x) • τ - (2 * τ x ^ 2 / β x x ^ 2) • β x := by
  have hτ : HasFDerivAt (fun y => τ y) τ x := τ.hasFDerivAt
  have h := (hτ.pow 2).fun_mul
    (HasDerivAt.comp_hasFDerivAt (f := fun y => β y y) x (hasDerivAt_inv hx)
      (hasFDerivAt_bilin_self β hβ x))
  simp only [Function.comp_def, ← div_eq_mul_inv] at h
  rw [h.fderiv]
  ext v
  simp
  field_simp
  ring

/-- The second derivative of `x ↦ τ x ^ 2 / β x x`. -/
theorem fderiv_fderiv_sq_div_bilin_apply (hβ : ∀ x y, β x y = β y x) {x : F} (hx : β x x ≠ 0)
    (u v : F) :
    fderiv ℝ (fderiv ℝ fun y => τ y ^ 2 / β y y) x u v
      = 2 * τ u * τ v / β x x - 4 * τ x * β x u * τ v / β x x ^ 2
        - 4 * τ x * τ u * β x v / β x x ^ 2 - 2 * τ x ^ 2 * β u v / β x x ^ 2
        + 8 * τ x ^ 2 * β x u * β x v / β x x ^ 3 := by
  have hD := hasFDerivAt_bilin_self β hβ x
  have hev : ∀ᶠ y in nhds x, β y y ≠ 0 := hD.continuousAt.eventually_ne hx
  have heq : fderiv ℝ (fun y => τ y ^ 2 / β y y) =ᶠ[nhds x]
      fun y => (2 * τ y * (β y y)⁻¹) • τ - (2 * τ y ^ 2 * (β y y ^ 2)⁻¹) • β y :=
    hev.mono fun y hy => by rw [fderiv_sq_div_bilin τ β hβ hy]; simp only [div_eq_mul_inv]
  have hτ : HasFDerivAt (fun y => τ y) τ x := τ.hasFDerivAt
  have hβx : HasFDerivAt (fun y => β y) β x := β.hasFDerivAt
  have ha := (hτ.const_mul 2).fun_mul (HasDerivAt.comp_hasFDerivAt (f := fun y => β y y) x
      (hasDerivAt_inv hx) hD)
  have hb := ((hτ.pow 2).const_mul 2).fun_mul
    (HasDerivAt.comp_hasFDerivAt (f := fun y => β y y ^ 2) x (hasDerivAt_inv (pow_ne_zero 2 hx))
      (hD.pow 2))
  have h := (ha.smul_const τ).sub (hb.fun_smul hβx)
  simp only [Function.comp_def] at h
  rw [heq.fderiv_eq, HasFDerivAt.fderiv (f := fun y => (2 * τ y * (β y y)⁻¹) • τ
    - (2 * τ y ^ 2 * (β y y ^ 2)⁻¹) • β y) h]
  simp
  field_simp
  ring

end Derivatives

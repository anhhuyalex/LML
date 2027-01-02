/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointSecondary
import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.Compact
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhCritical
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.SherringtonKirkpatrick.ReplicaSymmetric
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The fixed-point residual `|x - Φ(x)|` (Talagrand, proof of Proposition 1.9.5)

Let `Φ(x) = 𝔼 tanh²(β √x z + h)`.  For `β ≠ 0` or `h ≠ 0` we show that `x ↦ Φ(x)/x` is strictly
decreasing on `(0, ∞)` (Proposition A.14.1 for `tanh`), and give the number of fixed points: there
is exactly one if `|β| ≤ 1` or `h ≠ 0`, and there are exactly two if `h = 0` and `|β| > 1`.  For
`|β| < 1` or `h ≠ 0` we also show that `|x - Φ(x)| ≥ |x - q|/K` on `[0, 1]` for the fixed point `q`,
and that no such bound holds in the other cases.

The strict decrease and the number of fixed points are the results of Tau Ceti on
`TauCeti.SherringtonKirkpatrick.rsMap` for a constant field.

## Main declarations

* `SpinGlasses.hasDerivAt_fixedPointMap_sqrt`: `Φ'(x) = β² 𝔼[(1 - tanh²)(1 - 3 tanh²)]`.
* `SpinGlasses.strictAntiOn_fixedPointMap_div`: `Φ(x)/x` is strictly decreasing.
* `SpinGlasses.fixedPoint_unique`, `SpinGlasses.existsUnique_fixedPoint`: uniqueness of the
  fixed point for `|β| ≤ 1` or `h ≠ 0` (Proposition 1.3.8).
* `SpinGlasses.exists_forall_fixedPoint_zero_field_iff`: for `h = 0` and `|β| > 1` the solutions are
  `0` and one number in `(0, 1)`.
* `SpinGlasses.exists_abs_sub_le_mul_abs_sub_fixedPointMap`: `|x - q| ≤ K |x - Φ(x)|`, if `|β| < 1`
  or `h ≠ 0`.
* `SpinGlasses.not_exists_abs_sub_le_mul_abs_sub_fixedPointMap`: this fails for `h = 0`, `|β| ≥ 1`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.3.8,
  Proposition 1.9.5 and Proposition A.14.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.SherringtonKirkpatrick

namespace SpinGlasses

/-- The factor `2` of the second derivative of `tanh²` comes out of the Gaussian average. -/
theorem integral_two_mul_tanh_sq_second_deriv (w h : ℝ) :
    ∫ z : ℝ, 2 * (1 - Real.tanh (w * z + h) ^ 2) * (1 - 3 * Real.tanh (w * z + h) ^ 2)
        ∂(gaussianReal 0 1) =
      2 * ∫ z : ℝ, (1 - Real.tanh (w * z + h) ^ 2) * (1 - 3 * Real.tanh (w * z + h) ^ 2)
        ∂(gaussianReal 0 1) := by
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- `x`-derivative of `Φ(x) = 𝔼 tanh²(β √x z + h)` for `x > 0`:
`Φ'(x) = β² 𝔼[(1 - tanh²)(1 - 3 tanh²)]`. -/
theorem hasDerivAt_fixedPointMap_sqrt (β h : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ => ∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1))
      (β ^ 2 * ∫ z : ℝ, (1 - Real.tanh (β * Real.sqrt x * z + h) ^ 2) *
        (1 - 3 * Real.tanh (β * Real.sqrt x * z + h) ^ 2) ∂(gaussianReal 0 1)) x := by
  have h1 := hasDerivAt_fixedPointMap_param h (β * Real.sqrt x)
  rw [integral_two_mul_tanh_sq_second_deriv] at h1
  refine (Real.hasDerivAt_comp_mul_sqrt hx h1).congr_deriv ?_
  ring

/-- **The residual has a positive derivative at a positive fixed point** (Lemma 1.9.3): if `q > 0`
and `Φ(q) = q`, then `Φ'(q) < 1`. -/
theorem exists_pos_hasDerivAt_sub_fixedPointMap {β h q : ℝ} (hq : 0 < q)
    (hfix : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt
      (fun x : ℝ => x - ∫ z : ℝ, Real.tanh (β * √x * z + h) ^ 2 ∂(gaussianReal 0 1)) D q := by
  refine ⟨_, sub_pos.2 (lt_of_eq_of_lt ?_
    (sk_beta_sq_mul_one_sub_four_add_three_lt_one hq hfix rfl)),
    (hasDerivAt_id' q).sub (hasDerivAt_fixedPointMap_sqrt β h hq)⟩
  have h1 := integral_tanh_sq_second_deriv_eq hfix rfl
  rw [integral_two_mul_tanh_sq_second_deriv] at h1
  congr 1
  linarith only [h1]

/-- For `h ≠ 0`, `𝔼 tanh²(w z + h) > 0`. -/
theorem fixedPointMap_pos {h : ℝ} (hh : h ≠ 0) (w : ℝ) :
    0 < ∫ z : ℝ, Real.tanh (w * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop)
    (integrable_tanh_sq_affine w h) (fun z => sq_nonneg _) ?_
  have : Real.tanh h ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h0 => hh (Real.sinh_eq_zero.1 h0)) (Real.cosh_pos h).ne'
  simpa using this

/-- **Proposition A.14.1 for `tanh` at every point:** `x Φ'(x) < Φ(x)` for `x > 0`, if `β ≠ 0` or
`h ≠ 0`. -/
theorem x_mul_deriv_fixedPointMap_lt {β h : ℝ} (hβh : β ≠ 0 ∨ h ≠ 0) {x : ℝ} (hx : 0 < x) :
    x * (β ^ 2 * ∫ z : ℝ, (1 - Real.tanh (β * Real.sqrt x * z + h) ^ 2) *
        (1 - 3 * Real.tanh (β * Real.sqrt x * z + h) ^ 2) ∂(gaussianReal 0 1)) <
      ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  by_cases hβ : β = 0
  · subst hβ
    simpa using fixedPointMap_pos (hβh.resolve_left (not_not.2 rfl)) 0
  · have hw : β * Real.sqrt x ≠ 0 := mul_ne_zero hβ (Real.sqrt_pos.2 hx).ne'
    have key := integral_tanh_mul_deriv_mul_id_lt hw h
    rw [integral_tanh_sq_deriv_mul_id_eq h (β * Real.sqrt x),
      integral_two_mul_tanh_sq_second_deriv] at key
    have hsq : (β * Real.sqrt x) * (β * Real.sqrt x) = β ^ 2 * x := by
      rw [← mul_mul_mul_comm, Real.mul_self_sqrt hx.le]; ring
    generalize (∫ z : ℝ, (1 - Real.tanh (β * Real.sqrt x * z + h) ^ 2) *
      (1 - 3 * Real.tanh (β * Real.sqrt x * z + h) ^ 2) ∂(gaussianReal 0 1)) = I at key ⊢
    have e2 : (β * Real.sqrt x) * ((β * Real.sqrt x) * (2 * I)) = 2 * (x * (β ^ 2 * I)) := by
      rw [← mul_assoc, hsq]; ring
    linarith only [key, e2]

/-- **`Φ(x)/x` is strictly decreasing on `(0, ∞)`** (`β ≠ 0` or `h ≠ 0`; Proposition A.14.1 for
`tanh`). This is `TauCeti.SherringtonKirkpatrick.strictAntiOn_rsMap_div` for a constant field. -/
theorem strictAntiOn_fixedPointMap_div {h β : ℝ} (hβh : β ≠ 0 ∨ h ≠ 0) :
    StrictAntiOn (fun y : ℝ =>
      (∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)) / y) (Ioi 0) := by
  simpa only [rsMap_dirac_eq] using
    strictAntiOn_rsMap_div (κ := .dirac h) (hβh.imp_right dirac_ne_dirac)

/-- **Uniqueness of the positive replica-symmetric overlap** (Talagrand, around Eq. 1.74 and
Proposition 1.3.8): two *positive* solutions of `q = 𝔼 tanh²(β √q z + h)` coincide. (For `h = 0` and
`|β| > 1` there are two solutions, `0` and a positive one; the hypothesis `0 < q` excludes the
trivial one.) -/
theorem fixedPoint_unique_of_pos {β h q r : ℝ} (hq0 : 0 < q) (hr0 : 0 < r)
    (hq : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hr : ∫ z : ℝ, Real.tanh (β * Real.sqrt r * z + h) ^ 2 ∂(gaussianReal 0 1) = r) :
    q = r :=
  eq_of_rsMap_eq_self hq0 ((rsMap_dirac_eq β h q).trans hq) hr0 ((rsMap_dirac_eq β h r).trans hr)

/-- **No field, upper bound:** `𝔼 tanh²(β √x z) ≤ β² x`, since `tanh² y ≤ y²`. -/
theorem fixedPointMap_zero_field_le (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ z : ℝ, Real.tanh (β * √x * z) ^ 2 ∂(gaussianReal 0 1) ≤ β ^ 2 * x := by
  have h := integral_mono_of_nonneg (ae_of_all (gaussianReal 0 1) fun z => sq_nonneg _)
    (((memLp_id_gaussianReal 2).integrable_sq).const_mul ((β * √x) ^ 2))
    (ae_of_all _ fun z : ℝ => (sq_le_sq.2 (Real.abs_tanh_le_abs (β * √x * z))).trans
      (mul_pow (β * √x) z 2).le)
  simpa only [id, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one, mul_pow,
    Real.sq_sqrt hx] using h

/-- **No field, lower bound:** `𝔼 tanh²(β √x z) ≥ β² x - 2 β⁴ x²`, since
`tanh² y ≥ y² - 2 y⁴ / 3`. -/
theorem le_fixedPointMap_zero_field (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    β ^ 2 * x - 2 * (β ^ 2 * x) ^ 2 ≤
      ∫ z : ℝ, Real.tanh (β * √x * z) ^ 2 ∂(gaussianReal 0 1) := by
  have h2 : Integrable (fun z : ℝ => (β * √x) ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable_sq).const_mul _
  have h4 : Integrable (fun z : ℝ => 2 / 3 * (β * √x) ^ 4 * z ^ 4) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _
  have h := integral_mono (h2.sub h4)
    (integrable_tanh_sq (fun z : ℝ => β * √x * z) (by fun_prop)) fun z =>
      (le_of_eq (by simp only [Pi.sub_apply]; ring)).trans
        (Real.sq_sub_two_thirds_mul_pow_four_le_tanh_sq (β * √x * z))
  refine le_trans (le_of_eq ?_) h
  simp only [Pi.sub_apply]
  have hsq : (β * √x) ^ 2 = β ^ 2 * x := by rw [mul_pow, Real.sq_sqrt hx]
  have hpow : (β * √x) ^ 4 = (β ^ 2 * x) ^ 2 := by rw [← hsq, ← pow_mul]
  rw [integral_sub h2 h4]
  simp only [integral_const_mul, integral_sq_gaussianReal_zero_one,
    integral_pow_four_gaussianReal_zero_one, hsq, hpow]
  ring

/-- **No field:** the solutions of `q = 𝔼 tanh²(β √q z)` are `0` and the number `rsOverlap β δ₀` of
Tau Ceti. -/
private theorem fixedPoint_zero_field_iff_eq_zero_or_eq_rsOverlap (β q : ℝ) :
    ∫ z : ℝ, Real.tanh (β * √q * z) ^ 2 ∂(gaussianReal 0 1) = q ↔
      q = 0 ∨ q = rsOverlap β (.dirac 0) := by
  have h := rsMap_dirac_eq β 0 q
  simp only [add_zero] at h
  rw [← h, rsMap_eq_self_iff, or_comm]
  simp

/-- **No field and `|β| ≤ 1`:** the only solution of `q = 𝔼 tanh²(β √q z)` is `q = 0`. -/
theorem fixedPoint_zero_field_iff {β q : ℝ} (hβ : |β| ≤ 1) :
    ∫ z : ℝ, Real.tanh (β * √q * z) ^ 2 ∂(gaussianReal 0 1) = q ↔ q = 0 := by
  rw [fixedPoint_zero_field_iff_eq_zero_or_eq_rsOverlap, rsOverlap_dirac_zero_of_abs_le_one hβ,
    or_self]

/-- **No field and `|β| > 1`:** the equation `q = 𝔼 tanh²(β √q z)` has exactly two solutions, `0`
and a number in `(0, 1)`. -/
theorem exists_forall_fixedPoint_zero_field_iff {β : ℝ} (hβ : 1 < |β|) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ,
      ∫ z : ℝ, Real.tanh (β * √r * z) ^ 2 ∂(gaussianReal 0 1) = r ↔ r = 0 ∨ r = q :=
  ⟨rsOverlap β (.dirac 0), ⟨rsOverlap_pos_iff.2 (.inr hβ), (rsOverlap_mem_Ico β _).2⟩,
    fixedPoint_zero_field_iff_eq_zero_or_eq_rsOverlap β⟩

/-- **Existence and uniqueness of the fixed point (Eq. (1.74)):** if `|β| ≤ 1` or `h ≠ 0`, there is
exactly one `q ∈ [0, 1]` with `q = 𝔼 tanh²(β √q z + h)`. The hypothesis cannot be dropped, see
`exists_forall_fixedPoint_zero_field_iff`. This is
`TauCeti.SherringtonKirkpatrick.existsUnique_rsOverlap` for a constant field. -/
theorem existsUnique_fixedPoint {β h : ℝ} (hβh : |β| ≤ 1 ∨ h ≠ 0) :
    ∃! q : ℝ, q ∈ Icc (0 : ℝ) 1 ∧
      ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q := by
  simpa only [← rsMap_def, rsMap_dirac_eq, eq_comm] using
    existsUnique_rsOverlap β (.dirac h) (hβh.imp_right dirac_ne_dirac)

/-- **Uniqueness of the replica-symmetric overlap** (Talagrand, around Eq. (1.74) and
Proposition 1.3.8): if `|β| ≤ 1` or `h ≠ 0`, two solutions of `q = 𝔼 tanh²(β √q z + h)` coincide. -/
theorem fixedPoint_unique {β h q r : ℝ} (hβh : |β| ≤ 1 ∨ h ≠ 0)
    (hq : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hr : ∫ z : ℝ, Real.tanh (β * √r * z + h) ^ 2 ∂(gaussianReal 0 1) = r) :
    q = r :=
  (existsUnique_fixedPoint hβh).unique ⟨fixedPoint_mem_Icc hq, hq⟩ ⟨fixedPoint_mem_Icc hr, hr⟩

/-- **Linear lower bound for the fixed-point residual** (Talagrand, proof of Proposition 1.9.5): if
`|β| < 1` or `h ≠ 0`, and `q` is the fixed point of `Φ(x) = 𝔼 tanh²(β √x z + h)`, there is `K > 0`
with `|x - q| ≤ K |x - Φ(x)|` for all `x ∈ [0, 1]`. For `h ≠ 0`, `x - Φ(x)` has the only zero `q`
and a positive derivative there (Lemma 1.9.3), and `[0, 1]` is compact. For `h = 0`, `Φ(x) ≤ β² x`.
The hypothesis cannot be weakened, see `not_exists_abs_sub_le_mul_abs_sub_fixedPointMap`. -/
theorem exists_abs_sub_le_mul_abs_sub_fixedPointMap {β h q : ℝ} (hβh : |β| < 1 ∨ h ≠ 0)
    (hfix : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |x - q| ≤ K * |x - ∫ z : ℝ, Real.tanh (β * √x * z + h) ^ 2 ∂(gaussianReal 0 1)| := by
  by_cases hh : h = 0
  · subst hh
    have hβ : |β| < 1 := hβh.resolve_right (not_not.2 rfl)
    have hβ2 : 0 < 1 - β ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one β).2 hβ)
    simp only [add_zero] at hfix ⊢
    rw [(fixedPoint_zero_field_iff hβ.le).1 hfix]
    refine ⟨(1 - β ^ 2)⁻¹, inv_pos.2 hβ2, fun x hx => ?_⟩
    rw [sub_zero, abs_of_nonneg hx.1, ← div_eq_inv_mul, le_div_iff₀ hβ2]
    refine le_trans ?_ (le_abs_self _)
    linarith only [fixedPointMap_zero_field_le β hx.1]
  · have hq0 : 0 < q := hfix ▸ fixedPointMap_pos hh _
    have hO := ContinuousOn.isBigO_principal_of_forall_eq_zero (f := fun x => x - q)
      (g := fun x => x - ∫ z : ℝ, Real.tanh (β * √x * z + h) ^ 2 ∂(gaussianReal 0 1))
      (by fun_prop) (continuous_id.sub (continuous_fixedPointMap β h)).continuousOn
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x _ hx => by
        obtain rfl : x = q := fixedPoint_unique (.inr hh) (sub_eq_zero.1 hx).symm hfix
        obtain ⟨D, hD, hd⟩ := exists_pos_hasDerivAt_sub_fixedPointMap hq0 hfix
        simpa [Function.comp_def, hfix] using
          (HasDerivAtFilter.isTheta_sub hd hD.ne').isBigO_symm.comp_tendsto
            ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk Filter.tendsto_const_pure)
    obtain ⟨K, hK, hb⟩ := hO.exists_pos
    exact ⟨K, hK, Asymptotics.isBigOWith_principal.1 hb⟩

/-- **The residual bound fails for `h = 0` and `|β| ≥ 1`**, whatever the number `q` is. For
`|β| > 1` the residual `x - Φ(x)` vanishes at `0` and at a positive number. For `|β| = 1` it
vanishes only at `0`, but `0 ≤ x - Φ(x) ≤ 2 x²`. -/
theorem not_exists_abs_sub_le_mul_abs_sub_fixedPointMap {β : ℝ} (hβ : 1 ≤ |β|) (q : ℝ) :
    ¬∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      |x - q| ≤ K * |x - ∫ z : ℝ, Real.tanh (β * √x * z) ^ 2 ∂(gaussianReal 0 1)| := by
  rintro ⟨K, hK⟩
  obtain rfl : q = 0 := by simpa using hK 0 (left_mem_Icc.2 zero_le_one)
  rcases hβ.eq_or_lt with hβ1 | hβ1
  · have hβ2 : β ^ 2 = 1 := by rw [← sq_abs, ← hβ1, one_pow]
    set x : ℝ := (2 * |K| + 1)⁻¹ with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg K])
    have hKx : 2 * |K| * x + x = 1 := by
      rw [← add_one_mul]; exact mul_inv_cancel₀ (by positivity)
    have h1 := fixedPointMap_zero_field_le β hx0.le
    have h2 := le_fixedPointMap_zero_field β hx0.le
    have h3 := hK x ⟨hx0.le, hx1⟩
    rw [hβ2, one_mul] at h1
    rw [hβ2] at h2
    rw [sub_zero, abs_of_pos hx0, abs_of_nonneg (sub_nonneg.2 h1)] at h3
    have h4 := h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (sub_nonneg.2 h1)).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ 2 * x ^ 2 by linarith only [h2]) (abs_nonneg K)))
    have h5 : |K| * (2 * x ^ 2) = x - x ^ 2 := by linear_combination x * hKx
    linarith only [h4, h5, pow_pos hx0 2]
  · obtain ⟨r, hr, hfix⟩ := exists_forall_fixedPoint_zero_field_iff hβ1
    have h1 := hK r (Ioo_subset_Icc_self hr)
    simp only [(hfix r).2 (.inr rfl), sub_self, abs_zero, mul_zero, sub_zero] at h1
    exact hr.1.ne' (abs_nonpos_iff.1 h1)

end SpinGlasses

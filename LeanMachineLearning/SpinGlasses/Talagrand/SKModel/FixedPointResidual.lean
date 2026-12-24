/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointSecondary
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhCritical
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# The fixed-point residual `|x - Φ(x)|` (Talagrand, proof of Proposition 1.9.5)

Let `Φ(x) = 𝔼 tanh²(β √x z + h)`.  For `β ≠ 0` or `h ≠ 0` we show that `x ↦ Φ(x)/x` is strictly
decreasing on `(0, ∞)` (Proposition A.14.1 for `tanh`, the case `φ = tanh` of
`LatalaGuerra.strictAntiOn_integral_sq_comp_sqrt_div`), and deduce the number of fixed points: there
is exactly one if `|β| ≤ 1` or `h ≠ 0`, and there are exactly two if `h = 0` and `|β| > 1`.  For
`h ≠ 0` we also show that `|x - Φ(x)| ≥ |x - q|/K` on `[0, 1]` for the fixed point `q`.

## Main declarations

* `SpinGlasses.hasDerivAt_fixedPointMap_sqrt`: `Φ'(x) = β² 𝔼[(1 - tanh²)(1 - 3 tanh²)]`.
* `SpinGlasses.strictAntiOn_fixedPointMap_div`: `Φ(x)/x` is strictly decreasing.
* `SpinGlasses.fixedPoint_unique`, `SpinGlasses.existsUnique_fixedPoint`: uniqueness of the
  fixed point for `|β| ≤ 1` or `h ≠ 0` (Proposition 1.3.8).
* `SpinGlasses.exists_forall_fixedPoint_zero_field_iff`: for `h = 0` and `|β| > 1` the solutions are
  `0` and one number in `(0, 1)`.
* `SpinGlasses.exists_abs_sub_le_mul_abs_sub_fixedPointMap`: `|x - q| ≤ K |x - Φ(x)|`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.3.8,
  Proposition 1.9.5 and Proposition A.14.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set LatalaGuerra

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

/-- For `h ≠ 0`, `𝔼 tanh²(w z + h) > 0`. -/
theorem fixedPointMap_pos {h : ℝ} (hh : h ≠ 0) (w : ℝ) :
    0 < ∫ z : ℝ, Real.tanh (w * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop)
    (integrable_tanh_sq_affine w h) (fun z => sq_nonneg _) ?_
  have : Real.tanh h ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h0 => hh (Real.sinh_eq_zero.1 h0)) (Real.cosh_pos h).ne'
  simpa using this

/-- **Proposition A.14.1 for `tanh` at every point:** for `x > 0` and `h ≠ 0`,
`x Φ'(x) < Φ(x)`. -/
theorem x_mul_deriv_fixedPointMap_lt {h : ℝ} (hh : h ≠ 0) (β : ℝ) {x : ℝ} (hx : 0 < x) :
    x * (β ^ 2 * ∫ z : ℝ, (1 - Real.tanh (β * Real.sqrt x * z + h) ^ 2) *
        (1 - 3 * Real.tanh (β * Real.sqrt x * z + h) ^ 2) ∂(gaussianReal 0 1)) <
      ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  have hpos := fixedPointMap_pos hh (β * Real.sqrt x)
  by_cases hβ : β = 0
  · subst hβ
    simpa using hpos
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
`tanh`, the case `φ = tanh`, `s = β` of `strictAntiOn_integral_sq_comp_sqrt_div`). -/
theorem strictAntiOn_fixedPointMap_div {h β : ℝ} (hβh : β ≠ 0 ∨ h ≠ 0) :
    StrictAntiOn (fun y : ℝ =>
      (∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)) / y) (Ioi 0) :=
  strictAntiOn_integral_sq_comp_sqrt_div Real.contDiff_tanh Real.tanh_neg
    (fun y => (Real.abs_tanh_lt_one y).le) (strictAntiOn_deriv_Ici Real.contDiff_tanh
      (fun y _ => Real.hasDerivAt_deriv_tanh y) fun _ hy => Real.neg_two_mul_tanh_mul_lt_zero hy)
    β h hβh

/-- **Uniqueness of the positive replica-symmetric overlap** (Talagrand, around Eq. 1.74 and
Proposition 1.3.8): if `β ≠ 0` or `h ≠ 0`, two *positive* solutions of
`q = 𝔼 tanh²(β √q z + h)` coincide, since `Φ(x)/x` is strictly decreasing with value `1` at each of
them.  (For `h = 0` and `|β| > 1` there are two solutions, `0` and a positive one; the hypothesis
`0 < q` excludes the trivial one.) -/
theorem fixedPoint_unique_of_pos {β h q r : ℝ} (hβh : β ≠ 0 ∨ h ≠ 0) (hq0 : 0 < q) (hr0 : 0 < r)
    (hq : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hr : ∫ z : ℝ, Real.tanh (β * Real.sqrt r * z + h) ^ 2 ∂(gaussianReal 0 1) = r) :
    q = r := by
  apply (strictAntiOn_fixedPointMap_div hβh).injOn hq0 hr0
  dsimp only
  rw [hq, hr, div_self hq0.ne', div_self hr0.ne']

/-- **No field and `|β| ≤ 1`:** the only solution of `q = 𝔼 tanh²(β √q z)` is `q = 0`, because
`𝔼 tanh²(w z) < w²` for `w ≠ 0`. -/
theorem fixedPoint_zero_field_iff {β q : ℝ} (hβ : |β| ≤ 1) :
    ∫ z : ℝ, Real.tanh (β * √q * z) ^ 2 ∂(gaussianReal 0 1) = q ↔ q = 0 := by
  refine ⟨fun hq => ?_, fun h => by simp [h]⟩
  by_contra hq0
  have hq1 : q ∈ Icc (0 : ℝ) 1 := hq ▸ integral_tanh_sq_mem_Icc _
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp [Ne.symm hq0] at hq
  have h1 := integral_tanh_sq_lt_sq_mul_integral
    (mul_ne_zero hβ0 (Real.sqrt_ne_zero'.2 (hq1.1.lt_of_ne' hq0)))
  have h2 : ∫ z : ℝ, (1 - Real.tanh (β * √q * z) ^ 2) ^ 2 ∂(gaussianReal 0 1) ≤ 1 := by
    simpa using integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
      (integrable_const (μ := gaussianReal 0 1) (1 : ℝ)) (ae_of_all _ fun z =>
        pow_le_one₀ (sub_nonneg.2 (Real.tanh_sq_lt_one (β * √q * z)).le)
          (sub_le_self _ (sq_nonneg _)))
  rw [hq, mul_pow, Real.sq_sqrt hq1.1] at h1
  have h3 : β ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one β).2 hβ
  exact h1.not_ge ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg β) hq1.1) h2).trans
    (mul_le_of_le_one_left hq1.1 h3))

/-- **No field, `|β| > 1`:** `𝔼 tanh²(β √x z) ≥ x` for a small `x > 0`, since
`tanh² y ≥ y² - 2 y⁴ / 3`. -/
private theorem exists_le_fixedPointMap_zero_field {β : ℝ} (hβ : 1 < |β|) :
    ∃ x ∈ Ioc (0 : ℝ) 1, x ≤ ∫ z : ℝ, Real.tanh (β * √x * z) ^ 2 ∂(gaussianReal 0 1) := by
  have hβ2 : 1 < β ^ 2 := (one_lt_sq_iff_one_lt_abs β).2 hβ
  have hβ4 : 0 < 2 * (β ^ 2) ^ 2 := by positivity
  have hx0 : 0 < (β ^ 2 - 1) / (2 * (β ^ 2) ^ 2) := div_pos (sub_pos.2 hβ2) hβ4
  refine ⟨_, ⟨hx0, (div_le_one hβ4).2 (by nlinarith only [hβ2])⟩, ?_⟩
  set x := (β ^ 2 - 1) / (2 * (β ^ 2) ^ 2)
  have hxe : 2 * (β ^ 2) ^ 2 * x = β ^ 2 - 1 := mul_div_cancel₀ _ hβ4.ne'
  clear_value x
  have h2 : Integrable (fun z : ℝ => (β * √x) ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable_sq).const_mul _
  have h4 : Integrable (fun z : ℝ => 2 / 3 * (β * √x) ^ 4 * z ^ 4) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)).congr
      (ae_of_all _ fun z => by simp [Even.pow_abs (by decide : Even 4)]) |>.const_mul _
  have h := integral_mono (h2.sub h4)
    (integrable_tanh_sq (fun z : ℝ => β * √x * z) (by fun_prop)) fun z =>
      (le_of_eq (by simp only [Pi.sub_apply]; ring)).trans
        (Real.sq_sub_two_thirds_mul_pow_four_le_tanh_sq (β * √x * z))
  refine le_trans (le_of_eq ?_) h
  simp only [Pi.sub_apply]
  rw [integral_sub h2 h4, integral_const_mul, integral_const_mul, integral_sq_gaussianReal_zero_one,
    integral_pow_four_gaussianReal_zero_one, show (β * √x) ^ 4 = ((β * √x) ^ 2) ^ 2 by ring,
    mul_pow, Real.sq_sqrt hx0.le]
  linear_combination x * hxe

/-- **No field and `|β| > 1`:** the equation `q = 𝔼 tanh²(β √q z)` has exactly two solutions, `0`
and a number in `(0, 1)`. -/
theorem exists_forall_fixedPoint_zero_field_iff {β : ℝ} (hβ : 1 < |β|) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ,
      ∫ z : ℝ, Real.tanh (β * √r * z) ^ 2 ∂(gaussianReal 0 1) = r ↔ r = 0 ∨ r = q := by
  obtain ⟨x, hx, hxle⟩ := exists_le_fixedPointMap_zero_field hβ
  have hcont : Continuous fun y => ∫ z : ℝ, Real.tanh (β * √y * z) ^ 2 ∂(gaussianReal 0 1) := by
    simpa only [add_zero] using continuous_fixedPointMap β 0
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt hcont.continuousOn hx.2 hxle
    (integral_tanh_sq_mem_Icc _).2
  have hq0 : 0 < q := hx.1.trans_le hq.1
  have hfix' : ∫ z : ℝ, Real.tanh (β * √q * z) ^ 2 ∂(gaussianReal 0 1) = q := hfix
  have hi := integrable_tanh_sq (μ := gaussianReal 0 1) (fun z : ℝ => β * √q * z) (by fun_prop)
  have hlt : 0 < ∫ z : ℝ, (1 - Real.tanh (β * √q * z) ^ 2) ∂(gaussianReal 0 1) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) ((integrable_const 1).sub hi)
      (fun z => sub_nonneg.2 (Real.tanh_sq_lt_one _).le) (by simp)
  rw [integral_sub (integrable_const 1) hi, hfix', integral_const, probReal_univ, one_smul] at hlt
  refine ⟨q, ⟨hq0, sub_pos.1 hlt⟩, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · have hr0 : 0 ≤ r := hr ▸ (integral_tanh_sq_mem_Icc _).1
    refine hr0.eq_or_lt.imp Eq.symm fun hr0 => ?_
    exact fixedPoint_unique_of_pos (β := β) (h := 0) (.inl fun h => by norm_num [h] at hβ) hr0 hq0
      (by simpa only [add_zero] using hr) (by simpa only [add_zero] using hfix')
  · rintro (rfl | rfl)
    · simp
    · exact hfix'

/-- **Uniqueness of the replica-symmetric overlap** (Talagrand, around Eq. (1.74) and
Proposition 1.3.8): if `|β| ≤ 1` or `h ≠ 0`, two solutions of `q = 𝔼 tanh²(β √q z + h)` coincide.
For `h ≠ 0` both are positive (`fixedPointMap_pos`); for `h = 0` both are `0`. The hypothesis cannot
be dropped, see `exists_forall_fixedPoint_zero_field_iff`. -/
theorem fixedPoint_unique {β h q r : ℝ} (hβh : |β| ≤ 1 ∨ h ≠ 0)
    (hq : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hr : ∫ z : ℝ, Real.tanh (β * √r * z + h) ^ 2 ∂(gaussianReal 0 1) = r) :
    q = r := by
  by_cases hh : h = 0
  · have hβ : |β| ≤ 1 := hβh.resolve_right (not_not.2 hh)
    simp only [hh, add_zero, fixedPoint_zero_field_iff hβ] at hq hr
    exact hq.trans hr.symm
  · exact fixedPoint_unique_of_pos (.inr hh) (hq ▸ fixedPointMap_pos hh (β * √q))
      (hr ▸ fixedPointMap_pos hh (β * √r)) hq hr

/-- **Existence and uniqueness of the fixed point (Eq. (1.74)):** if `|β| ≤ 1` or `h ≠ 0`, there is
exactly one `q ∈ [0, 1]` with `q = 𝔼 tanh²(β √q z + h)`. -/
theorem existsUnique_fixedPoint {β h : ℝ} (hβh : |β| ≤ 1 ∨ h ≠ 0) :
    ∃! q : ℝ, q ∈ Icc (0 : ℝ) 1 ∧
      ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q := by
  obtain ⟨q, hq, hqe⟩ := exists_fixedPoint β h
  exact ⟨q, ⟨hq, hqe.symm⟩, fun r hr => fixedPoint_unique hβh hr.2 hqe.symm⟩

/-- **Linear lower bound for the fixed-point residual** (`h ≠ 0`; Talagrand, proof of
Proposition 1.9.5): if `q` is a fixed point of `Φ(x) = 𝔼 tanh²(β √x z + h)` and
`q̂ = 𝔼 tanh⁴(β√q z + h)`, there is `K > 0` with `|x - q| ≤ K |x - Φ(x)|` for all `x ∈ [0, 1]`.
The proof: near `q` use `Φ'(q) = β²(1 - 4q + 3q̂) < 1` (Lemma 1.9.3); away from `q` use that
`Φ(x)/x` is strictly decreasing, and near `0` that `Φ(0) = tanh² h > 0`. -/
theorem exists_abs_sub_le_mul_abs_sub_fixedPointMap {β h q qhat : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |x - q| ≤ K * |x - ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1)| := by
  set Φ : ℝ → ℝ := fun y => ∫ z : ℝ, Real.tanh (β * Real.sqrt y * z + h) ^ 2 ∂(gaussianReal 0 1)
    with hΦ
  have hq0 : 0 < q := by
    have := fixedPointMap_pos hh (β * Real.sqrt q)
    rwa [hfix] at this
  have hq1 : q ≤ 1 := (fixedPoint_mem_Icc hfix).2
  have hΦq : Φ q = q := hfix
  have hΦpos : ∀ y, 0 < Φ y := fun y => fixedPointMap_pos hh (β * Real.sqrt y)
  set D : ℝ := 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) with hD
  have hD0 : 0 < D := by
    have := sk_beta_sq_mul_one_sub_four_add_three_lt_one hq0 hfix hqhat
    linarith
  -- the derivative of `x - Φ x` at `q`
  have hI : ∫ z : ℝ, (1 - Real.tanh (β * Real.sqrt q * z + h) ^ 2) *
      (1 - 3 * Real.tanh (β * Real.sqrt q * z + h) ^ 2) ∂(gaussianReal 0 1) =
      1 - 4 * q + 3 * qhat := by
    have h2 := integral_tanh_sq_second_deriv_eq hfix hqhat
    rw [integral_two_mul_tanh_sq_second_deriv] at h2
    linarith
  have hdΦ := hasDerivAt_fixedPointMap_sqrt β h hq0
  rw [hI] at hdΦ
  have hr : HasDerivAt (fun y : ℝ => y - Φ y) D q := (hasDerivAt_id' q).sub hdΦ
  have hlo := hr.isLittleO.def (c := D / 2) (by positivity)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hlo
  set ε' : ℝ := min ε (q / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'q : ε' ≤ q / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  -- monotonicity constants
  have hanti := strictAntiOn_fixedPointMap_div (β := β) (.inr hh)
  have hψq : Φ q / q = 1 := by rw [hΦq]; exact div_self hq0.ne'
  have hc1 : 0 < 1 - Φ (q + ε') / (q + ε') := by
    have : Φ (q + ε') / (q + ε') < Φ q / q :=
      hanti (show q ∈ Ioi (0 : ℝ) from hq0) (show q + ε' ∈ Ioi (0 : ℝ) by
        simp only [mem_Ioi]; linarith) (by linarith)
    rw [hψq] at this
    linarith
  have hc2 : 0 < Φ (q - ε') / (q - ε') - 1 := by
    have : Φ q / q < Φ (q - ε') / (q - ε') :=
      hanti (show q - ε' ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith)
        (show q ∈ Ioi (0 : ℝ) from hq0) (by linarith)
    rw [hψq] at this
    linarith
  set c1 : ℝ := 1 - Φ (q + ε') / (q + ε') with hc1def
  set c2 : ℝ := Φ (q - ε') / (q - ε') - 1 with hc2def
  -- behaviour near `0`
  have hT0 : 0 < Φ 0 := hΦpos 0
  have hcont : ContinuousAt Φ 0 := (continuous_fixedPointMap β h).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousAt_iff.1 hcont (Φ 0 / 2) (by positivity)
  set δ₀ : ℝ := min δ₁ (Φ 0 / 4) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ₁ (by positivity)
  set K : ℝ := 2 / D + 1 / (q * c1) + 1 / (δ₀ * c2) + 4 / Φ 0 with hK
  have hK1 : 0 ≤ 2 / D := by positivity
  have hK2 : 0 ≤ 1 / (q * c1) := by positivity
  have hK3 : 0 ≤ 1 / (δ₀ * c2) := by positivity
  have hK4 : 0 ≤ 4 / Φ 0 := by positivity
  refine ⟨K, by positivity, fun x hx => ?_⟩
  obtain ⟨hx0, hx1⟩ := hx
  have hxq : |x - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have habs : 0 ≤ |x - Φ x| := abs_nonneg _
  change |x - q| ≤ K * |x - Φ x|
  have hcoef : ∀ c : ℝ, 0 ≤ c → c ≤ K → |x - q| ≤ c * |x - Φ x| → |x - q| ≤ K * |x - Φ x| :=
    fun c _ hcK h => h.trans (mul_le_mul_of_nonneg_right hcK habs)
  rcases lt_or_ge |x - q| ε' with h1 | h1
  · -- near `q`
    have h0 := hεb (y := x) (by rw [Real.dist_eq]; exact lt_of_lt_of_le h1 hε'ε)
    have h3 : |x - Φ x - (x - q) * D| ≤ D / 2 * |x - q| := by
      simpa [smul_eq_mul, Real.norm_eq_abs, hΦq] using h0
    have h4 := abs_sub (x - Φ x) (x - Φ x - (x - q) * D)
    rw [sub_sub_cancel, abs_mul, abs_of_pos hD0] at h4
    have h5 : D / 2 * |x - q| ≤ |x - Φ x| := by nlinarith only [h3, h4]
    refine hcoef (2 / D) (by positivity) (by linarith only [hK1, hK2, hK3, hK4, hK]) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
    nlinarith only [h5]
  · rcases le_or_gt (q + ε') x with h2 | h2
    · -- to the right of `q`
      have hxpos : 0 < x := by linarith
      have hmono : Φ x / x ≤ Φ (q + ε') / (q + ε') :=
        hanti.antitoneOn (show q + ε' ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith)
          (show x ∈ Ioi (0 : ℝ) from hxpos) h2
      have h6 : Φ x ≤ (1 - c1) * x := by
        rw [div_le_iff₀ hxpos] at hmono
        rw [hc1def]
        linarith only [hmono]
      have h7 : q * c1 ≤ |x - Φ x| := by
        have : x * c1 ≤ x - Φ x := by nlinarith only [h6]
        have h8 : q * c1 ≤ x * c1 := mul_le_mul_of_nonneg_right (by linarith) hc1.le
        exact (le_trans (by linarith only [h8, this]) (le_abs_self _))
      refine hcoef (1 / (q * c1)) (by positivity) (by linarith only [hK1, hK2, hK3, hK4, hK]) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [h7, mul_nonneg (sub_nonneg.2 hxq) (mul_pos hq0 hc1).le]
    · -- to the left of `q`
      have hxl : x ≤ q - ε' := by
        rcases abs_cases (x - q) with ⟨h9, _⟩ | ⟨h9, _⟩
        · linarith only [h9, h1, h2]
        · linarith only [h9, h1]
      rcases lt_or_ge x δ₀ with h10 | h10
      · -- near `0`
        have h11 := hδ₁b (x := x) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
          exact lt_of_lt_of_le h10 (min_le_left _ _))
        rw [Real.dist_eq] at h11
        have h12 := (abs_lt.1 h11).1
        have h13 : δ₀ ≤ Φ 0 / 4 := min_le_right _ _
        have h14 : Φ 0 / 4 ≤ |x - Φ x| := by
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith only [h12, h10, h13]
        refine hcoef (4 / Φ 0) (by positivity) (by linarith only [hK1, hK2, hK3, hK4, hK]) ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
        nlinarith only [h14, mul_nonneg (sub_nonneg.2 hxq) hT0.le]
      · have hxpos : 0 < x := lt_of_lt_of_le hδ₀0 h10
        have hmono : Φ (q - ε') / (q - ε') ≤ Φ x / x :=
          hanti.antitoneOn (show x ∈ Ioi (0 : ℝ) from hxpos)
            (show q - ε' ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith) hxl
        have h6 : (1 + c2) * x ≤ Φ x := by
          rw [le_div_iff₀ hxpos] at hmono
          rw [hc2def]
          nlinarith only [hmono]
        have h7 : δ₀ * c2 ≤ |x - Φ x| := by
          have : x * c2 ≤ Φ x - x := by nlinarith only [h6]
          have h8 : δ₀ * c2 ≤ x * c2 := mul_le_mul_of_nonneg_right h10 hc2.le
          rw [abs_sub_comm]
          exact le_trans (by linarith only [h8, this]) (le_abs_self _)
        refine hcoef (1 / (δ₀ * c2)) (by positivity) (by linarith only [hK1, hK2, hK3, hK4, hK])
          ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith only [h7, mul_nonneg (sub_nonneg.2 hxq) (mul_pos hδ₀0 hc2).le]

end SpinGlasses

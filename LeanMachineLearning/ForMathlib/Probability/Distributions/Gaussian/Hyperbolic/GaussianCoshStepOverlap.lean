/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RadialAntitone
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshStep
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhLargeField
import TauCeti.MeasureTheory.Integral.Cosh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.CoshParameter
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedAbsMonotone

/-!
# The mean of `tanh²` after a Gaussian step with the density `cosh`

Let `T_s` be the step `ProbabilityTheory.coshStep`, whose variance is `s²`, and let `X = h + w Z`
with a standard Gaussian variable `Z`. Put `q = 𝔼 tanh² X` and `A = 𝔼 (1 - tanh² X)²`. The main
result is, for all real `h`, `w` and `s`,

`w² 𝔼 T_s (1 - tanh²)² (X) ≤ exp (-s² / 2) w² A + (1 - exp (-s² / 2)) q`,

and the integrated form for `𝔼 T_s tanh² (X)`. Both sides are linear in the law of `h`, so the same
bounds hold for a random `h` that is independent of `Z`. If `w² = K q` with `K A ≤ 1`, then they say
that `K 𝔼 T_s (1 - tanh²)² (X) ≤ 1`.

## The proof

The derivative of the left side in `s` reduces the bound to
`w² 𝔼 T_s f (X) ≤ q` for `f = (1 - tanh²)² (12 tanh² - 3)`.

* If `h² ≤ w⁴ + w²`, then the left side is at most zero. Up to a positive factor it is the integral
  of `f cosh` with a weight that is nonincreasing in `|x|`: the weight is the convolution of
  `exp (-x² / (2 w²)) cosh (h x / w²) / cosh x` with a Gaussian density. The function `f cosh` has
  the integral zero, because it is the derivative of `-3 tanh (1 - tanh²)² cosh`, and it changes its
  sign only once as a function of `|x|`.
* If `h² ≥ w⁴ + w²`, then `f` is bounded by linear functions of `1 - tanh²`. A step does not
  increase the mean of `1 - tanh²`, and `ProbabilityTheory.linear_bound_of_sq_add_le_sq` gives the
  bound.

## Main results

* `MeasureTheory.integral_mul_nonpos_of_sign_change`: a weight that is nonincreasing in the norm,
  against a function with one change of sign.
* `ProbabilityTheory.integral_coshStep_nonpos`: a function with one change of sign after a step.
* `ProbabilityTheory.integral_tanh_sq_le_integral_coshStep`: a step does not decrease the mean of
  `tanh²`.
* `ProbabilityTheory.sq_mul_integral_coshStep_one_sub_tanh_sq_sq_le`: the bound displayed above.
* `ProbabilityTheory.sq_mul_integral_coshStep_tanh_sq_le`: the integrated bound.
-/

public section

open MeasureTheory

/-- **A nonincreasing weight against a function with one change of sign.** Let `k` be nonincreasing
in the norm, and let `F ≤ 0` inside the ball of radius `‖c‖` and `F ≥ 0` outside of it. If `F` has a
nonpositive integral and `k c ≥ 0`, then so has `k F`. -/
theorem MeasureTheory.integral_mul_nonpos_of_sign_change {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {k F : E → ℝ} {c : E} (hk : ∀ x y, ‖x‖ ≤ ‖y‖ → k y ≤ k x)
    (hc : 0 ≤ k c) (h1 : ∀ x, ‖x‖ ≤ ‖c‖ → F x ≤ 0) (h2 : ∀ x, ‖c‖ ≤ ‖x‖ → 0 ≤ F x)
    (hF : Integrable F μ) (hkF : Integrable (fun x => k x * F x) μ) (h0 : ∫ x, F x ∂μ ≤ 0) :
    ∫ x, k x * F x ∂μ ≤ 0 := by
  refine (integral_mono hkF (hF.const_mul (k c)) fun x => ?_).trans
    ((integral_const_mul _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos hc h0))
  rcases le_total ‖x‖ ‖c‖ with h | h
  · exact mul_le_mul_of_nonpos_right (hk _ _ h) (h1 x h)
  · exact mul_le_mul_of_nonneg_right (hk _ _ h) (h2 x h)

namespace ProbabilityTheory

variable {f b F : ℝ → ℝ} {h w s c C : ℝ}

/-- The Gaussian means of `F` around the points `x`, integrated with a weight `b` that is
nonincreasing in `|x|`, for a function `F` with one change of sign. -/
theorem integral_mul_integral_comp_add_mul_nonpos (hbm : Measurable b) (hb0 : ∀ x, 0 ≤ b x)
    (hb : ∀ x y, |x| ≤ |y| → b y ≤ b x) (hFm : Measurable F) (hF : Integrable F)
    (h1 : ∀ x, |x| ≤ |c| → F x ≤ 0) (h2 : ∀ x, |c| ≤ |x| → 0 ≤ F x) (h0 : ∫ x, F x ≤ 0) (s : ℝ) :
    ∫ x, b x * ∫ z, F (x + s * z) ∂gaussianReal 0 1 ≤ 0 := by
  have hbC (x : ℝ) : |b x| ≤ b 0 := by
    rw [abs_of_nonneg (hb0 x)]; exact hb 0 x (by simp)
  have hj : Integrable (fun p : ℝ × ℝ => b p.1 * F (p.1 + s * p.2))
      (volume.prod (gaussianReal 0 1)) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + s * p.1))
        ((gaussianReal 0 1).prod volume) ((gaussianReal 0 1).prod volume) :=
      (MeasurePreserving.id _).skew_product (g := fun z x => x + s * z) (by fun_prop)
        (.of_forall fun z => (measurePreserving_add_right volume (s * z)).map_eq)
    have h3 : Integrable (fun p : ℝ × ℝ => F p.2) ((gaussianReal 0 1).prod volume) :=
      hF.comp_snd _
    have h4 := ((hmp.integrable_comp (by fun_prop : Measurable _).aestronglyMeasurable).2 h3).swap
    exact h4.bdd_mul (c := b 0) (by fun_prop : Measurable _).aestronglyMeasurable
      (.of_forall fun p => hbC _)
  set k : ℝ → ℝ := fun y => ∫ z, b (s * z + y) ∂gaussianReal 0 1 with hk
  have hkm : Measurable k := (StronglyMeasurable.integral_prod_right
    (f := fun y z => b (s * z + y)) (by fun_prop : Measurable _).stronglyMeasurable).measurable
  have hkC (y : ℝ) : |k y| ≤ b 0 := by
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := b 0)
      (f := fun z => b (s * z + y)) (.of_forall fun z => hbC _)
  have hka (x y : ℝ) (hxy : |x| ≤ |y|) : k y ≤ k x := by
    obtain ⟨v, e⟩ : ∃ v, gaussianReal 0 v = (gaussianReal 0 1).map (s * ·) :=
      ⟨_, by rw [gaussianReal_map_const_mul, mul_zero]⟩
    have h3 := integral_comp_add_gaussianReal_le_of_abs_le v hb hbm hbC hxy
    rwa [e, integral_map (by fun_prop) (by fun_prop : Measurable _).aestronglyMeasurable,
      integral_map (by fun_prop) (by fun_prop : Measurable _).aestronglyMeasurable] at h3
  calc ∫ x, b x * ∫ z, F (x + s * z) ∂gaussianReal 0 1
      = ∫ z, (∫ x, b x * F (x + s * z)) ∂gaussianReal 0 1 := by
        simp only [← integral_const_mul]
        exact integral_integral_swap hj
    _ = ∫ z, (∫ y, b (y - s * z) * F y) ∂gaussianReal 0 1 := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [← integral_add_right_eq_self (fun y => b (y - s * z) * F y) (s * z)]
        simp only [add_sub_cancel_right]
    _ = ∫ y, k y * F y := by
        rw [integral_integral_swap ((hF.comp_snd _).bdd_mul (c := b 0)
          (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun p => hbC _))]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [integral_mul_const, ← integral_neg_eq_self _ (gaussianReal 0 1)]
        simp only [hk, mul_neg, sub_neg_eq_add, add_comm]
    _ ≤ 0 := integral_mul_nonpos_of_sign_change (c := c) hka
        (integral_nonneg fun z => hb0 _) h1 h2 hF
        (hF.bdd_mul (c := b 0) hkm.aestronglyMeasurable (.of_forall hkC)) h0

/-- **A function with one change of sign after a step.** Let `f` be even, bounded, nonpositive for
`|x| ≤ |c|` and nonnegative for `|x| ≥ |c|`, and let `∫ f cosh ≤ 0`. If the starting point is
Gaussian with mean `h` and variance `w²`, and `h² ≤ w⁴ + w²`, then the mean of `f` after a step is
at most zero. -/
theorem integral_coshStep_nonpos (hf : Measurable f) (hfe : f.Even) (hC : ∀ y, |f y| ≤ C)
    (h1 : ∀ x, |x| ≤ |c| → f x ≤ 0) (h2 : ∀ x, |c| ≤ |x| → 0 ≤ f x)
    (hi : Integrable fun x => f x * Real.cosh x) (h0 : ∫ x, f x * Real.cosh x ≤ 0) (hw : w ≠ 0)
    (hh : h ^ 2 ≤ (w ^ 2) ^ 2 + w ^ 2) (s : ℝ) :
    ∫ z, coshStep f s (h + w * z) ∂gaussianReal 0 1 ≤ 0 := by
  have hw2 : 0 < w ^ 2 := by positivity
  have hTi (a : ℝ) : Integrable (fun y => Real.exp (a * y) * coshStep f s (w * y))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal a).mul_bdd (c := C)
      ((measurable_coshStep hf s).comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun y => abs_coshStep_le hC s _)
  rw [integral_comp_add_mul_gaussianReal_of_even (even_coshStep hfe s) hw h hTi]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  -- the weight
  set b : ℝ → ℝ := fun x =>
    Real.exp (-(1 / w ^ 2 * x ^ 2 / 2)) * (Real.cosh (h / w ^ 2 * x) / Real.cosh x) with hbdef
  have hb0 (x : ℝ) : 0 ≤ b x := by
    have := Real.cosh_pos x; have := Real.cosh_pos (h / w ^ 2 * x); positivity
  have hb (x y : ℝ) (hxy : |x| ≤ |y|) : b y ≤ b x :=
    Real.exp_neg_mul_cosh_div_cosh_le (by positivity) (by
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine hh.trans_eq ?_
      field_simp) hxy
  have key := integral_mul_integral_comp_add_mul_nonpos (b := b) (c := c)
    (F := fun x => f x * Real.cosh x) (by fun_prop) hb0 hb (by fun_prop) hi
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (h1 x hx) (Real.cosh_pos x).le)
    (fun x hx => mul_nonneg (h2 x hx) (Real.cosh_pos x).le) h0 s
  -- the mean as an integral with this weight
  obtain ⟨v, hv, e⟩ : ∃ v : NNReal, (v : ℝ) = w ^ 2 ∧
      gaussianReal 0 v = (gaussianReal 0 1).map (w * ·) :=
    ⟨.mk (w ^ 2) (sq_nonneg w) * 1, by simp, by rw [gaussianReal_map_const_mul, mul_zero]⟩
  have hv0 : v ≠ 0 := by rintro rfl; exact hw2.ne hv
  have hT (x : ℝ) : Real.cosh (h / w ^ 2 * x) * coshStep f s x = Real.exp (-(s ^ 2 / 2)) *
      (Real.cosh (h / w ^ 2 * x) / Real.cosh x *
        ∫ z, f (x + s * z) * Real.cosh (x + s * z) ∂gaussianReal 0 1) := by
    have hc := (Real.cosh_pos x).ne'
    rw [integral_comp_mul_cosh_gaussianReal hf hC, Real.exp_neg]
    field_simp
  have hm : ∫ y, Real.cosh (h / w * y) * coshStep f s (w * y) ∂gaussianReal 0 1 =
      ∫ x, Real.cosh (h / w ^ 2 * x) * coshStep f s x ∂gaussianReal 0 v := by
    have hTm := measurable_coshStep hf s
    rw [e, integral_map (by fun_prop) (by fun_prop : Measurable _).aestronglyMeasurable]
    congr! 3 with y
    field_simp
  rw [hm, integral_gaussianReal_eq_integral_smul hv0]
  have e2 (x : ℝ) : gaussianPDFReal 0 v x • (Real.cosh (h / w ^ 2 * x) * coshStep f s x) =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-(s ^ 2 / 2)) *
        (b x * ∫ z, f (x + s * z) * Real.cosh (x + s * z) ∂gaussianReal 0 1) := by
    have he : -x ^ 2 / (2 * w ^ 2) = -(1 / w ^ 2 * x ^ 2 / 2) := by field_simp
    simp only [hT, smul_eq_mul, gaussianPDFReal, hv, sub_zero, hbdef, he]
    ring
  simp only [e2]
  rw [integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) key

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem abs_one_sub_tanh_sq_sq_mul_sub_le (y : ℝ) :
    |(1 - Real.tanh y ^ 2) ^ 2 * (12 * Real.tanh y ^ 2 - 3)| ≤ 9 :=
  Real.abs_one_sub_tanh_sq_sq_mul_le (abs_le.2 ⟨by linarith [sq_nonneg (Real.tanh y)],
    by linarith [Real.tanh_sq_lt_one y]⟩) y

/-- The mean of `tanh²` after a step from a random point has the derivative
`2 s 𝔼 T_s (1 - tanh²)²`. -/
theorem hasDerivAt_integral_coshStep_tanh_sq [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (s : ℝ) :
    HasDerivAt (fun s => ∫ ω, coshStep (fun y => Real.tanh y ^ 2) s (X ω) ∂μ)
      (2 * s * ∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) s (X ω) ∂μ) s := by
  refine (hasDerivAt_integral_coshStep hX Real.hasDerivAt_tanh_sq Real.hasDerivAt_tanh_sq_deriv
    Real.abs_tanh_sq_le_one Real.abs_deriv_tanh_sq_le Real.abs_tanh_sq_second_deriv_le
    s).congr_deriv ?_
  congr! with ω y
  ring

/-- The mean of `(1 - tanh²)²` after a step from a random point: twice its derivative in the
variance `s²`, plus the mean itself, is the mean of `(1 - tanh²)² (12 tanh² - 3)`. -/
theorem hasDerivAt_integral_coshStep_one_sub_tanh_sq_sq [IsFiniteMeasure μ]
    (hX : AEMeasurable X μ) (s : ℝ) :
    HasDerivAt (fun s => ∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) s (X ω) ∂μ)
      (s * (∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2 * (12 * Real.tanh y ^ 2 - 3)) s
          (X ω) ∂μ - ∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) s (X ω) ∂μ)) s := by
  have ht (y : ℝ) := Real.hasDerivAt_tanh_one_sub_sq y
  have h1 (y : ℝ) : HasDerivAt (fun y => (1 - Real.tanh y ^ 2) ^ 2)
      (-4 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2) y :=
    (((Real.hasDerivAt_tanh_sq y).const_sub 1).pow 2).congr_deriv (by push_cast; ring)
  have h2 (y : ℝ) : HasDerivAt (fun y => -4 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2)
      ((1 - Real.tanh y ^ 2) ^ 2 * (20 * Real.tanh y ^ 2 - 4)) y :=
    (((ht y).const_mul (-4)).mul (h1 y)).congr_deriv (by ring)
  have h := hasDerivAt_integral_coshStep hX h1 h2 Real.abs_one_sub_tanh_sq_sq_le
    (C₁ := 20) (C₂ := 20)
    (fun y => by
      rw [mul_comm]
      refine Real.abs_one_sub_tanh_sq_sq_mul_le ?_ y
      rw [abs_mul]
      norm_num
      linarith [(Real.abs_tanh_lt_one y).le])
    (fun y => Real.abs_one_sub_tanh_sq_sq_mul_le (abs_le.2 ⟨by linarith [sq_nonneg (Real.tanh y)],
      by linarith [(Real.tanh_sq_lt_one y).le]⟩) y) s
  refine h.congr_deriv ?_
  have hi {g : ℝ → ℝ} {D : ℝ} (hg : Measurable g) (hD : ∀ y, |g y| ≤ D) :
      Integrable (fun ω => coshStep g s (X ω)) μ :=
    .of_bound ((measurable_coshStep hg s).comp_aemeasurable hX).aestronglyMeasurable D
      (.of_forall fun ω => abs_coshStep_le hD s _)
  have hm1 : Measurable fun y => (1 - Real.tanh y ^ 2) ^ 2 * (12 * Real.tanh y ^ 2 - 3) := by
    fun_prop
  have hm2 : Measurable fun y => (1 - Real.tanh y ^ 2) ^ 2 := by fun_prop
  rw [mul_comm 2 s, mul_assoc, ← integral_const_mul, ← integral_sub (hi hm1
    abs_one_sub_tanh_sq_sq_mul_sub_le) (hi hm2 Real.abs_one_sub_tanh_sq_sq_le)]
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  have h4 := coshStep_add_const_mul hm1 hm2 abs_one_sub_tanh_sq_sq_mul_sub_le
    Real.abs_one_sub_tanh_sq_sq_le (-1) s (X ω)
  rw [neg_one_mul (coshStep _ _ _)] at h4
  have h3 := coshStep_add_const_mul (φ := fun _ => 0) (C := 0) measurable_const
    (by fun_prop : Measurable fun y => (1 - Real.tanh y ^ 2) ^ 2 * (20 * Real.tanh y ^ 2 - 4) / 2 +
      Real.tanh y * (-4 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2)) (C' := 14) (by simp)
    (fun y => ?_) 2 s (X ω)
  · rw [coshStep_const, zero_add] at h3
    rw [← h3, sub_eq_add_neg, ← h4]
    congr 1
    funext y
    ring
  · rw [show (1 - Real.tanh y ^ 2) ^ 2 * (20 * Real.tanh y ^ 2 - 4) / 2 + Real.tanh y *
      (-4 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2) =
        (1 - Real.tanh y ^ 2) ^ 2 * (6 * Real.tanh y ^ 2 - 2) by ring]
    exact Real.abs_one_sub_tanh_sq_sq_mul_le (abs_le.2 ⟨by linarith [sq_nonneg (Real.tanh y)],
      by linarith [(Real.tanh_sq_lt_one y).le]⟩) y

/-- The function `(1 - tanh²)² (12 tanh² - 3) cosh` is integrable, and its integral is zero. It is
the derivative of `-3 tanh (1 - tanh²)² cosh`. -/
private theorem integrable_and_integral_mul_cosh_eq_zero :
    Integrable (fun x => (1 - Real.tanh x ^ 2) ^ 2 * (12 * Real.tanh x ^ 2 - 3) * Real.cosh x) ∧
      ∫ x, (1 - Real.tanh x ^ 2) ^ 2 * (12 * Real.tanh x ^ 2 - 3) * Real.cosh x = 0 := by
  have hu (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
    have := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]; field_simp; ring
  have hbound (a : ℝ → ℝ) (ha : Measurable a) (hab : ∀ x, |a x| ≤ 9) :
      Integrable fun x => a x * ((1 - Real.tanh x ^ 2) ^ 2 * Real.cosh x) := by
    refine (TauCeti.integrable_one_div_cosh_sq.const_mul 9).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun x => ?_)
    have hc := Real.one_le_cosh x
    have h1 : (1 - Real.tanh x ^ 2) ^ 2 * Real.cosh x = 1 / Real.cosh x ^ 3 := by
      rw [hu]; field_simp
    rw [h1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.cosh x ^ 3)]
    exact mul_le_mul (hab x) (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hc (by norm_num))) (by positivity) (by norm_num)
  have i1 : Integrable fun x =>
      (1 - Real.tanh x ^ 2) ^ 2 * (12 * Real.tanh x ^ 2 - 3) * Real.cosh x :=
    (hbound (fun x => 12 * Real.tanh x ^ 2 - 3) (by fun_prop) fun x => by
      have := Real.tanh_sq_lt_one x
      exact abs_le.2 ⟨by linarith [sq_nonneg (Real.tanh x)], by linarith⟩).congr
      (.of_forall fun x => by dsimp only; ring)
  refine ⟨i1, integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => -3 * Real.tanh x * ((1 - Real.tanh x ^ 2) ^ 2 * Real.cosh x)) (fun x => ?_) i1
    (hbound (fun x => -3 * Real.tanh x) (by fun_prop) fun x => ?_)⟩
  · have ht := Real.hasDerivAt_tanh_one_sub_sq x
    refine ((ht.const_mul (-3)).mul ((((ht.pow 2).const_sub 1).pow 2).mul
      (Real.hasDerivAt_cosh x))).congr_deriv ?_
    have hs : Real.sinh x = Real.tanh x * Real.cosh x := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos x).ne']
    simp only [Pi.pow_apply, Pi.mul_apply, hs]
    push_cast
    ring
  · rw [abs_mul]
    have := (Real.abs_tanh_lt_one x).le
    norm_num
    linarith

/-- A step does not decrease the mean of `tanh²`. -/
theorem integral_tanh_sq_le_integral_coshStep [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hs : 0 ≤ s) : ∫ ω, Real.tanh (X ω) ^ 2 ∂μ ≤
      ∫ ω, coshStep (fun y => Real.tanh y ^ 2) s (X ω) ∂μ := by
  have hd := hasDerivAt_integral_coshStep_tanh_sq hX
  have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici, Set.mem_Ioi] at hr
      rw [(hd r).deriv]
      refine mul_nonneg (by linarith) (integral_nonneg fun ω => ?_)
      have := coshStep_le_coshStep (φ := fun _ => 0) (C := 0) measurable_const (by fun_prop)
        (by simp) Real.abs_one_sub_tanh_sq_sq_le (fun y => sq_nonneg _) r (X ω)
      rwa [coshStep_const] at this) Set.self_mem_Ici hs hs
  simpa only [coshStep_zero] using h

/-- One step does not increase the mean of a function that is at most a linear function
`K + a (1 - tanh²)` with `a ≥ 0`. -/
private theorem integral_coshStep_le_add_mul {K a : ℝ} (ha : 0 ≤ a) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (hle : ∀ y, f y ≤ K + a * (1 - Real.tanh y ^ 2))
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hs : 0 ≤ s) :
    ∫ ω, coshStep f s (X ω) ∂μ ≤ K + a * (1 - ∫ ω, Real.tanh (X ω) ^ 2 ∂μ) := by
  have hm : Measurable fun y => Real.tanh y ^ 2 := by fun_prop
  have hi {g : ℝ → ℝ} {D : ℝ} (hg : Measurable g) (hD : ∀ y, |g y| ≤ D) :
      Integrable (fun ω => coshStep g s (X ω)) μ :=
    .of_bound ((measurable_coshStep hg s).comp_aemeasurable hX).aestronglyMeasurable D
      (.of_forall fun ω => abs_coshStep_le hD s _)
  have h1 := integral_tanh_sq_le_integral_coshStep hX hs
  have h2 : ∫ ω, coshStep f s (X ω) ∂μ ≤
      ∫ ω, ((K + a) + -a * coshStep (fun y => Real.tanh y ^ 2) s (X ω)) ∂μ := by
    refine integral_mono (hi hf hC) ((integrable_const _).add
      ((hi hm Real.abs_tanh_sq_le_one).const_mul _)) fun ω => ?_
    dsimp only
    rw [← coshStep_const (K + a) s (X ω), ← coshStep_add_const_mul measurable_const hm
      (fun _ => le_rfl) Real.abs_tanh_sq_le_one]
    refine coshStep_le_coshStep (C' := |K + a| + |a|) hf (by fun_prop) hC (fun y => ?_)
      (fun y => (hle y).trans_eq (by ring)) s _
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_sq_le_one y)
  rw [integral_add (integrable_const _) ((hi hm Real.abs_tanh_sq_le_one).const_mul _),
    integral_const_mul] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  linarith

/-- **The bound of the derivative.** -/
private theorem sq_mul_integral_coshStep_le_integral_tanh_sq (h w : ℝ) (hs : 0 ≤ s) :
    w ^ 2 * ∫ z, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2 * (12 * Real.tanh y ^ 2 - 3)) s
        (h + w * z) ∂gaussianReal 0 1 ≤
      ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  set q := ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 with hq
  have hq0 : 0 ≤ q := integral_nonneg fun z => sq_nonneg _
  rcases eq_or_ne w 0 with rfl | hw
  · simpa using hq0
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  rcases le_total (h ^ 2) ((w ^ 2) ^ 2 + w ^ 2) with hh | hh
  · refine (mul_nonpos_of_nonneg_of_nonpos hw2 ?_).trans hq0
    have hc : Real.tanh (Real.artanh (1 / 2)) = 1 / 2 := Real.tanh_artanh (by norm_num)
    obtain ⟨i1, i2⟩ := integrable_and_integral_mul_cosh_eq_zero
    refine integral_coshStep_nonpos (c := Real.artanh (1 / 2)) (by fun_prop)
      (fun x => by simp only [Real.tanh_neg, neg_sq]) abs_one_sub_tanh_sq_sq_mul_sub_le
      (fun x hx => ?_) (fun x hx => ?_) i1 i2.le hw hh s
    · have := sq_le_sq.2 (Real.abs_tanh_le_abs_tanh.2 hx)
      rw [hc] at this
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    · have := sq_le_sq.2 (Real.abs_tanh_le_abs_tanh.2 hx)
      rw [hc] at this
      exact mul_nonneg (sq_nonneg _) (by linarith)
  have hlin {K a : ℝ} (ha : 0 ≤ a) (hle : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u ^ 2 * (12 * (1 - u) - 3) ≤ K + a * u) := mul_le_mul_of_nonneg_left
    (integral_coshStep_le_add_mul (K := K) (μ := gaussianReal 0 1) (X := fun z => h + w * z)
      ha (by fun_prop) abs_one_sub_tanh_sq_sq_mul_sub_le
      (fun y => by
        have := hle (1 - Real.tanh y ^ 2) (sub_nonneg.2 (Real.tanh_sq_lt_one y).le)
          (sub_le_self _ (sq_nonneg _))
        rwa [sub_sub_cancel] at this)
      (by fun_prop) hs) hw2
  rcases linear_bound_of_sq_add_le_sq hw hh hq.symm with h3 | h3 | h3
  · refine (hlin (K := 3 / 4) (a := 0) le_rfl fun u h0 h1 => ?_).trans (by simpa using h3)
    nlinarith [mul_nonneg h0 (sq_nonneg (2 * u - 1)), sq_nonneg (2 * u - 1)]
  · refine (hlin (K := 12 / 125) (a := 36 / 25) (by norm_num) fun u h0 h1 => ?_).trans h3
    nlinarith [mul_nonneg h0 (sq_nonneg (5 * u - 2)), sq_nonneg (5 * u - 2)]
  · refine (hlin (K := 0) (a := 27 / 16) (by norm_num) fun u h0 h1 => ?_).trans
      (by simpa using h3)
    nlinarith [mul_nonneg h0 (sq_nonneg (8 * u - 3))]

/-- **The mean of `(1 - tanh²)²` after a step** from a Gaussian point with mean `h` and variance
`w²`. The bound is linear in the law of `h`. -/
theorem sq_mul_integral_coshStep_one_sub_tanh_sq_sq_le (h w : ℝ) (hs : 0 ≤ s) :
    w ^ 2 * ∫ z, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) s (h + w * z) ∂gaussianReal 0 1 ≤
      Real.exp (-(s ^ 2 / 2)) *
          (w ^ 2 * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1) +
        (1 - Real.exp (-(s ^ 2 / 2))) * ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  set q := ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 with hq
  have hX : AEMeasurable (fun z : ℝ => h + w * z) (gaussianReal 0 1) := by fun_prop
  have hd := hasDerivAt_integral_coshStep_one_sub_tanh_sq_sq hX
  set F : ℝ → ℝ := fun r =>
    ∫ z, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) r (h + w * z) ∂gaussianReal 0 1 with hF
  have hG (r : ℝ) : HasDerivAt (fun r => Real.exp (r ^ 2 / 2) * (w ^ 2 * F r - q))
      (Real.exp (r ^ 2 / 2) * (r * (w ^ 2 * ∫ z, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2 *
        (12 * Real.tanh y ^ 2 - 3)) r (h + w * z) ∂gaussianReal 0 1 - q))) r := by
    refine ((((hasDerivAt_pow 2 r).div_const 2).exp).mul
      (((hd r).const_mul (w ^ 2)).sub_const q)).congr_deriv ?_
    push_cast
    ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun r _ => (hG r).continuousAt.continuousWithinAt)
    (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici, Set.mem_Ioi] at hr
      rw [(hG r).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonneg_of_nonpos
        hr.le (sub_nonpos.2 (sq_mul_integral_coshStep_le_integral_tanh_sq h w hr.le))))
    Set.self_mem_Ici hs hs
  have hF0 : F 0 = ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
    simp only [hF, coshStep_zero]
  rw [← hF0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    one_mul] at hanti
  have h2 := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (-(s ^ 2 / 2))).le
  rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul] at h2
  calc _ = w ^ 2 * F s := rfl
    _ ≤ _ := by rw [Real.exp_neg]; linarith

/-- **The mean of `tanh²` after a step** from a Gaussian point with mean `h` and variance `w²`. The
bound is linear in the law of `h`, and the coefficients are nonnegative with the sum `s²`. -/
theorem sq_mul_integral_coshStep_tanh_sq_le (h w : ℝ) (hs : 0 ≤ s) :
    w ^ 2 * ∫ z, coshStep (fun y => Real.tanh y ^ 2) s (h + w * z) ∂gaussianReal 0 1 ≤
      w ^ 2 * ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 +
        2 * (1 - Real.exp (-(s ^ 2 / 2))) *
          (w ^ 2 * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1) +
        (s ^ 2 - 2 * (1 - Real.exp (-(s ^ 2 / 2)))) *
          ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  have hX : AEMeasurable (fun z : ℝ => h + w * z) (gaussianReal 0 1) := by fun_prop
  have hd := hasDerivAt_integral_coshStep_tanh_sq hX
  set q := ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 with hq
  set A := ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1
  have he (r : ℝ) : HasDerivAt (fun r => 2 * (1 - Real.exp (-(r ^ 2 / 2))))
      (2 * (r * Real.exp (-(r ^ 2 / 2)))) r := by
    refine (((((hasDerivAt_pow 2 r).div_const 2).neg).exp.const_sub 1).const_mul 2).congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hG (r : ℝ) := ((hd r).const_mul (w ^ 2)).sub
    (((he r).mul_const (w ^ 2 * A)).add (((hasDerivAt_pow 2 r).sub (he r)).mul_const q))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun r _ => (hG r).continuousAt.continuousWithinAt)
    (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici, Set.mem_Ioi] at hr
      rw [(hG r).deriv]
      have h1 := mul_le_mul_of_nonneg_left
        (sq_mul_integral_coshStep_one_sub_tanh_sq_sq_le h w hr.le) (by linarith : 0 ≤ 2 * r)
      push_cast
      linarith) Set.self_mem_Ici hs hs
  simp only [Pi.sub_apply, Pi.add_apply, coshStep_zero] at hanti
  norm_num at hanti
  linarith

end ProbabilityTheory

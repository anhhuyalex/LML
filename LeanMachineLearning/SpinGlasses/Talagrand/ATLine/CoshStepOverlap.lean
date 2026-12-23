/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianCoshStep
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianHyperbolicRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation

/-!
# The overlap after a step of the replica symmetric field

Let `T_s` be the Gaussian step `ProbabilityTheory.coshStep`, whose density is `cosh`. For the field
`X = h + w Z` of the replica symmetric solution and `q = 𝔼 tanh² X`, the mean `𝔼 T_s tanh² (X)` is
the overlap of two replicas after a step of variance `s²`. This file gives two upper bounds for the
increase of the overlap, of the form `q + s² B`:

* `B = 1 - q` for every law of `X`;
* `B = 𝔼 (1 - tanh² X)²` if `|h| ≤ w²`. This is the constant of the de Almeida–Thouless condition.

In the remaining range `|h| > w²` the constant `1 - q` is small enough: `w² (1 - q) < q`. For
`w² = β² q` this says that `β² (1 - q) < 1`.

## Main declarations

* `ProbabilityTheory.integral_coshStep_tanh_sq_le`: the bound for every law.
* `ProbabilityTheory.integral_coshStep_tanh_sq_gaussianReal_le`: the bound for `|h| ≤ w²`.
* `ProbabilityTheory.sq_mul_one_sub_integral_tanh_sq_lt`: the range `|h| > w²`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem abs_one_sub_tanh_sq_sq_le (y : ℝ) : |(1 - Real.tanh y ^ 2) ^ 2| ≤ 1 := by
  have h := Real.tanh_sq_lt_one y
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (by linarith) (by linarith [sq_nonneg (Real.tanh y)])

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

/-- One step increases the mean of `tanh²` at most by the factor `s²` times `𝔼 (1 - tanh²)`. -/
theorem integral_coshStep_tanh_sq_le [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ ω, coshStep (fun y => Real.tanh y ^ 2) s (X ω) ∂μ ≤
      ∫ ω, Real.tanh (X ω) ^ 2 ∂μ + s ^ 2 * (1 - ∫ ω, Real.tanh (X ω) ^ 2 ∂μ) := by
  set F : ℝ → ℝ := fun s => ∫ ω, coshStep (fun y => Real.tanh y ^ 2) s (X ω) ∂μ with hF
  have hd := hasDerivAt_integral_coshStep_tanh_sq (μ := μ) hX
  have hm : Measurable fun y => Real.tanh y ^ 2 := by fun_prop
  have hm4 : Measurable fun y => (1 - Real.tanh y ^ 2) ^ 2 := by fun_prop
  have hi (s : ℝ) : Integrable (fun ω => coshStep (fun y => Real.tanh y ^ 2) s (X ω)) μ :=
    .of_bound ((measurable_coshStep hm s).comp_aemeasurable hX).aestronglyMeasurable 1
      (.of_forall fun ω => abs_coshStep_le Real.abs_tanh_sq_le_one s _)
  have h4 (r : ℝ) : ∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) r (X ω) ∂μ ≤ 1 - F r := by
    have e : 1 - F r = ∫ ω, (1 - coshStep (fun y => Real.tanh y ^ 2) r (X ω)) ∂μ := by
      rw [integral_sub (integrable_const _) (hi r)]; simp [hF]
    rw [e]
    refine integral_mono (.of_bound
      ((measurable_coshStep hm4 r).comp_aemeasurable hX).aestronglyMeasurable 1
      (.of_forall fun ω => abs_coshStep_le abs_one_sub_tanh_sq_sq_le r _))
      ((integrable_const _).sub (hi r)) fun ω => ?_
    dsimp only
    rw [← coshStep_const_sub hm Real.abs_tanh_sq_le_one]
    refine coshStep_le_coshStep hm4 (by fun_prop) (C' := 1) abs_one_sub_tanh_sq_sq_le (fun y => ?_)
      (fun y => ?_) r _
    · have h := Real.tanh_sq_lt_one y
      rw [abs_of_nonneg (by linarith)]
      linarith [sq_nonneg (Real.tanh y)]
    · have h := Real.tanh_sq_lt_one y
      rw [sq (1 - _)]
      exact mul_le_of_le_one_left (by linarith) (by linarith [sq_nonneg (Real.tanh y)])
  have hG (r : ℝ) : HasDerivAt (fun s => Real.exp (s ^ 2) * (1 - F s))
      (Real.exp (r ^ 2) * (2 * r * (1 - F r -
        ∫ ω, coshStep (fun y => (1 - Real.tanh y ^ 2) ^ 2) r (X ω) ∂μ))) r := by
    refine (((hasDerivAt_pow 2 r).exp).mul ((hd r).const_sub 1)).congr_deriv ?_
    push_cast
    ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun r _ => (hG r).continuousAt.continuousWithinAt)
    (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici, Set.mem_Ioi] at hr
      rw [(hG r).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith [h4 r])))
  have h0 := hmono Set.self_mem_Ici hs hs
  have hF0 : F 0 = ∫ ω, Real.tanh (X ω) ^ 2 ∂μ := by simp [hF, coshStep_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, one_mul] at h0
  rw [hF0] at h0
  have h1q : 0 ≤ 1 - ∫ ω, Real.tanh (X ω) ^ 2 ∂μ := by
    have := (abs_le.1 (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun ω => Real.tanh (X ω) ^ 2) (.of_forall fun ω => Real.abs_tanh_sq_le_one _))).2
    simpa using this
  have h2 := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-s ^ 2)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s ^ 2)) h1q
  change F s ≤ _
  linarith

/-- For a Gaussian point with mean `h` and variance `w² ≥ |h|` the constant is
`𝔼 (1 - tanh²)²`. -/
theorem integral_coshStep_tanh_sq_gaussianReal_le {h w s : ℝ} (hh : |h| ≤ w ^ 2) (hs : 0 ≤ s) :
    ∫ z, coshStep (fun y => Real.tanh y ^ 2) s (h + w * z) ∂gaussianReal 0 1 ≤
      ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 +
        s ^ 2 * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  set A := ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1
  have hd := hasDerivAt_integral_coshStep_tanh_sq (μ := gaussianReal 0 1)
    (X := fun z => h + w * z) (by fun_prop)
  have hG (r : ℝ) := (hd r).sub ((hasDerivAt_pow 2 r).mul_const A)
  have hmono := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun r _ => (hG r).continuousAt.continuousWithinAt)
    (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici, Set.mem_Ioi] at hr
      rw [(hG r).deriv]
      have h4 := integral_coshStep_comp_add_mul_gaussianReal_le
        (φ := fun y => (1 - Real.tanh y ^ 2) ^ 2) (by fun_prop) abs_one_sub_tanh_sq_sq_le
        (fun x y hxy => by
          have h1 := sq_le_sq.2 (Real.abs_tanh_le_abs_tanh.2 hxy)
          have h2 := Real.tanh_sq_lt_one y
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2) hh r
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 2 * r)
      push_cast
      rw [pow_one]
      linarith)
  have h0 := hmono Set.self_mem_Ici hs hs
  simp only [Pi.sub_apply, coshStep_zero] at h0
  linarith

/-- **An external field which is larger than the variance.** If `|h| > w²` and
`q = 𝔼 tanh² (h + w Z)`, then `w² (1 - q) < q`. -/
theorem sq_mul_one_sub_integral_tanh_sq_lt {h w : ℝ} (hh : w ^ 2 < |h|) :
    w ^ 2 * (1 - ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1) <
      ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : h ≠ 0 := by rintro rfl; simp at hh
    have : Real.tanh h ≠ 0 := by
      rw [← Real.tanh_zero]; exact fun e => h0 (Real.tanh_strictMono.injective e)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      integral_const, probReal_univ, one_smul]
    positivity
  have hb1 (y : ℝ) : |Real.tanh y| ≤ 1 := (Real.abs_tanh_lt_one y).le
  have hexp {A : ℝ → ℝ} (hA : Continuous A) (hC : ∀ y, |A y| ≤ 1) (a : ℝ) :
      Integrable (fun y => Real.exp (a * y) * A (w * y)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal a).mul_bdd (c := 1)
      (hA.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y => hC _)
  set p := ∫ z, Real.tanh (w ^ 2 + w * z) ^ 2 ∂gaussianReal 0 1 with hp
  -- the Nishimori identity for the mean `w²`
  have hN : ∫ z, Real.tanh (w ^ 2 + w * z) ∂gaussianReal 0 1 = p := by
    rw [hp, integral_comp_add_mul_gaussianReal_of_odd (B := Real.tanh)
      (fun y => Real.tanh_neg y) hw _ (hexp Real.continuous_tanh hb1),
      integral_comp_add_mul_gaussianReal_of_even (B := fun y => Real.tanh y ^ 2)
      (fun y => by simp only [Real.tanh_neg, neg_sq]) hw _
        (hexp (by fun_prop) Real.abs_tanh_sq_le_one)]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    have := (Real.cosh_pos (w * y)).ne'
    dsimp only
    rw [show w ^ 2 / w * y = w * y by field_simp, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hS := integral_id_mul_tanh_affine_gaussianReal w (w ^ 2)
  simp only [add_comm _ (w ^ 2)] at hS
  have hT : MemLp (fun z => Real.tanh (w ^ 2 + w * z)) 2 (gaussianReal 0 1) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun z => hb1 _)
  have hZ : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [integral_sub (integrable_const _) hT.integrable_sq, ← hp] at hS
  simp only [integral_const, probReal_univ, one_smul] at hS
  have hvar := sq_integral_mul_le_integral_sq_mul_variance hZ hT integral_id_gaussianReal
  rw [hS, integral_sq_gaussianReal_zero_one, one_mul, variance_eq_sub hT] at hvar
  simp only [Pi.pow_apply, hN, ← hp] at hvar
  have hp1 : p < 1 := by
    have hc : Continuous fun z => 1 - Real.tanh (w ^ 2 + w * z) ^ 2 := by fun_prop
    have h := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
      ((integrable_const _).sub hT.integrable_sq)
      (fun z => sub_nonneg.2 (Real.tanh_sq_lt_one _).le) (sub_pos.2 (Real.tanh_sq_lt_one _)).ne'
    rw [integral_sub (integrable_const _) hT.integrable_sq] at h
    simpa using h
  have hle : w ^ 2 * (1 - p) ≤ p := by
    refine le_of_mul_le_mul_right (a := 1 - p) ?_ (by linarith)
    linarith
  have hlt := SpinGlasses.integral_tanh_sq_lt_of_abs_lt (h := w ^ 2) (h' := h) hw
    (by rwa [abs_of_nonneg (sq_nonneg w)])
  simp only [add_comm (w * _)] at hlt
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left hlt.le 1) (sq_nonneg w)
  linarith

end ProbabilityTheory

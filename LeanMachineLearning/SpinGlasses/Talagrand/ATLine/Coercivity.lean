/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.EqualVariancePair
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConvexity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshStepOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianHyperbolicRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.TwoPointHoeffding
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.TwoReplicaBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshStep
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp

/-!
# Coercivity of the two-replica bound below the de Almeida–Thouless line

The bound `SpinGlasses.integral_log_sum_exp_pair_le` for the free energy of two replicas with the
overlap `v` depends on parameters. This file chooses the parameters, for every `v`, in such a way
that the bound is smaller than twice the replica symmetric free energy by `κ (v - q)²`, where `q` is
the replica symmetric overlap. The bound is
averaged over a law of the external field. The hypotheses are the strict de Almeida–Thouless
condition and a lower bound for the mean square of the magnetization. The constant `κ` is uniform in
the law, so the result holds for the empirical law of fields that depend on the site.

There are three cases.

* `|v| ≤ q`: a replica symmetric bound. The two fields have the covariance of the overlap `v`. The
  gain comes from the multiplier `lam`, and its coefficient is the de Almeida–Thouless condition.
* `v > q`: one step of the overlap from `q` to `v`. The overlap after the step is estimated in
  `GaussianCoshStepOverlap.lean` by a bound that is linear in the law of the field.
* `v < -q`: one step of the overlap from `-q` to `v`, with opposite signs in the two replicas. If
  the step is short, the replica symmetric bound is sufficient. If it is long, the gain comes from
  the strict convexity of the log-partition function and from the magnetization, which is not zero.

## Main declarations

* `SpinGlasses.pairGuerraBound_zero_le`, `SpinGlasses.pairGuerraBound_self_le`,
  `SpinGlasses.pairGuerraBound_neg_le`: the bounds for the three choices of the parameters.
* `SpinGlasses.mul_integral_integral_coshStep_tanh_sq_le`: the overlap after a step, averaged over
  the field.
* `SpinGlasses.exists_pos_forall_integral_pairGuerraBound_le`: coercivity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **A coupling costs at most its mean and half of its square.** -/
theorem pairLogCosh_le_add (lam x y : ℝ) :
    pairLogCosh lam x y ≤ pairLogCosh 0 x y + lam * (Real.tanh x * Real.tanh y) + lam ^ 2 / 2 := by
  have hq : |Real.tanh x * Real.tanh y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le).trans
      (Real.abs_tanh_lt_one y).le
  have h := cosh_add_mul_sinh_mul_exp_neg_le _ hq lam
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h
  rw [← Real.exp_le_exp, exp_pairLogCosh_eq_mul, add_assoc, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (h.trans_eq (congrArg _ (by ring))) (Real.exp_pos _).le

/-- **One step for two equal fields.** The two spins have the same field `x + s z`, and the mean
over `z` is taken with the parameter `1 / 2`. The coupling `lam` is multiplied by the overlap after
the step, and the error is quadratic in `lam`. -/
theorem logMeanExp_pairLogCosh_self_le (lam s x : ℝ) :
    logMeanExp (fun z => pairLogCosh lam (x + s * z) (x + s * z)) (gaussianReal 0 1) (1 / 2) ≤
      2 * Real.log 2 + 2 * Real.log (Real.cosh x) + s ^ 2 +
        lam * coshStep (fun y => Real.tanh y ^ 2) s x + 9 / 16 * lam ^ 2 := by
  have hi := integrable_exp_log_cosh_add_mul x s
  have hg : ∀ᵐ z ∂gaussianReal 0 1, lam / 2 * Real.tanh (x + s * z) ^ 2 ∈
      Set.Icc (min 0 (lam / 2)) (max 0 (lam / 2)) := .of_forall fun z => by
    have h0 := sq_nonneg (Real.tanh (x + s * z))
    have h1 := (Real.tanh_sq_lt_one (x + s * z)).le
    rcases le_total 0 (lam / 2) with hl | hl
    · rw [min_eq_left hl, max_eq_right hl]
      exact ⟨mul_nonneg hl h0, mul_le_of_le_one_right hl h1⟩
    · rw [min_eq_right hl, max_eq_left hl]
      exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hl h0⟩
  have hgm : AEStronglyMeasurable (fun z => lam / 2 * Real.tanh (x + s * z) ^ 2)
      (gaussianReal 0 1) := by fun_prop
  have key := log_integral_exp_add_le_of_mem_Icc hi hgm hg
  have hw : (max 0 (lam / 2) - min 0 (lam / 2)) ^ 2 = lam ^ 2 / 4 := by
    rw [max_sub_min_eq_abs, sq_abs]; ring
  have hc := logMeanExp_log_cosh_gaussianReal x s
  rw [logMeanExp_one] at hc
  rw [hw, integral_const_mul, integral_tilted_log_cosh_eq_coshStep (φ := fun y => Real.tanh y ^ 2)
    (by fun_prop) Real.abs_tanh_sq_le_one, hc] at key
  have hint : Integrable (fun z => Real.exp (Real.log (Real.cosh (x + s * z)) +
      lam / 2 * Real.tanh (x + s * z) ^ 2)) (gaussianReal 0 1) := by
    simp only [Real.exp_add]
    refine hi.mul_bdd (c := Real.exp (max 0 (lam / 2)))
      (Real.continuous_exp.comp_aestronglyMeasurable hgm) (hg.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hz.2
  have hle : ∫ z, Real.exp (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z)) ∂gaussianReal 0 1 ≤
      Real.exp (Real.log 2 + lam ^ 2 / 4) * ∫ z, Real.exp (Real.log (Real.cosh (x + s * z)) +
        lam / 2 * Real.tanh (x + s * z) ^ 2) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z => (Real.exp_pos _).le) (hint.const_mul _)
      (.of_forall fun z => ?_)
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := pairLogCosh_le_add lam (x + s * z) (x + s * z)
    rw [pairLogCosh_zero] at h
    linarith
  rw [logMeanExp_of_ne_zero (by norm_num)]
  have h1 : Real.log (∫ z, Real.exp (1 / 2 * pairLogCosh lam (x + s * z) (x + s * z))
      ∂gaussianReal 0 1) ≤ Real.log 2 + lam ^ 2 / 4 + Real.log (∫ z,
        Real.exp (Real.log (Real.cosh (x + s * z)) + lam / 2 * Real.tanh (x + s * z) ^ 2)
          ∂gaussianReal 0 1) := by
    refine (Real.log_le_log (integral_exp_pos (by
      simpa using (lipschitzWith_pairLogCosh_add lam x x 1).integrable_exp_mul_gaussianReal
        (1 / 2) 0 s)) hle).trans_eq ?_
    rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hint).ne', Real.log_exp]
  norm_num
  linarith

/-- **One step for two opposite fields.** The two spins have the fields `x + s z` and `y - s z`, and
the mean over `z` is taken with the parameter `1 / 2`. The bound is smaller than the sum of the two
free energies after a step, unless the two magnetizations `tanh x` and `tanh y` are opposite. -/
theorem logMeanExp_pairLogCosh_neg_le (s x y : ℝ) :
    logMeanExp (fun z => pairLogCosh 0 (x + s * z) (y - s * z)) (gaussianReal 0 1) (1 / 2) ≤
      2 * Real.log 2 + Real.log (Real.cosh x) + Real.log (Real.cosh y) + s ^ 2 -
        (1 - Real.exp (-(s ^ 2 / 2))) ^ 2 * (Real.tanh x + Real.tanh y) ^ 2 / 4 := by
  set M := Real.exp (-(s ^ 2 / 2)) *
    ∫ z, Real.tanh (s * z) * Real.sinh (s * z) ∂gaussianReal 0 1 with hM
  have h1 := integral_tanh_tilted_log_cosh s x
  have h2 := integral_tanh_tilted_log_cosh (-s) y
  simp only [neg_mul, Real.tanh_neg, Real.sinh_neg, mul_neg, neg_neg, neg_sq, integral_neg] at h2
  have hi2 := integrable_exp_log_cosh_add_mul y (-s)
  simp only [neg_mul] at hi2
  have key := two_mul_log_integral_exp_half_add_le (integrable_exp_log_cosh_add_mul x s) hi2
    (φ := fun z => Real.tanh (s * z)) (by fun_prop)
    (.of_forall fun z => (Real.abs_tanh_lt_one _).le)
  have c1 := logMeanExp_log_cosh_gaussianReal x s
  have c2 := logMeanExp_log_cosh_gaussianReal y (-s)
  rw [logMeanExp_one] at c1 c2
  simp only [neg_mul, neg_sq] at c2
  rw [c1, c2, h1, neg_eq_iff_eq_neg.1 h2] at key
  simp only [← hM] at key
  have hM0 := one_sub_exp_le_exp_mul_integral_tanh_mul_sinh s
  rw [← hM] at hM0
  have hE : 0 ≤ 1 - Real.exp (-(s ^ 2 / 2)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [sq_nonneg s]))
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE hM0 2)
    (sq_nonneg (Real.tanh x + Real.tanh y))
  have he : ∀ z, Real.exp (1 / 2 * pairLogCosh 0 (x + s * z) (y - s * z)) =
      2 * Real.exp ((Real.log (Real.cosh (x + s * z)) + Real.log (Real.cosh (y + -(s * z)))) / 2) :=
    fun z => by
      rw [pairLogCosh_zero, ← sub_eq_add_neg]
      set A := Real.log (Real.cosh (x + s * z))
      set B := Real.log (Real.cosh (y - s * z))
      rw [show 1 / 2 * (2 * Real.log 2 + A + B) = Real.log 2 + (A + B) / 2 by ring, Real.exp_add,
        Real.exp_log two_pos]
  have hpos : 0 < ∫ z, Real.exp ((Real.log (Real.cosh (x + s * z)) +
      Real.log (Real.cosh (y + -(s * z)))) / 2) ∂gaussianReal 0 1 := by
    refine integral_exp_pos (((integrable_exp_log_cosh_add_mul x s).add hi2).mono' (by fun_prop)
      (.of_forall fun z => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    set A := Real.log (Real.cosh (x + s * z))
    set B := Real.log (Real.cosh (y + -(s * z)))
    rcases le_total A B with h | h
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos A).le)
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos B).le)
  rw [logMeanExp_of_ne_zero (by norm_num)]
  simp only [he]
  rw [integral_const_mul, Real.log_mul two_ne_zero hpos.ne']
  norm_num
  nlinarith

variable {c h q u d s₁ s₂ w v K : ℝ}

/-- A function of the first root field has the mean of the same function of `h + w Z`. -/
private theorem integrable_and_integral_root {F : ℝ → ℝ} (hF : Measurable F)
    (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (hi : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1)) :
    Integrable (fun y : ℝ × ℝ => F (h + s₁ * y.1 + s₂ * y.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ y : ℝ × ℝ, F (h + s₁ * y.1 + s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ z, F (h + w * z) ∂gaussianReal 0 1 := by
  have h1 := integrable_and_integral_comp_add_mul_prod_gaussianReal hF hw.symm hi
  exact ⟨h1.1, (integral_prod _ h1.1).trans h1.2⟩

/-- A function of the second root field has the mean of the same function of `h + w Z`. -/
private theorem integrable_and_integral_root_sub {F : ℝ → ℝ} (hF : Measurable F)
    (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (hi : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1)) :
    Integrable (fun y : ℝ × ℝ => F (h + s₁ * y.1 - s₂ * y.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ y : ℝ × ℝ, F (h + s₁ * y.1 - s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ z, F (h + w * z) ∂gaussianReal 0 1 := by
  simpa only [neg_mul, ← sub_eq_add_neg] using
    integrable_and_integral_root hF (s₂ := -s₂) (by rwa [neg_sq]) hi

private theorem integrable_log_cosh_root (h w : ℝ) :
    Integrable (fun z => Real.log (Real.cosh (h + w * z))) (gaussianReal 0 1) := by
  simpa only [add_comm] using integrable_log_cosh_affine_gaussianReal w h

private theorem integrable_of_abs_le_one {F : ℝ → ℝ} (hF : Measurable F) (h1 : ∀ x, |F x| ≤ 1)
    (h w : ℝ) : Integrable (fun z => F (h + w * z)) (gaussianReal 0 1) :=
  .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun _ => h1 _)

/-- **The replica symmetric bound.** Without a step (`d = 0`) the bound is the replica symmetric
free energy of two independent replicas, with an error of second order in `v - u` and in the
multiplier `lam`, and with a gain which is linear in `lam`. -/
theorem pairGuerraBound_zero_le (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (c h q u m v lam : ℝ) :
    pairGuerraBound c h q u 1 0 s₁ s₂ lam m v ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 + c / 2 * (v - u) ^ 2 + lam ^ 2 / 2 -
        lam * (v - ∫ y : ℝ × ℝ, Real.tanh (h + s₁ * y.1 + s₂ * y.2) *
          Real.tanh (h + s₁ * y.1 - s₂ * y.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root_sub (F := fun x => Real.log (Real.cosh x)) (by fun_prop)
    hw (integrable_log_cosh_root h w)
  have i3 : Integrable (fun y : ℝ × ℝ => Real.tanh (h + s₁ * y.1 + s₂ * y.2) *
      Real.tanh (h + s₁ * y.1 - s₂ * y.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
        (Real.abs_tanh_lt_one _).le)
  have hle := integral_mono (integrable_logMeanExp_pairLogCosh lam h s₁ s₂ 1 0 m)
    ((((integrable_const (2 * Real.log 2)).add i1.1).add i2.1).add
      ((i3.const_mul lam).add (integrable_const (lam ^ 2 / 2)))) fun y => by
        simp only [zero_mul, mul_zero, add_zero, logMeanExp_const, Pi.add_apply]
        have h1 := pairLogCosh_le_add lam (h + s₁ * y.1 + s₂ * y.2) (h + s₁ * y.1 - s₂ * y.2)
        rw [pairLogCosh_zero] at h1
        linarith
  simp only [integral_add' (((integrable_const _).add i1.1).add i2.1)
      ((i3.const_mul lam).add (integrable_const _)), integral_add' ((integrable_const _).add i1.1)
      i2.1, integral_add' (integrable_const _) i1.1, integral_add' (i3.const_mul lam)
      (integrable_const _), i1.2, i2.2, integral_const_mul, integral_const, probReal_univ,
    one_smul] at hle
  rw [pairGuerraBound_def, mul_zero, Real.sqrt_zero]
  linarith

/-- The mean of `tanh x tanh y` for the two root fields is at least `q - 2 s₂² 𝔼 (1 - tanh²)²`. -/
theorem sub_le_integral_tanh_mul_tanh (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (h : ℝ) :
    ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 -
        2 * s₂ ^ 2 * ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ y : ℝ × ℝ, Real.tanh (h + s₁ * y.1 + s₂ * y.2) * Real.tanh (h + s₁ * y.1 - s₂ * y.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hd : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 :=
    funext fun x => (Real.hasDerivAt_tanh_one_sub_sq x).deriv
  have key := abs_integral_comp_mul_comp_sub_le_mul_integral_fderiv_sq Real.lipschitzWith_tanh
    h hw
  simp only [TauCeti.Probability.stdGaussian_real, smul_eq_mul, ← norm_deriv_eq_norm_fderiv,
    Real.norm_eq_abs, sq_abs, hd] at key
  linarith [(abs_le.1 key).1]

/-- **The bound for an overlap larger than `q`.** The step of the overlap is `d`, and the two
replicas have the same fields. -/
theorem pairGuerraBound_self_le (hc : 0 ≤ c) (hd : 0 ≤ d) (h q w lam : ℝ) :
    pairGuerraBound c h q q 1 d w 0 lam (1 / 2) (q + d) ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 + 9 / 16 * lam ^ 2 - lam * (q + d -
          ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * d)) (h + w * z) ∂gaussianReal 0 1) := by
  have hw : w ^ 2 + 0 ^ 2 = w ^ 2 := by ring
  have hTm : Measurable (coshStep (fun y => Real.tanh y ^ 2) (√(c * d))) :=
    measurable_coshStep (by fun_prop) _
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root (F := coshStep (fun y => Real.tanh y ^ 2) (√(c * d))) hTm
    hw (integrable_of_abs_le_one hTm (fun x => abs_coshStep_le Real.abs_tanh_sq_le_one _ x) h w)
  have hle := integral_mono (integrable_logMeanExp_pairLogCosh lam h w 0 1 (√(c * d)) (1 / 2))
    (((i1.1.const_mul 2).add (i2.1.const_mul lam)).add
      (integrable_const (2 * Real.log 2 + √(c * d) ^ 2 + 9 / 16 * lam ^ 2))) fun y => by
        have h1 := logMeanExp_pairLogCosh_self_le lam (√(c * d)) (h + w * y.1 + 0 * y.2)
        simp only [zero_mul, sub_zero, add_zero, one_mul, Pi.add_apply] at h1 ⊢
        linarith
  simp only [integral_add' ((i1.1.const_mul 2).add (i2.1.const_mul lam)) (integrable_const _),
    integral_add' (i1.1.const_mul 2) (i2.1.const_mul lam), integral_const_mul, i1.2, i2.2,
    Real.sq_sqrt (mul_nonneg hc hd), integral_const, probReal_univ, one_smul] at hle
  rw [pairGuerraBound_def]
  linarith

/-- **The bound for an overlap smaller than `-q`.** The two replicas have opposite steps. The gain
is the square of the mean magnetization, so it is positive if the external field is not zero. -/
theorem pairGuerraBound_neg_le (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (h q : ℝ) :
    pairGuerraBound c h q (-q) (-1) d s₁ s₂ 0 (1 / 2) (-q - d) ≤
      2 * Real.log 2 + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 +
        c / 2 * (1 - q) ^ 2 - (1 - Real.exp (-(c * d / 2))) ^ 2 *
          (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 := by
  set μ := ∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1 with hμ
  set M := (1 - Real.exp (-(c * d / 2))) ^ 2 with hM
  have i1 := integrable_and_integral_root (F := fun x => Real.log (Real.cosh x)) (by fun_prop) hw
    (integrable_log_cosh_root h w)
  have i2 := integrable_and_integral_root_sub (F := fun x => Real.log (Real.cosh x)) (by fun_prop)
    hw (integrable_log_cosh_root h w)
  have hT := integrable_of_abs_le_one (F := Real.tanh) (by fun_prop)
    (fun x => (Real.abs_tanh_lt_one x).le) h w
  have i3 := integrable_and_integral_root (F := Real.tanh) (by fun_prop) hw hT
  have i4 := integrable_and_integral_root_sub (F := Real.tanh) (by fun_prop) hw hT
  -- a linear lower bound of the square replaces Jensen's inequality
  have hle := integral_mono (integrable_logMeanExp_pairLogCosh 0 h s₁ s₂ (-1) (√(c * d)) (1 / 2))
    (((i1.1.add i2.1).add ((i3.1.add i4.1).const_mul (-(M * μ)))).add
      (integrable_const (2 * Real.log 2 + √(c * d) ^ 2 + M * μ ^ 2))) fun y => by
        have h1 := logMeanExp_pairLogCosh_neg_le (√(c * d)) (h + s₁ * y.1 + s₂ * y.2)
          (h + s₁ * y.1 - s₂ * y.2)
        rw [Real.sq_sqrt (mul_nonneg hc hd)] at h1 ⊢
        simp only [neg_one_mul, ← sub_eq_add_neg, Pi.add_apply]
        rw [← hM] at h1
        have h2 := mul_nonneg (sq_nonneg _ : 0 ≤ M) (sq_nonneg
          (Real.tanh (h + s₁ * y.1 + s₂ * y.2) + Real.tanh (h + s₁ * y.1 - s₂ * y.2) - 2 * μ))
        linarith
  simp only [integral_add' ((i1.1.add i2.1).add ((i3.1.add i4.1).const_mul _)) (integrable_const _),
    integral_add' (i1.1.add i2.1) ((i3.1.add i4.1).const_mul _), integral_add' i1.1 i2.1,
    integral_const_mul, integral_add' i3.1 i4.1, i1.2, i2.2, i3.2, i4.2, ← hμ,
    Real.sq_sqrt (mul_nonneg hc hd), integral_const, probReal_univ, one_smul] at hle
  rw [pairGuerraBound_def]
  linarith

/-! ### Averages over the external field

From here on the external field is random with the law `ν`, and all bounds are averaged over `ν`.
-/

section RandomField

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem integrable_integral_of_abs_le_one {F : ℝ → ℝ} (hF : Measurable F)
    (h1 : ∀ x, |F x| ≤ 1) (w : ℝ) :
    Integrable (fun h => ∫ z, F (h + w * z) ∂gaussianReal 0 1) ν :=
  integrable_integral_comp_of_bound hF.stronglyMeasurable h1 (by fun_prop)

/-- The mean overlap is at most one. -/
theorem integral_integral_tanh_sq_le_one (w : ℝ) :
    ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 := by
  have h1 (h : ℝ) : ‖∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1‖ ≤ 1 := by
    exact norm_integral_le_of_ae_norm_le
      (μ := gaussianReal 0 1) (.of_forall fun z => Real.abs_tanh_sq_le_one (h + w * z))
  have h2 := norm_integral_le_of_norm_le_const (μ := ν) (.of_forall h1)
  rw [probReal_univ, mul_one] at h2
  exact (le_abs_self _).trans h2

/-- A bound of the two-replica bound for every field gives a bound for the average over the
field. -/
private theorem integral_pairGuerraBound_le (hν : Integrable (fun h => h) ν) {F : ℝ → ℝ}
    (hF : Integrable F ν) {a e lam m : ℝ} (w : ℝ)
    (hle : ∀ h, pairGuerraBound c h q u e d s₁ s₂ lam m v ≤
      a + 2 * ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 + F h) :
    ∫ h, pairGuerraBound c h q u e d s₁ s₂ lam m v ∂ν ≤
      a + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν + ∫ h, F h ∂ν := by
  have hL : Integrable (fun h => ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1) ν := by
    simpa only [add_comm] using
      (integrable_log_cosh_affine_prod (m := 0) (v := 1) hν w).integral_prod_left
  have hi := (integrable_const (μ := ν) a).add (hL.const_mul 2)
  have hB := (lipschitzWith_pairGuerraBound_field c q u e d s₁ s₂ lam m v).integrable_comp hν
  refine (integral_mono hB (hi.add hF) hle).trans_eq ?_
  simp only [integral_add' hi hF, integral_add' (integrable_const _) (hL.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **The overlap after a step, averaged over the field.** If `w² = k q` with `q = 𝔼 tanh² X > 0`
and `k 𝔼 (1 - tanh² X)² ≤ 1 - δ`, then a step of variance `s²` increases the mean of `k tanh²` at
most by `s² (1 - δ exp (-s² / 2))`. -/
theorem mul_integral_integral_coshStep_tanh_sq_le {k δ s : ℝ} (hq0 : 0 < q) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hwq : w ^ 2 = k * q)
    (hq : ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q)
    (hAT : k * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 - δ) :
    k * ∫ h, ∫ z, coshStep (fun y => Real.tanh y ^ 2) s (h + w * z) ∂gaussianReal 0 1 ∂ν ≤
      k * q + s ^ 2 * (1 - δ * Real.exp (-(s ^ 2 / 2))) := by
  have hT := integrable_integral_of_abs_le_one (ν := ν)
    (measurable_coshStep (φ := fun y => Real.tanh y ^ 2) (by fun_prop) s)
      (abs_coshStep_le Real.abs_tanh_sq_le_one s) w
  have hQ := integrable_integral_of_abs_le_one (ν := ν) (F := fun y => Real.tanh y ^ 2)
    (by fun_prop) Real.abs_tanh_sq_le_one w
  have hA := integrable_integral_of_abs_le_one (ν := ν) (F := fun y => (1 - Real.tanh y ^ 2) ^ 2)
    (by fun_prop) Real.abs_one_sub_tanh_sq_sq_le w
  have key := integral_mono (hT.const_mul (w ^ 2)) (((hQ.const_mul (w ^ 2)).add
    ((hA.const_mul (w ^ 2)).const_mul (2 * (1 - Real.exp (-(s ^ 2 / 2)))))).add
      (hQ.const_mul (s ^ 2 - 2 * (1 - Real.exp (-(s ^ 2 / 2))))))
        fun h => sq_mul_integral_coshStep_tanh_sq_le h w hs
  rw [integral_add' ((hQ.const_mul _).add ((hA.const_mul _).const_mul _)) (hQ.const_mul _),
    integral_add' (hQ.const_mul _) ((hA.const_mul _).const_mul _)] at key
  simp only [integral_const_mul, hq, hwq] at key
  set E := Real.exp (-(s ^ 2 / 2)) with hE
  have hE1 : s ^ 2 / 2 * E ≤ 1 - E := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s ^ 2 / 2)) (Real.exp_pos
      (-(s ^ 2 / 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hE] at h1
    linarith
  have hE0 : 0 ≤ 1 - E := (by positivity : 0 ≤ s ^ 2 / 2 * E).trans hE1
  have h2 := mul_le_mul_of_nonneg_left hAT (mul_nonneg zero_le_two hE0)
  have h3 := mul_le_mul_of_nonneg_left hE1 (mul_nonneg zero_le_two hδ)
  refine le_of_mul_le_mul_left ?_ hq0
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (by linarith :
    2 * (1 - E) * (1 - δ) ≤ 2 * (1 - E) - s ^ 2 * (δ * E))) hq0.le
  linarith

/-- **Coercivity without a step.** For `u ≥ v` with `2 s₂² = c (q - u)`, the best multiplier gives
the gap `g² / 2` with `g = q - v - c (q - u) 𝔼 (1 - tanh²)²`, up to the error `c (v - u)² / 2`. -/
private theorem exists_integral_pairGuerraBound_zero_le (hν : Integrable (fun h => h) ν)
    (hsw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (hs : 2 * s₂ ^ 2 = c * (q - u))
    (hq : ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q) {g : ℝ} (hg : 0 ≤ g)
    (hgA : g ≤ q - v -
      c * (q - u) * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν) :
    ∃ lam, ∫ h, pairGuerraBound c h q u 1 0 s₁ s₂ lam (1 / 2) v ∂ν ≤
      2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
        c / 2 * (1 - q) ^ 2 + c / 2 * (v - u) ^ 2 - g ^ 2 / 2 := by
  have hQ := integrable_integral_of_abs_le_one (ν := ν) (F := fun y => Real.tanh y ^ 2)
    (by fun_prop) Real.abs_tanh_sq_le_one w
  have hA := integrable_integral_of_abs_le_one (ν := ν) (F := fun y => (1 - Real.tanh y ^ 2) ^ 2)
    (by fun_prop) Real.abs_one_sub_tanh_sq_sq_le w
  have hi := (hQ.const_mul (-g)).add (hA.const_mul (g * (c * (q - u))))
  refine ⟨-g, (integral_pairGuerraBound_le hν hi w (a := 2 * Real.log 2 + c / 2 * (1 - q) ^ 2 +
    c / 2 * (v - u) ^ 2 + g ^ 2 / 2 + g * v) fun h => ?_).trans ?_⟩
  · have h1 := pairGuerraBound_zero_le hsw c h q u (1 / 2) v (-g)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_integral_tanh_mul_tanh hsw h) hg
    rw [hs] at h2
    simp only [Pi.add_apply]
    linarith
  · rw [integral_add' (hQ.const_mul _) (hA.const_mul _), integral_const_mul, integral_const_mul,
      hq]
    have h1 := mul_le_mul_of_nonneg_left hgA hg
    linarith

/-- **Coercivity for an overlap `q + d > q`.** If the mean overlap after the step is at most
`q + d - g` with `g ≥ 0`, the best multiplier gives the gap `4 / 9 g²`. -/
private theorem exists_integral_pairGuerraBound_self_le (hν : Integrable (fun h => h) ν)
    (hc : 0 ≤ c) (hd : 0 ≤ d) {g : ℝ} (hg : 0 ≤ g)
    (hstep : ∫ h, ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * d)) (h + w * z)
      ∂gaussianReal 0 1 ∂ν ≤ q + d - g) :
    ∃ lam, ∫ h, pairGuerraBound c h q q 1 d w 0 lam (1 / 2) (q + d) ∂ν ≤
      2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
        c / 2 * (1 - q) ^ 2 - 4 / 9 * g ^ 2 := by
  have hT := integrable_integral_of_abs_le_one (ν := ν)
    (measurable_coshStep (φ := fun y => Real.tanh y ^ 2) (by fun_prop) (√(c * d)))
      (abs_coshStep_le Real.abs_tanh_sq_le_one _) w
  refine ⟨8 / 9 * g, (integral_pairGuerraBound_le hν (hT.const_mul (8 / 9 * g)) w
    (a := 2 * Real.log 2 + c / 2 * (1 - q) ^ 2 + 9 / 16 * (8 / 9 * g) ^ 2 - 8 / 9 * g * (q + d))
      fun h => ?_).trans ?_⟩
  · linarith [pairGuerraBound_self_le hc hd h q w (8 / 9 * g)]
  · rw [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hstep hg
    linarith

/-- **Coercivity for an overlap `-q - d < -q`.** The gain is the mean square of the
magnetization. -/
private theorem integral_pairGuerraBound_neg_le (hν : Integrable (fun h => h) ν) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsw : s₁ ^ 2 + s₂ ^ 2 = w ^ 2) (q : ℝ) :
    ∫ h, pairGuerraBound c h q (-q) (-1) d s₁ s₂ 0 (1 / 2) (-q - d) ∂ν ≤
      2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
        c / 2 * (1 - q) ^ 2 - (1 - Real.exp (-(c * d / 2))) ^ 2 *
          ∫ h, (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 ∂ν := by
  have hM := integrable_integral_of_abs_le_one (ν := ν) (F := Real.tanh) (by fun_prop)
    (fun x => (Real.abs_tanh_lt_one x).le) w
  have hM2 : Integrable (fun h => (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2) ν :=
    .of_bound (hM.aestronglyMeasurable.pow 2) 1 (.of_forall fun h => by
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ((norm_integral_le_of_norm_le_const (C := 1)
        (.of_forall fun z => (Real.abs_tanh_lt_one _).le)).trans_eq (by simp)))
  refine (integral_pairGuerraBound_le hν
    (hM2.const_mul (-(1 - Real.exp (-(c * d / 2))) ^ 2)) w
      (a := 2 * Real.log 2 + c / 2 * (1 - q) ^ 2) fun h => ?_).trans_eq ?_
  · linarith [pairGuerraBound_neg_le hc hd hsw h q]
  · rw [integral_const_mul]
    ring

/-- **Coercivity for an overlap `|v| ≤ q`,** with the gap `δ² (v - q)² / 2`. -/
private theorem exists_integral_pairGuerraBound_le_of_mem_Icc (hν : Integrable (fun h => h) ν)
    {a δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c * q = w ^ 2)
    (hq : ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q)
    (hAT : c * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 - δ)
    (hv : v ∈ Set.Icc (-q) q) :
    ∃ s₁ s₂ lam, s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧ s₁ ^ 2 - s₂ ^ 2 = a + c * v ∧
      ∫ h, pairGuerraBound c h q v 1 0 s₁ s₂ lam (1 / 2) v ∂ν ≤
        2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
          c / 2 * (1 - q) ^ 2 - δ ^ 2 / 2 * (v - q) ^ 2 := by
  obtain ⟨h2, h1⟩ := hv
  have hs2 : √(c * (q - v) / 2) ^ 2 = c * (q - v) / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc (by linarith)) zero_le_two)
  have hs1 : √(a + c * (q + v) / 2) ^ 2 = a + c * (q + v) / 2 :=
    Real.sq_sqrt (add_nonneg ha (div_nonneg (mul_nonneg hc (by linarith)) zero_le_two))
  have hqv : 0 ≤ q - v := sub_nonneg.2 h1
  have h3 := mul_le_mul_of_nonneg_left hAT hqv
  obtain ⟨lam, key⟩ := exists_integral_pairGuerraBound_zero_le (u := v) (v := v)
    (s₁ := √(a + c * (q + v) / 2)) (s₂ := √(c * (q - v) / 2)) hν (by rw [hs1, hs2, ← hac]; ring)
    (by rw [hs2]; ring) hq (mul_nonneg hδ hqv) (by linarith)
  exact ⟨_, _, lam, by rw [hs1, hs2]; ring, by rw [hs1, hs2]; ring, key.trans_eq (by ring)⟩

/-- **Coercivity for an overlap `v > q`,** with the gap `4 / 9 (δ exp (-k / 2))² (v - q)²`. -/
private theorem exists_integral_pairGuerraBound_le_of_gt (hν : Integrable (fun h => h) ν)
    {k δ : ℝ} (hδ : 0 ≤ δ) (hq0 : 0 < q) (hc : 0 ≤ c) (hck : c ≤ k) (hwq : w ^ 2 = k * q)
    (hq : ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q)
    (hAT : k * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 - δ)
    (hv : q < v) (hv1 : v ≤ 1) :
    ∃ lam, ∫ h, pairGuerraBound c h q q 1 (v - q) w 0 lam (1 / 2) v ∂ν ≤
      2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
        c / 2 * (1 - q) ^ 2 - 4 / 9 * (δ * Real.exp (-(k / 2))) ^ 2 * (v - q) ^ 2 := by
  have hd : 0 ≤ v - q := by linarith
  have hk : 0 ≤ k := hc.trans hck
  have hs : √(c * (v - q)) ^ 2 = c * (v - q) := Real.sq_sqrt (mul_nonneg hc hd)
  set E := Real.exp (-(k / 2)) with hE
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hδ1 : δ ≤ 1 := by
    have := mul_nonneg hk (integral_nonneg fun h => integral_nonneg fun z => sq_nonneg _ :
      0 ≤ ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν)
    linarith
  have hδE : δ * E ≤ 1 := (mul_le_of_le_one_right hδ hE1).trans hδ1
  have hstep : ∫ h, ∫ z, coshStep (fun y => Real.tanh y ^ 2) (√(c * (v - q))) (h + w * z)
      ∂gaussianReal 0 1 ∂ν ≤ q + (v - q) - δ * E * (v - q) := by
    rcases hk.eq_or_lt with rfl | hk0
    · obtain rfl : c = 0 := le_antisymm hck hc
      simp only [zero_mul, Real.sqrt_zero, coshStep_zero, hq]
      linarith [mul_nonneg (sub_nonneg.2 hδE) hd]
    · have h1 := mul_integral_integral_coshStep_tanh_sq_le (s := √(c * (v - q))) hq0
        (Real.sqrt_nonneg _) hδ hwq hq hAT
      rw [hs] at h1
      have h2 : E ≤ Real.exp (-(c * (v - q) / 2)) := by
        refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ zero_le_two))
        exact (mul_le_of_le_one_right hc (by linarith)).trans hck
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hδ) (mul_nonneg hc hd)
      have h4 := mul_le_mul_of_nonneg_right hck (mul_nonneg hd (sub_nonneg.2 hδE))
      exact le_of_mul_le_mul_left (by linarith) hk0
  obtain ⟨lam, key⟩ := exists_integral_pairGuerraBound_self_le hν hc hd
    (mul_nonneg (mul_nonneg hδ (Real.exp_pos _).le) hd) hstep
  rw [add_sub_cancel] at key
  exact ⟨lam, key.trans_eq (by ring)⟩

/-- **Coercivity for an overlap `v < -q`.** If the step from `-q` to `v` is short, the parameters of
the case `v = -q` give the gap. If it is long, the gain comes from the magnetization. -/
private theorem exists_integral_pairGuerraBound_le_of_lt_neg (hν : Integrable (fun h => h) ν)
    {a δ : ℝ} (hδ : 0 ≤ δ) (hq0 : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c * q = w ^ 2)
    (hq : ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q)
    (hAT : c * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 - δ)
    (hv : v < -q) (hv1 : -1 ≤ v) :
    ∃ e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * -q + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
      s₁ ^ 2 - s₂ ^ 2 = a + c * -q ∧ ∫ h, pairGuerraBound c h q (-q) e d s₁ s₂ lam (1 / 2) v ∂ν ≤
        2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
          c / 2 * (1 - q) ^ 2 - min (q ^ 2 * δ ^ 2) ((1 - Real.exp (-(q ^ 2 * δ ^ 2))) ^ 2 *
            ∫ h, (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 ∂ν) := by
  have hs1 : √a ^ 2 = a := Real.sq_sqrt ha
  have hs2 : √(c * q) ^ 2 = c * q := Real.sq_sqrt (mul_nonneg hc hq0)
  have hsw : √a ^ 2 + √(c * q) ^ 2 = a + c * q := by rw [hs1, hs2]
  have hsw' : √a ^ 2 - √(c * q) ^ 2 = a + c * -q := by rw [hs1, hs2]; ring
  rcases le_or_gt (c * (v + q) ^ 2) (2 * (q ^ 2 * δ ^ 2)) with h3 | h3
  · have h4 := mul_le_mul_of_nonneg_left hAT (mul_nonneg zero_le_two hq0)
    obtain ⟨lam, key⟩ := exists_integral_pairGuerraBound_zero_le (u := -q) (v := v)
      (g := 2 * q * δ) hν (hsw.trans hac) (by rw [hs2]; ring) hq (by positivity) (by linarith)
    refine ⟨1, 0, √a, √(c * q), lam, le_rfl, one_pow 2, by linarith, hsw, hsw', key.trans ?_⟩
    have h5 := min_le_left (q ^ 2 * δ ^ 2) ((1 - Real.exp (-(q ^ 2 * δ ^ 2))) ^ 2 *
      ∫ h, (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 ∂ν)
    linarith
  · have hy : 0 ≤ -v - q := by linarith
    refine ⟨-1, -v - q, √a, √(c * q), 0, hy, by norm_num, by linarith, hsw, hsw', ?_⟩
    have key := integral_pairGuerraBound_neg_le hν hc hy (hsw.trans hac) q
    rw [show -q - (-v - q) = v by ring] at key
    refine key.trans (sub_le_sub_left ((min_le_right _ _).trans ?_) _)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) (sub_le_sub_left
        (Real.exp_le_exp.2 (neg_le_neg ?_)) 1) 2) (integral_nonneg fun h => sq_nonneg _)
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy (by linarith : -v - q ≤ 1)) hc
    linarith

/-- **Coercivity of the two-replica bound, for a random external field.** Let `h` have the law `ν`
with a finite first moment, and let `q = 𝔼 tanh² (h + w Z)` with `w² = k q`. Assume the strict de
Almeida–Thouless condition `k 𝔼 (1 - tanh² (h + w Z))² ≤ 1 - δ`, and that the mean square
`𝔼 (𝔼 [tanh (h + w Z) | h])²` of the magnetization is at least `μ₀`. Then, for all points `(a, c)`
of the path `a + c q = k q` and all overlaps `v`, some choice of the parameters makes the averaged
two-replica bound smaller than twice the replica symmetric free energy by `κ (v - q)²`.

The constant `κ > 0` depends only on lower bounds of `δ`, `q` and `μ₀` and on an upper bound of
`k`. It does not depend on the law `ν`. The parameters do not depend on the value of `h`. The
parameter of the cascade is always `1 / 2`. -/
theorem exists_pos_forall_integral_pairGuerraBound_le {K δ q₀ μ₀ : ℝ} (hδ : 0 < δ) (hq₀ : 0 < q₀)
    (hμ₀ : 0 < μ₀) :
    ∃ κ > 0, ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν], Integrable (fun h => h) ν →
      ∀ {k q w : ℝ}, k ≤ K → q₀ ≤ q → w ^ 2 = k * q →
      ∫ h, ∫ z, Real.tanh (h + w * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q →
      k * ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν ≤ 1 - δ →
      μ₀ ≤ ∫ h, (∫ z, Real.tanh (h + w * z) ∂gaussianReal 0 1) ^ 2 ∂ν →
      ∀ a c, 0 ≤ a → 0 ≤ c → a + c * q = w ^ 2 → ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
        s₁ ^ 2 - s₂ ^ 2 = a + c * u ∧ ∫ h, pairGuerraBound c h q u e d s₁ s₂ lam (1 / 2) v ∂ν ≤
          2 * Real.log 2 + 2 * ∫ h, ∫ z, Real.log (Real.cosh (h + w * z)) ∂gaussianReal 0 1 ∂ν +
            c / 2 * (1 - q) ^ 2 - κ * (v - q) ^ 2 := by
  set M := 1 - Real.exp (-(q₀ ^ 2 * δ ^ 2)) with hM
  have hM0 : 0 < M := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
  set δ' := δ * Real.exp (-(K / 2)) with hδ'
  have hδ0' : 0 < δ' := by positivity
  refine ⟨min (min (δ ^ 2 / 2) (4 / 9 * δ' ^ 2)) (min (q₀ ^ 2 * δ ^ 2 / 4) (M ^ 2 * μ₀ / 4)),
    by positivity, fun {ν} _ hν {k q w} hkK hq₀q hwq hq hAT hμ a c ha hc hac v hv => ?_⟩
  set κ := min (min (δ ^ 2 / 2) (4 / 9 * δ' ^ 2)) (min (q₀ ^ 2 * δ ^ 2 / 4) (M ^ 2 * μ₀ / 4))
  have hκ1 : κ ≤ δ ^ 2 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ 4 / 9 * δ' ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ q₀ ^ 2 * δ ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ4 : κ ≤ M ^ 2 * μ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hq0 : 0 < q := hq₀.trans_le hq₀q
  have hck : c ≤ k := le_of_mul_le_mul_right (by linarith [hac.trans hwq]) hq0
  have hvq : (v - q) ^ 2 ≤ 4 := by
    have hq1 : q ≤ 1 := hq ▸ integral_integral_tanh_sq_le_one w
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact sq_le_sq' (by linarith [hv.1]) (by linarith [hv.2])
  have hATc := (mul_le_mul_of_nonneg_right hck (integral_nonneg fun h => integral_nonneg
    fun z => sq_nonneg _ : 0 ≤ ∫ h, ∫ z, (1 - Real.tanh (h + w * z) ^ 2) ^ 2
      ∂gaussianReal 0 1 ∂ν)).trans hAT
  rcases lt_or_ge q v with h1 | h1
  · obtain ⟨lam, key⟩ :=
      exists_integral_pairGuerraBound_le_of_gt hν hδ.le hq0 hc hck hwq hq hAT h1 hv.2
    refine ⟨q, 1, v - q, w, 0, lam, by linarith, one_pow 2, by linarith, by rw [hac]; ring,
      by rw [hac]; ring, key.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hκ2.trans ?_)
        (sq_nonneg _)) _)⟩
    have h2 : δ' ≤ δ * Real.exp (-(k / 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hδ.le
    linarith [pow_le_pow_left₀ hδ0'.le h2 2]
  rcases le_or_gt (-q) v with h2 | h2
  · obtain ⟨s₁, s₂, lam, hs, hs', key⟩ :=
      exists_integral_pairGuerraBound_le_of_mem_Icc hν hδ.le ha hc hac hq hATc ⟨h2, h1⟩
    exact ⟨v, 1, 0, s₁, s₂, lam, le_rfl, one_pow 2, by linarith, hs, hs', key.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hκ1 (sq_nonneg _)) _)⟩
  · obtain ⟨e, d, s₁, s₂, lam, hd, he, hu, hs, hs', key⟩ :=
      exists_integral_pairGuerraBound_le_of_lt_neg hν hδ.le hq0.le ha hc hac hq hATc h2 hv.1
    refine ⟨-q, e, d, s₁, s₂, lam, hd, he, hu, hs, hs', key.trans (sub_le_sub_left
      ((mul_le_mul_of_nonneg_left hvq (by positivity)).trans (le_min ?_ ?_)) _)⟩
    · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀.le hq₀q 2) (sq_nonneg δ)
      linarith
    · have h3 : M ≤ 1 - Real.exp (-(q ^ 2 * δ ^ 2)) := sub_le_sub_left (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀.le hq₀q 2) (sq_nonneg δ)))) 1
      have := mul_le_mul (pow_le_pow_left₀ hM0.le h3 2) hμ hμ₀.le (sq_nonneg _)
      linarith

end RandomField

end SpinGlasses

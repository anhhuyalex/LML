/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedEntropy

/-!
# Lower bounds for the variance under a tilted Gaussian measure

Let `γ` be the standard Gaussian measure on `ℝ`, and let `ν` be the probability measure with a
density proportional to `exp F` with respect to `γ`, where `F` has a bounded derivative. This file
proves the lower bound `(∫ A' dν)² ≤ (1 - ∫ F'' dν) * Var A` for the variance of a function `A`. It
is the inequality of Cramér and Rao for the translations of `ν`: the score is `y - F' y`, and its
second moment is `1 - ∫ F'' dν` by an integration by parts.

It also proves that the means of `cosh (a + b y)` and of its inverse for the measure `ν` are
comparable to `cosh a` and `(cosh a)⁻¹`.

## Main results

* `ProbabilityTheory.integral_sub_deriv_mul_tilted_gaussianReal`: the integration by parts for `ν`.
* `ProbabilityTheory.sq_integral_deriv_tilted_gaussianReal_le_mul_variance`: the lower bound of the
  variance.
* `ProbabilityTheory.integral_cosh_tilted_gaussianReal_le`,
  `ProbabilityTheory.mul_inv_cosh_le_integral_tilted_gaussianReal`: the means of `cosh` and of its
  inverse.
* `ProbabilityTheory.integral_cosh_comp_affine_tilted_gaussianReal_le`,
  `ProbabilityTheory.mul_inv_cosh_le_integral_comp_affine_tilted_gaussianReal`: the same bounds for
  the tilted measure of one Gaussian step.
-/

@[expose] public section

open MeasureTheory Asymptotics

namespace ProbabilityTheory

variable {F A : ℝ → ℝ} {C D D₂ : ℝ}

/-- A function of linear growth is square integrable for a Gaussian measure that is tilted by a
function with a bounded derivative. -/
theorem memLp_two_tilted_gaussianReal_of_isBigO (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (hA : Measurable A) (hO : A =O[⊤] fun x => 1 + |x|) :
    MemLp A 2 ((gaussianReal 0 1).tilted F) := by
  have hFO := (hF.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hFm := hF.continuous.measurable
  obtain ⟨C, hC, h⟩ := hO.exists_abs_le_one_add_abs
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun x => F x + (1 + |x|))
    (by fun_prop) (hFO.add (isBigO_refl _ _)) 1 0 1
  rw [memLp_two_iff_integrable_sq hA.aestronglyMeasurable,
    integrable_tilted_iff (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)]
  refine (hi.const_mul (2 * C ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y => ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  simp only [one_mul, zero_add, Real.exp_add (F y)]
  have h1 : (1 + |y|) ^ 2 ≤ 2 * Real.exp (1 + |y|) := by
    linarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1 + |y|), abs_nonneg y]
  have h2 : A y ^ 2 ≤ C ^ 2 * (1 + |y|) ^ 2 := by
    rw [← mul_pow, ← sq_abs (A y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h y) 2
  calc Real.exp (F y) * A y ^ 2 ≤ Real.exp (F y) * (C ^ 2 * (2 * Real.exp (1 + |y|))) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 2 * C ^ 2 * (Real.exp (F y) * Real.exp (1 + |y|)) := by ring

/-- **Integration by parts for a tilted Gaussian measure:** `∫ (y - F' y) A y = ∫ A' y` for the
measure with the density `exp F`, up to normalization, and a function `A` with a bounded
derivative. -/
theorem integral_sub_deriv_mul_tilted_gaussianReal (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (hA : Differentiable ℝ A) (hC : ∀ x, |deriv A x| ≤ C) :
    ∫ y, (y - deriv F y) * A y ∂(gaussianReal 0 1).tilted F =
      ∫ y, deriv A y ∂(gaussianReal 0 1).tilted F := by
  have he := integrable_exp_gaussianReal_of_abs_deriv_le hF hD
  have := isProbabilityMeasure_tilted he
  have hA2 := memLp_two_tilted_gaussianReal_of_isBigO hF hD hA.continuous.measurable
    (hA.lipschitzWith_of_abs_deriv_le hC).isBigO_one_add_abs
  have h1 := (memLp_two_tilted_gaussianReal_of_isBigO hF hD measurable_id
    LipschitzWith.id.isBigO_one_add_abs).integrable_mul hA2
  have h2 := (memLp_two_tilted_gaussianReal_of_isBigO hF hD (measurable_deriv F)
    (isBigO_one_add_abs_of_forall_abs_le hD)).integrable_mul hA2
  have h3 := integrable_tilted_gaussianReal_of_isBigO hF hD (measurable_deriv A)
    (isBigO_one_add_abs_of_forall_abs_le hC)
  have h := integral_id_smul_gaussianReal_eq 1 (F := fun y => Real.exp (F y) * A y)
    (F' := fun y => Real.exp (F y) * (deriv A y + deriv F y * A y))
    (fun y => ((hF y).hasDerivAt.exp.mul (hA y).hasDerivAt).congr_deriv (by ring))
    (((integrable_tilted_iff he _).1 h1).congr (ae_of_all _ fun y => by
      simp only [Pi.mul_apply, id, smul_eq_mul]; ring))
    ((integrable_tilted_iff he _).1 (h3.add h2))
  have e : ∫ y, y * A y ∂(gaussianReal 0 1).tilted F =
      ∫ y, (deriv A y + deriv F y * A y) ∂(gaussianReal 0 1).tilted F := by
    simp only [integral_tilted, smul_eq_mul, NNReal.coe_one, one_mul, div_mul_eq_mul_div,
      integral_div] at h ⊢
    rw [← h]
    exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun y => by ring))
  have e1 := integral_sub h1 h2
  have e2 := integral_add h3 h2
  simp only [Pi.mul_apply, id] at e1 e2
  simp only [sub_mul]
  rw [e1, e, e2, add_sub_cancel_right]

/-- **A lower bound of the variance under a tilted Gaussian measure,** the inequality of Cramér and
Rao: `(∫ A')² ≤ (1 - ∫ F'') * Var A` for the measure with the density `exp F`, up to
normalization. -/
theorem sq_integral_deriv_tilted_gaussianReal_le_mul_variance (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (hF' : Differentiable ℝ (deriv F))
    (hD₂ : ∀ x, |deriv (deriv F) x| ≤ D₂) (hA : Differentiable ℝ A)
    (hC : ∀ x, |deriv A x| ≤ C) :
    (∫ y, deriv A y ∂(gaussianReal 0 1).tilted F) ^ 2 ≤
      (1 - ∫ y, deriv (deriv F) y ∂(gaussianReal 0 1).tilted F) *
        Var[A; (gaussianReal 0 1).tilted F] := by
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)
  have hS : Differentiable ℝ fun y => y - deriv F y := differentiable_id.sub hF'
  have hS' (y : ℝ) : deriv (fun y => y - deriv F y) y = 1 - deriv (deriv F) y :=
    ((hasDerivAt_id y).sub (hF' y).hasDerivAt).deriv
  have hSb (y : ℝ) : |deriv (fun y => y - deriv F y) y| ≤ 1 + D₂ := by
    rw [hS']
    exact (abs_sub _ _).trans (add_le_add abs_one.le (hD₂ y))
  have h0 := integral_sub_deriv_mul_tilted_gaussianReal hF hD
    (A := fun _ => 1) (differentiable_const 1) (C := 0) (by simp)
  have h1 := integral_sub_deriv_mul_tilted_gaussianReal hF hD hS hSb
  simp only [mul_one, deriv_const, integral_zero] at h0
  have h2 := sq_integral_mul_le_integral_sq_mul_variance
    (memLp_two_tilted_gaussianReal_of_isBigO hF hD hS.continuous.measurable
      (hS.lipschitzWith_of_abs_deriv_le hSb).isBigO_one_add_abs)
    (memLp_two_tilted_gaussianReal_of_isBigO hF hD hA.continuous.measurable
      (hA.lipschitzWith_of_abs_deriv_le hC).isBigO_one_add_abs) h0
  simp only [sq (_ - deriv F _), h1, hS',
    integral_sub_deriv_mul_tilted_gaussianReal hF hD hA hC] at h2
  rwa [integral_sub (integrable_const _) (integrable_tilted_gaussianReal_of_isBigO hF hD
    (measurable_deriv _) (isBigO_one_add_abs_of_forall_abs_le hD₂)), integral_const, probReal_univ,
    one_smul] at h2

/-- The exponential moments of a tilted Gaussian measure. -/
theorem integral_exp_const_mul_tilted_gaussianReal_le (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (b : ℝ) :
    Integrable (fun y => Real.exp (b * y)) ((gaussianReal 0 1).tilted F) ∧
      ∫ y, Real.exp (b * y) ∂(gaussianReal 0 1).tilted F ≤ Real.exp (b ^ 2 / 2 + |b| * D) := by
  have he := integrable_exp_gaussianReal_of_abs_deriv_le hF hD
  have hL := hF.lipschitzWith_of_abs_deriv_le hD
  have hFm := hF.continuous.measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hFb (y : ℝ) : F (y + b) ≤ |b| * D + F y := by
    have h := hL.dist_le_mul (y + b) y
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.coe_toNNReal _ hD0] at h
    linarith [le_abs_self (F (y + b) - F y)]
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO (U := fun x => F x + b * x)
    (by fun_prop) (hL.isBigO_one_add_abs.add
      (LipschitzWith.id.isBigO_one_add_abs.const_mul_left b)) 1 0 1
  simp only [one_mul, zero_add, Real.exp_add] at hi
  refine ⟨(integrable_tilted_iff he _).2 (by simpa only [smul_eq_mul] using hi), ?_⟩
  have hshift := integral_gaussianReal_add_const_eq (fun y => Real.exp (F y)) b
  have hi' := (integrable_exp_mul_comp_gaussianReal_of_isBigO hFm hL.isBigO_one_add_abs 1 b 1)
  simp only [one_mul, add_comm b] at hi'
  have hle := integral_mono hi' (he.const_mul (Real.exp (|b| * D))) fun y => by
    simpa only [← Real.exp_add] using Real.exp_le_exp.2 (hFb y)
  rw [integral_const_mul, hshift] at hle
  rw [integral_tilted_eq_div, div_le_iff₀ (integral_exp_pos he), Real.exp_add, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← Real.exp_add]
  ring_nf

/-- **The mean of `cosh` under a tilted Gaussian measure** is at most a constant times the value at
the centre. -/
theorem integral_cosh_tilted_gaussianReal_le (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (a b : ℝ) :
    Integrable (fun y => Real.cosh (a + b * y)) ((gaussianReal 0 1).tilted F) ∧
      ∫ y, Real.cosh (a + b * y) ∂(gaussianReal 0 1).tilted F ≤
        Real.exp (b ^ 2 / 2 + |b| * D) * Real.cosh a := by
  obtain ⟨h1, h2⟩ := integral_exp_const_mul_tilted_gaussianReal_le hF hD b
  obtain ⟨h3, h4⟩ := integral_exp_const_mul_tilted_gaussianReal_le hF hD (-b)
  rw [neg_sq, abs_neg] at h4
  have e (y : ℝ) : Real.cosh (a + b * y) =
      Real.exp a / 2 * Real.exp (b * y) + Real.exp (-a) / 2 * Real.exp (-b * y) := by
    rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, neg_mul]
    ring
  simp only [e]
  refine ⟨(h1.const_mul _).add (h3.const_mul _), ?_⟩
  rw [integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul,
    Real.cosh_eq]
  calc _ ≤ Real.exp a / 2 * Real.exp (b ^ 2 / 2 + |b| * D) +
        Real.exp (-a) / 2 * Real.exp (b ^ 2 / 2 + |b| * D) := by gcongr
    _ = _ := by ring

/-- **The mean of `(cosh)⁻¹` under a tilted Gaussian measure** is at least a constant times the
value at the centre. -/
theorem mul_inv_cosh_le_integral_tilted_gaussianReal (hF : Differentiable ℝ F)
    (hD : ∀ x, |deriv F x| ≤ D) (a b : ℝ) :
    Real.exp (-(b ^ 2 / 2 + |b| * D)) * (Real.cosh a)⁻¹ ≤
      ∫ y, (Real.cosh (a + b * y))⁻¹ ∂(gaussianReal 0 1).tilted F := by
  have := isProbabilityMeasure_tilted (integrable_exp_gaussianReal_of_abs_deriv_le hF hD)
  obtain ⟨h1, h2⟩ := integral_cosh_tilted_gaussianReal_le hF hD a b
  have hpos : 0 < ∫ y, Real.cosh (a + b * y) ∂(gaussianReal 0 1).tilted F :=
    one_pos.trans_le (by
      simpa using integral_mono (integrable_const (1 : ℝ)) h1 fun y => Real.one_le_cosh _)
  rw [Real.exp_neg, ← mul_inv]
  refine (inv_anti₀ hpos h2).trans (inv_integral_le_integral_inv (ae_of_all _ fun y =>
    Real.cosh_pos _) (.of_bound (Measurable.aestronglyMeasurable (by
      have := Real.measurable_cosh
      fun_prop)) 1 (ae_of_all _ fun y => ?_)))
  rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.cosh_pos _).le)]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)

/-- The function `z ↦ t U(x + s z)` in the exponent of a tilted measure and its derivative. -/
theorem differentiable_and_deriv_const_mul_comp_affine {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    (t x s : ℝ) : Differentiable ℝ (fun z => t * U (x + s * z)) ∧
      deriv (fun z => t * U (x + s * z)) = fun z => t * s * deriv U (x + s * z) := by
  have h (z : ℝ) := ((hU (x + s * z)).hasDerivAt.comp z
    (((hasDerivAt_id z).const_mul s).const_add x)).const_mul t
  exact ⟨fun z => (h z).differentiableAt, funext fun z => (h z).deriv.trans (by ring)⟩

/-- The exponent in the bounds of the means of `cosh` for one Gaussian step. -/
private theorem sq_div_two_add_abs_mul_le {t : ℝ} (hD : 0 ≤ D) (ht : |t| ≤ 1) (s k : ℝ) :
    (k * s) ^ 2 / 2 + |k * s| * (|t * s| * D) ≤ (k ^ 2 / 2 + |k| * D) * s ^ 2 := by
  rw [abs_mul, abs_mul, show (k * s) ^ 2 / 2 + |k| * |s| * (|t| * |s| * D) =
    k ^ 2 / 2 * s ^ 2 + |k| * D * (|t| * |s| ^ 2) by ring, sq_abs, add_mul]
  gcongr
  exact mul_le_of_le_one_left (sq_nonneg s) ht

/-- **The mean of `cosh (k ·)` for one Gaussian step** with a weight `t`, `|t| ≤ 1`, and a function
`U` with `|U'| ≤ D`. -/
theorem integral_cosh_comp_affine_tilted_gaussianReal_le {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    (hD : ∀ x, |deriv U x| ≤ D) {t : ℝ} (ht : |t| ≤ 1) (x s k : ℝ) :
    Integrable (fun z => Real.cosh (k * (x + s * z)))
        ((gaussianReal 0 1).tilted fun z => t * U (x + s * z)) ∧
      ∫ z, Real.cosh (k * (x + s * z)) ∂(gaussianReal 0 1).tilted (fun z => t * U (x + s * z)) ≤
        Real.exp ((k ^ 2 / 2 + |k| * D) * s ^ 2) * Real.cosh (k * x) := by
  obtain ⟨h1, h2⟩ := differentiable_and_deriv_const_mul_comp_affine hU t x s
  have h := integral_cosh_tilted_gaussianReal_le h1 (D := |t * s| * D) (fun z => by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)) (k * x) (k * s)
  simp only [mul_add, ← mul_assoc]
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.cosh_pos _).le)⟩
  simpa only [mul_assoc] using sq_div_two_add_abs_mul_le ((abs_nonneg _).trans (hD 0)) ht s k

/-- **The mean of `(cosh (k ·))⁻¹` for one Gaussian step** with a weight `t`, `|t| ≤ 1`, and a
function `U` with `|U'| ≤ D`. -/
theorem mul_inv_cosh_le_integral_comp_affine_tilted_gaussianReal {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hD : ∀ x, |deriv U x| ≤ D) {t : ℝ} (ht : |t| ≤ 1) (x s k : ℝ) :
    Real.exp (-((k ^ 2 / 2 + |k| * D) * s ^ 2)) * (Real.cosh (k * x))⁻¹ ≤
      ∫ z, (Real.cosh (k * (x + s * z)))⁻¹
        ∂(gaussianReal 0 1).tilted fun z => t * U (x + s * z) := by
  obtain ⟨h1, h2⟩ := differentiable_and_deriv_const_mul_comp_affine hU t x s
  have h := mul_inv_cosh_le_integral_tilted_gaussianReal h1 (D := |t * s| * D) (fun z => by
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)) (k * x) (k * s)
  simp only [mul_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
    (inv_nonneg.2 (Real.cosh_pos _).le)).trans h
  simpa only [mul_assoc] using sq_div_two_add_abs_mul_le ((abs_nonneg _).trans (hD 0)) ht s k

end ProbabilityTheory

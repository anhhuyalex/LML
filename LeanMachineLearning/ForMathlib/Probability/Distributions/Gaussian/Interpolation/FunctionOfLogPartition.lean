/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Covariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Parameter
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# Gaussian interpolation for a smooth function of the free energy

Let `L(y) = log ∑ₐ exp (y a + h a)` and `W : ℝ → ℝ` be `C²`.  The functional
`F_W(y) = W (n L(y))` has
* `∂_l F_W = n W'(n L) w_l`,
* `∂_k ∂_l F_W = n² W''(n L) w_l w_k + n W'(n L) w_l (1[l = k] - w_k)`,

where `w_l = exp (y l + h l) / ∑ₐ exp (y a + h a)` are the Gibbs weights.  Together with the
generic `hasDerivAt_integral_comp_trig` this gives the derivative along the trigonometric path of
`s ↦ 𝔼 W (n L(cos s X + sin s Y))`, which is the missing second-order term in Talagrand's
Eq. (1.125) (the case `W(x) = (x - a)^k` in the proof of Theorem 1.4.11).

## Main declarations

* `ProbabilityTheory.fderiv_comp_log_sum_exp_single`,
  `ProbabilityTheory.fderiv_fderiv_comp_log_sum_exp_single`: gradient and Hessian of `F_W`.
* `ProbabilityTheory.hasDerivAt_integral_comp_log_sum_exp_trig`: the derivative along the path.
* `ProbabilityTheory.hasDerivAt_integral_comp_log_sum_exp_trig_gaussian_field`: the same with an
  independent Gaussian external field `h` inside the expectation (random external fields), and
  `hasDerivAt_integral_comp_log_sum_exp_trig_random_field` for a field `H η` given by a jointly
  Gaussian family `H` of an independent variable `η`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Real

namespace ProbabilityTheory

section Derivatives

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)

lemma differentiable_fderiv_log_sum_exp_single (l : κ) :
    Differentiable ℝ (fun y : κ → ℝ =>
      fderiv ℝ (fun y : κ → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (fun y : κ → ℝ => Real.log (∑ a, Real.exp (y a + h a)))) :=
    (contDiff_log_sum_exp (n := 2) h).fderiv_right (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable one_ne_zero

/-- **Gradient of a smooth function of the free energy:**
`∂_l W (n L(y)) = n W'(n L(y)) w_l(y)`. -/
theorem fderiv_comp_log_sum_exp_single {W : ℝ → ℝ} (hW : Differentiable ℝ W) (n : ℝ)
    (y : κ → ℝ) (l : κ) :
    fderiv ℝ (fun y : κ → ℝ => W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1) =
      deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (n * (Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a))) := by
  have h2 : HasFDerivAt (fun y : κ → ℝ => W (n * Real.log (∑ a, Real.exp (y a + h a))))
      (deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) •
        (n • fderiv ℝ (fun y : κ → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y)) y :=
    (hW (n * Real.log (∑ a, Real.exp (y a + h a)))).hasDerivAt.comp_hasFDerivAt y
      (((contDiff_log_sum_exp (n := 1) h).differentiable one_ne_zero y).hasFDerivAt.const_mul n)
  rw [h2.fderiv]
  simp [fderiv_log_sum_exp_single]

/-- **Hessian of a smooth function of the free energy:**
`∂_k ∂_l W (n L) = n² W''(n L) w_l w_k + n W'(n L) w_l (1[l = k] - w_k)`. -/
theorem fderiv_fderiv_comp_log_sum_exp_single {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W) (n : ℝ)
    (y : κ → ℝ) (l k : κ) :
    fderiv ℝ (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
        W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1)) y (Pi.single k 1) =
      n ^ 2 * deriv (deriv W) (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a)) *
        (Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)) +
      n * deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (Real.exp (y l + h l) / (∑ a, Real.exp (y a + h a)) *
          ((if l = k then 1 else 0) - Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a))) := by
  have hW1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW2 : Differentiable ℝ (deriv W) := hW.differentiable_deriv_two
  have hfun : (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
      W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1)) = fun y =>
      deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (n * fderiv ℝ (fun y : κ → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y
          (Pi.single l 1)) := by
    ext y
    rw [fderiv_comp_log_sum_exp_single h hW1, fderiv_log_sum_exp_single]
  have hA : HasFDerivAt (fun y : κ → ℝ => deriv W (n * Real.log (∑ a, Real.exp (y a + h a))))
      (deriv (deriv W) (n * Real.log (∑ a, Real.exp (y a + h a))) •
        (n • fderiv ℝ (fun y : κ → ℝ => Real.log (∑ a, Real.exp (y a + h a))) y)) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv W) y
      (hW2 (n * Real.log (∑ a, Real.exp (y a + h a)))).hasDerivAt
      (((contDiff_log_sum_exp (n := 1) h).differentiable one_ne_zero y).hasFDerivAt.const_mul n)
  have hB : HasFDerivAt (fun y : κ → ℝ => n * fderiv ℝ (fun y : κ → ℝ =>
      Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1))
      (n • fderiv ℝ (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
        Real.log (∑ a, Real.exp (y a + h a))) y (Pi.single l 1)) y) y :=
    ((differentiable_fderiv_log_sum_exp_single h l y).hasFDerivAt).const_mul n
  rw [hfun, (hA.fun_mul hB).fderiv]
  have hdd := fderiv_fderiv_log_sum_exp_single h y l k
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hdd]
  simp only [fderiv_log_sum_exp_single]
  ring

omit [DecidableEq κ] [Nonempty κ] in
/-- The scaled free energy grows at most linearly: for every `c`,
`exp (c |n L(y)|) ≤ exp (|c| |n| |L(0)|) exp (|c| |n| ∑ₐ |y a|)`. -/
lemma exp_mul_abs_mul_log_sum_exp_le (n c : ℝ) (y : κ → ℝ) :
    Real.exp (c * |n * Real.log (∑ a, Real.exp (y a + h a))|) ≤
      Real.exp (|c| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
        Real.exp (|c| * |n| * ∑ a, |y a|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_log_sum_exp_le h y
  calc c * |n * Real.log (∑ a, Real.exp (y a + h a))|
      ≤ |c| * |n * Real.log (∑ a, Real.exp (y a + h a))| :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
    _ = |c| * (|n| * |Real.log (∑ a, Real.exp (y a + h a))|) := by rw [abs_mul]
    _ ≤ |c| * (|n| * (|Real.log (∑ a, Real.exp (h a))| + ∑ a, |y a|)) := by gcongr
    _ = _ := by ring

omit [DecidableEq κ] [Nonempty κ] in
/-- A function with exponential growth, composed with the scaled free energy, has exponential
growth in `‖y‖₁`. -/
lemma abs_comp_log_sum_exp_le {f : ℝ → ℝ} {C c : ℝ} (hf : ∀ x, |f x| ≤ C * Real.exp (c * |x|))
    (n : ℝ) (y : κ → ℝ) :
    |f (n * Real.log (∑ a, Real.exp (y a + h a)))| ≤
      C * Real.exp (|c| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
        Real.exp (|c| * |n| * ∑ a, |y a|) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0)
  calc _ ≤ C * Real.exp (c * |n * Real.log (∑ a, Real.exp (y a + h a))|) := hf _
    _ ≤ C * (Real.exp (|c| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
          Real.exp (|c| * |n| * ∑ a, |y a|)) :=
        mul_le_mul_of_nonneg_left (exp_mul_abs_mul_log_sum_exp_le h n c y) hC
    _ = _ := by ring

end Derivatives

/-- Real-number core of the Hessian bound: with `0 ≤ w_l, w_k ≤ 1`, `|1[l = k] - w_k| ≤ 1`,
`|W'| ≤ M₁` and `|W''| ≤ M₂`, the entry `n² W'' w_l w_k + n W' w_l (1[l = k] - w_k)` is at most
`n² M₂ + |n| M₁` in absolute value. -/
lemma abs_hessian_term_le {n a₁ a₂ wl wk d M₁ M₂ : ℝ} (hwl : wl ∈ Set.Icc (0 : ℝ) 1)
    (hwk : wk ∈ Set.Icc (0 : ℝ) 1) (hd : |d - wk| ≤ 1) (ha₁ : |a₁| ≤ M₁) (ha₂ : |a₂| ≤ M₂) :
    |n ^ 2 * a₂ * wl * wk + n * a₁ * (wl * (d - wk))| ≤ n ^ 2 * M₂ + |n| * M₁ := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hp : wl * wk ≤ 1 := by nlinarith [hwl.1, hwl.2, hwk.1, hwk.2]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg n), abs_of_nonneg hwl.1,
      abs_of_nonneg hwk.1]
    calc n ^ 2 * |a₂| * wl * wk = n ^ 2 * |a₂| * (wl * wk) := by ring
      _ ≤ n ^ 2 * |a₂| * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ n ^ 2 * M₂ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left ha₂ (sq_nonneg n)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hwl.1]
    have hp : wl * |d - wk| ≤ 1 := by nlinarith [hwl.1, hwl.2, abs_nonneg (d - wk)]
    calc |n| * |a₁| * (wl * |d - wk|) ≤ |n| * |a₁| * 1 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ |n| * M₁ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left ha₁ (abs_nonneg n)

section Hessian

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)

/-- **Exponential bound on the Hessian entries of `F_W`.** -/
lemma abs_hessian_comp_log_sum_exp_le {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {C₁ c₁ C₂ c₂ : ℝ} (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n : ℝ) (y : κ → ℝ)
    (l k : κ) :
    |fderiv ℝ (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
        W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1)) y (Pi.single k 1)| ≤
      (n ^ 2 * (C₂ * Real.exp (|c₂| * |n| * |Real.log (∑ a, Real.exp (h a))|)) +
        |n| * (C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|))) *
        Real.exp ((|c₁| * |n| + |c₂| * |n|) * ∑ a, |y a|) := by
  have hS : 0 ≤ ∑ a, |y a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC₁ : 0 ≤ C₁ := by simpa using (abs_nonneg _).trans (hW1 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (abs_nonneg _).trans (hW2 0)
  rw [fderiv_fderiv_comp_log_sum_exp_single h hW n y l k]
  have hl := gibbsWeight_mem_Icc y h l
  have hk := gibbsWeight_mem_Icc y h k
  have hn1 : 0 ≤ |c₁| * |n| := by positivity
  have hn2 : 0 ≤ |c₂| * |n| := by positivity
  have e1 : Real.exp (|c₁| * |n| * ∑ a, |y a|) ≤
      Real.exp ((|c₁| * |n| + |c₂| * |n|) * ∑ a, |y a|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS)
  have e2 : Real.exp (|c₂| * |n| * ∑ a, |y a|) ≤
      Real.exp ((|c₁| * |n| + |c₂| * |n|) * ∑ a, |y a|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS)
  have b2 : |deriv (deriv W) (n * Real.log (∑ a, Real.exp (y a + h a)))| ≤
      C₂ * Real.exp (|c₂| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
        Real.exp ((|c₁| * |n| + |c₂| * |n|) * ∑ a, |y a|) :=
    (abs_comp_log_sum_exp_le h hW2 n y).trans
      (mul_le_mul_of_nonneg_left e2 (by positivity))
  have b1 : |deriv W (n * Real.log (∑ a, Real.exp (y a + h a)))| ≤
      C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
        Real.exp ((|c₁| * |n| + |c₂| * |n|) * ∑ a, |y a|) :=
    (abs_comp_log_sum_exp_le h hW1 n y).trans
      (mul_le_mul_of_nonneg_left e1 (by positivity))
  have hhess := abs_hessian_term_le (n := n) hl hk (abs_ite_one_sub_le_one (p := l = k) hk) b1 b2
  calc _ ≤ _ := hhess
    _ = _ := by ring

end Hessian

section Trig

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X Y : κ → Ω → ℝ}

/-- **The Hessian entry of `F_W(y) = W (n log ∑ₐ exp (y a + h a))`:**
`n² W''(n L) w_l w_k + n W'(n L) w_l (1[l = k] - w_k)` with the Gibbs weights `w`.  It is a
definition because it is the integrand of Eq. (1.125) and is used in the statements of the
derivative, of its integrability and of the smart-path profile. -/
noncomputable def freeEnergyCompHessian (W : ℝ → ℝ) (n : ℝ) (h y : κ → ℝ) (l k : κ) : ℝ :=
  n ^ 2 * deriv (deriv W) (n * Real.log (∑ a, Real.exp (y a + h a))) *
      (Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a)) *
      (Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)) +
    n * deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) *
      (Real.exp (y l + h l) / (∑ a, Real.exp (y a + h a)) *
        ((if l = k then 1 else 0) - Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)))

omit [Nonempty κ] in
/-- The defining formula of `freeEnergyCompHessian`, for rewriting. -/
theorem freeEnergyCompHessian_def (W : ℝ → ℝ) (n : ℝ) (h y : κ → ℝ) (l k : κ) :
    freeEnergyCompHessian W n h y l k =
      n ^ 2 * deriv (deriv W) (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a)) *
        (Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)) +
      n * deriv W (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (Real.exp (y l + h l) / (∑ a, Real.exp (y a + h a)) *
          ((if l = k then 1 else 0) - Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a))) := rfl

/-- The Hessian entries of `F_W` along the path are integrable (exponential growth against a
Gaussian). -/
theorem integrable_freeEnergyCompHessian
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P) {W : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) {C₁ c₁ C₂ c₂ : ℝ} (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n : ℝ) (h : κ → ℝ) (t : ℝ)
    (l k : κ) :
    Integrable (fun ω => freeEnergyCompHessian W n h
      (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) l k) P := by
  have hF : ContDiff ℝ 2 (fun y : κ → ℝ => W (n * Real.log (∑ a, Real.exp (y a + h a)))) :=
    hW.comp (contDiff_const.mul (contDiff_log_sum_exp h))
  have hG : Continuous (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
      W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1)) y (Pi.single k 1)) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fun y : κ → ℝ =>
        W (n * Real.log (∑ a, Real.exp (y a + h a))))) := hF.fderiv_right (by norm_num)
    have h2 : ContDiff ℝ 1 (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
        W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1)) :=
      h1.clm_apply contDiff_const
    exact (h2.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hC₁ : 0 ≤ C₁ := by simpa using (abs_nonneg _).trans (hW1 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (abs_nonneg _).trans (hW2 0)
  have hD : 0 ≤ n ^ 2 * (C₂ * Real.exp (|c₂| * |n| * |Real.log (∑ a, Real.exp (h a))|)) +
      |n| * (C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|)) := by positivity
  have hcc : 0 ≤ |c₁| * |n| + |c₂| * |n| := by positivity
  refine integrable_comp_of_exp_growth (X := Sum.elim X Y) hXY
    (F := fun v : κ ⊕ κ → ℝ => freeEnergyCompHessian W n h
      (fun m => Real.cos t * v (Sum.inl m) + Real.sin t * v (Sum.inr m)) l k)
    ?_ (C := n ^ 2 * (C₂ * Real.exp (|c₂| * |n| * |Real.log (∑ a, Real.exp (h a))|)) +
      |n| * (C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|)))
    (c := |c₁| * |n| + |c₂| * |n|) fun v => ?_
  · have : (fun v : κ ⊕ κ → ℝ => freeEnergyCompHessian W n h
        (fun m => Real.cos t * v (Sum.inl m) + Real.sin t * v (Sum.inr m)) l k) =
        fun v => fderiv ℝ (fun y : κ → ℝ => fderiv ℝ (fun y : κ → ℝ =>
          W (n * Real.log (∑ a, Real.exp (y a + h a)))) y (Pi.single l 1))
          (fun m => Real.cos t * v (Sum.inl m) + Real.sin t * v (Sum.inr m)) (Pi.single k 1) :=
      funext fun v => (fderiv_fderiv_comp_log_sum_exp_single h hW n _ l k).symm
    rw [this]
    exact (hG.comp (by fun_prop)).measurable
  · have key := abs_hessian_comp_log_sum_exp_le h hW hW1 hW2 n
      (fun m => Real.cos t * v (Sum.inl m) + Real.sin t * v (Sum.inr m)) l k
    rw [fderiv_fderiv_comp_log_sum_exp_single h hW n _ l k] at key
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (sum_abs_cos_mul_add_sin_mul_le t v) hcc)) hD

omit [DecidableEq κ] in
/-- **Integrability of `W (n log ∑ₐ exp (Z_s(a) + h a))` along the trigonometric path**
`Z_s = cos s X + sin s Y`, for a continuous `W` of exponential growth. -/
theorem integrable_comp_log_sum_exp_trig
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P) {W : ℝ → ℝ}
    (hW : Continuous W) {C₀ c₀ : ℝ} (hW0 : ∀ x, |W x| ≤ C₀ * Real.exp (c₀ * |x|))
    (n : ℝ) (h : κ → ℝ) (s : ℝ) :
    Integrable (fun ω => W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω +
      Real.sin s * Y a ω + h a)))) P := by
  have hcont : Continuous (fun v : κ ⊕ κ → ℝ => W (n * Real.log (∑ a, Real.exp (
      Real.cos s * v (Sum.inl a) + Real.sin s * v (Sum.inr a) + h a)))) :=
    hW.comp (continuous_const.mul
      ((contDiff_log_sum_exp (n := 0) h).continuous.comp (by fun_prop)))
  exact integrable_comp_of_exp_growth (X := Sum.elim X Y) hXY
    (F := fun v : κ ⊕ κ → ℝ => W (n * Real.log (∑ a, Real.exp (
      Real.cos s * v (Sum.inl a) + Real.sin s * v (Sum.inr a) + h a))))
    hcont.measurable (C := C₀ * Real.exp (|c₀| * |n| * |Real.log (∑ a, Real.exp (h a))|))
    (c := |c₀| * |n|) fun v => (abs_comp_log_sum_exp_le h hW0 n _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (sum_abs_cos_mul_add_sin_mul_le s v) (by positivity)))
        (mul_nonneg (by simpa using (abs_nonneg _).trans (hW0 0)) (Real.exp_pos _).le))


/-- **Derivative of `𝔼 W (n log ∑ₐ exp (Z_s(a) + h a))` along the trigonometric path
`Z_s = cos s X + sin s Y`** (the second-order term of Talagrand's Eq. (1.125)).  Let `W` be `C²`
with `W`, `W'`, `W''` of exponential growth and let `w_l = exp (Z_t l + h l) / ∑ₐ exp (Z_t a + h a)`
be the Gibbs weights.  Then the derivative at `t` is
`sin t cos t ∑_{l,k} (𝔼 Y_l Y_k - 𝔼 X_l X_k) 𝔼 H_{lk}` where `H_{lk}` is
`freeEnergyCompHessian`, `n² W''(n L) w_l w_k + n W'(n L) w_l (1[l = k] - w_k)`
with `L = log ∑ₐ exp (Z_t a + h a)`. -/
theorem hasDerivAt_integral_comp_log_sum_exp_trig
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {C₀ c₀ C₁ c₁ C₂ c₂ : ℝ} (hW0 : ∀ x, |W x| ≤ C₀ * Real.exp (c₀ * |x|))
    (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n : ℝ) (h : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + h a))) ∂P)
      (Real.sin t * Real.cos t * ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, freeEnergyCompHessian W n h (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) l k
          ∂P) t := by
  have hW1d : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hF : ContDiff ℝ 2 (fun y : κ → ℝ => W (n * Real.log (∑ a, Real.exp (y a + h a)))) :=
    hW.comp (contDiff_const.mul (contDiff_log_sum_exp h))
  have hC₁ : 0 ≤ C₁ := by simpa using (abs_nonneg _).trans (hW1 0)
  have key := hasDerivAt_integral_comp_trig hXY hX hY h0 hF
    (C₀ := C₀ * Real.exp (|c₀| * |n| * |Real.log (∑ a, Real.exp (h a))|))
    (c₀ := |c₀| * |n|) (fun y => abs_comp_log_sum_exp_le h hW0 n y)
    (D := fun _ => C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|) * |n|)
    (c₁ := |c₁| * |n|) (fun l y => by
      rw [fderiv_comp_log_sum_exp_single h hW1d, abs_mul, abs_mul]
      have hw := gibbsWeight_mem_Icc y h l
      calc |deriv W (n * Real.log (∑ a, Real.exp (y a + h a)))| *
            (|n| * |Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a)|)
          ≤ (C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|) *
              Real.exp (|c₁| * |n| * ∑ a, |y a|)) * (|n| * 1) := by
            refine mul_le_mul (abs_comp_log_sum_exp_le h hW1 n y)
              (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
              (by positivity)
            rw [abs_of_nonneg hw.1]; exact hw.2
        _ = _ := by ring)
    (D2 := fun _ _ => n ^ 2 * (C₂ * Real.exp (|c₂| * |n| * |Real.log (∑ a, Real.exp (h a))|)) +
      |n| * (C₁ * Real.exp (|c₁| * |n| * |Real.log (∑ a, Real.exp (h a))|)))
    (c₂ := |c₁| * |n| + |c₂| * |n|)
    (fun k l y => abs_hessian_comp_log_sum_exp_le h hW hW1 hW2 n y l k) t
  refine key.congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact fderiv_fderiv_comp_log_sum_exp_single h hW n _ l k

/-- **Eq. (1.125), pathwise form:** the derivative of `s ↦ 𝔼 W (n L_s)` at `t` is
`sin t cos t · 𝔼 ∑_{l,k} (𝔼 Y_l Y_k - 𝔼 X_l X_k) F_W''_{lk}(Z_t)`, with the expectation outside
the double sum. -/
theorem hasDerivAt_integral_comp_log_sum_exp_trig_integral
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {C₀ c₀ C₁ c₁ C₂ c₂ : ℝ} (hW0 : ∀ x, |W x| ≤ C₀ * Real.exp (c₀ * |x|))
    (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n : ℝ) (h : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + h a))) ∂P)
      (Real.sin t * Real.cos t * ∫ ω, ∑ l, ∑ k, ((∫ ω', Y l ω' * Y k ω' ∂P) -
        ∫ ω', X l ω' * X k ω' ∂P) * freeEnergyCompHessian W n h
          (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) l k ∂P) t := by
  refine (hasDerivAt_integral_comp_log_sum_exp_trig hXY hX hY h0 hW hW0 hW1 hW2 n h
    t).congr_deriv ?_
  congr 1
  have hint := integrable_freeEnergyCompHessian hXY hW hW1 hW2 n h t
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => (hint l k).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint l k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

end Trig

section GaussianField

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `freeEnergyCompHessian` depends on the field `h` and the configuration `y` only through
`y + h`. -/
theorem freeEnergyCompHessian_congr (W : ℝ → ℝ) (n : ℝ) {h y h' y' : κ → ℝ}
    (hy : ∀ a, y a + h a = y' a + h' a) (l k : κ) :
    freeEnergyCompHessian W n h y l k = freeEnergyCompHessian W n h' y' l k := by
  simp only [freeEnergyCompHessian_def, hy]

/-- `freeEnergyCompHessian` is jointly measurable in the field and the configuration. -/
theorem measurable_freeEnergyCompHessian (W : ℝ → ℝ) (n : ℝ) (l k : κ) :
    Measurable fun p : (κ → ℝ) × (κ → ℝ) => freeEnergyCompHessian W n p.1 p.2 l k := by
  have h1 : Measurable (deriv W) := measurable_deriv W
  have h2 : Measurable (deriv (deriv W)) := measurable_deriv _
  simp only [freeEnergyCompHessian_def]
  fun_prop

omit [DecidableEq κ] in
/-- The centered version of a Gaussian measure on `κ → ℝ`: the coordinates are jointly Gaussian and
have mean zero. -/
private theorem hasGaussianLaw_eval_map_sub_integral (ρ : Measure (κ → ℝ)) [IsGaussian ρ] :
    HasGaussianLaw (fun (h : κ → ℝ) (l : κ) => h l) (ρ.map (· - ρ[id])) ∧
      ∀ l, ∫ h, h l ∂ρ.map (· - ρ[id]) = 0 := by
  have hρ₀ : HasGaussianLaw (fun (h : κ → ℝ) (l : κ) => h l) (ρ.map (· - ρ[id])) :=
    IsGaussian.hasGaussianLaw_id
  refine ⟨hρ₀, fun l => ?_⟩
  have := hρ₀.isProbabilityMeasure
  rw [← eval_integral (fun l => (hρ₀.eval l).integrable) l]
  exact congrFun (IsGaussian.integral_id_map_sub_integral_id ρ) l

omit [DecidableEq κ] in
/-- The field `ρ[id] + cos s • ξ + sin s • ξ'` built from two independent copies of the centered
version of `ρ` has law `ρ` and is independent of the disorder `ω`. -/
private theorem measurePreserving_rotated_field {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure (κ → ℝ)) [IsGaussian ρ] (s : ℝ) :
    MeasurePreserving (fun ω : Ω × ((κ → ℝ) × (κ → ℝ)) =>
        (ρ[id] + Real.cos s • ω.2.1 + Real.sin s • ω.2.2, ω.1))
      (P.prod ((ρ.map (· - ρ[id])).prod (ρ.map (· - ρ[id])))) (ρ.prod P) :=
  ((⟨by fun_prop, IsGaussian.map_add_cos_smul_add_sin_smul ρ s⟩ : MeasurePreserving
    (fun p : (κ → ℝ) × (κ → ℝ) => ρ[id] + Real.cos s • p.1 + Real.sin s • p.2)
    ((ρ.map (· - ρ[id])).prod (ρ.map (· - ρ[id]))) ρ).prod (MeasurePreserving.id P)).comp
      Measure.measurePreserving_swap

/-- `freeEnergyCompHessian` along the trigonometric path is jointly measurable in the external
field and the disorder. -/
private theorem measurable_freeEnergyCompHessian_trig {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : κ → Ω → ℝ} (hXm : ∀ l, Measurable (X l)) (hYm : ∀ l, Measurable (Y l)) (W : ℝ → ℝ)
    (n t : ℝ) (l k : κ) :
    Measurable fun ω : (κ → ℝ) × Ω => freeEnergyCompHessian W n ω.1
      (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k :=
  (measurable_freeEnergyCompHessian (κ := κ) W n l k).comp (f := fun ω : (κ → ℝ) × Ω =>
    (ω.1, fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2)) (by fun_prop)

/-- **Derivative of `𝔼 W (n log Z_s)` along the trigonometric path with a Gaussian external
field.**  For a jointly Gaussian, centered, uncorrelated pair of fields `(X, Y)` under `P` and an
independent external field `h` with Gaussian law `ρ` on `κ → ℝ`, the energy is
`cos s · X a + sin s · Y a + h a`.  The derivative has the same form as for a deterministic field
(`hasDerivAt_integral_comp_log_sum_exp_trig_integral`), with the field `h` inside the expectation:
`h` does not contribute to the covariance term.  Proof: write `h = m + cos s • ξ + sin s • ξ'`
with `ξ, ξ'` independent centered copies (`IsGaussian.map_add_cos_smul_add_sin_smul`), and move
`ξ` into `X` and `ξ'` into `Y`. -/
theorem hasDerivAt_integral_comp_log_sum_exp_trig_gaussian_field {Ω : Type*} [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) (hXm : ∀ l, Measurable (X l))
    (hYm : ∀ l, Measurable (Y l)) (ρ : Measure (κ → ℝ)) [IsGaussian ρ]
    {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {C₀ c₀ C₁ c₁ C₂ c₂ : ℝ} (hW0 : ∀ x, |W x| ≤ C₀ * Real.exp (c₀ * |x|))
    (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n t : ℝ) :
    HasDerivAt (fun s => ∫ ω : (κ → ℝ) × Ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
        Real.sin s * Y a ω.2 + ω.1 a))) ∂(ρ.prod P))
      (Real.sin t * Real.cos t * ∫ ω : (κ → ℝ) × Ω, ∑ l, ∑ k,
        ((∫ ω', Y l ω' * Y k ω' ∂P) - ∫ ω', X l ω' * X k ω' ∂P) *
          freeEnergyCompHessian W n ω.1 (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k
        ∂(ρ.prod P)) t ∧
    (∀ l k, Integrable (fun ω : (κ → ℝ) × Ω => freeEnergyCompHessian W n ω.1
      (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k) (ρ.prod P)) ∧
    Integrable (fun ω : (κ → ℝ) × Ω => W (n * Real.log (∑ a, Real.exp (Real.cos t * X a ω.2 +
        Real.sin t * Y a ω.2 + ω.1 a)))) (ρ.prod P) := by
  have hP := hXY.isProbabilityMeasure
  set ρ₀ := ρ.map (· - ρ[id])
  obtain ⟨hρ₀, hc⟩ := hasGaussianLaw_eval_map_sub_integral ρ
  obtain ⟨hUV, hU0, hV0, hUV0, hUU⟩ := hρ₀.trig_data_prod_self hc
  obtain ⟨hXY', hX'0, hY'0, h0', hcov⟩ := hXY.trig_data_add_prod hX hY h0 hUV hU0 hV0 hUV0 hUU
  set R : ℝ → Ω × ((κ → ℝ) × (κ → ℝ)) → (κ → ℝ) × Ω :=
    fun s ω => (ρ[id] + Real.cos s • ω.2.1 + Real.sin s • ω.2.2, ω.1)
  have hR : ∀ s, MeasurePreserving (R s) (P.prod (ρ₀.prod ρ₀)) (ρ.prod P) :=
    measurePreserving_rotated_field P ρ
  have htr : ∀ s (g : (κ → ℝ) × Ω → ℝ), AEStronglyMeasurable g (ρ.prod P) →
      ∫ ω, g (R s ω) ∂(P.prod (ρ₀.prod ρ₀)) = ∫ ω, g ω ∂(ρ.prod P) := fun s g hg => by
    rw [← (hR s).map_eq] at hg ⊢
    exact (integral_map (hR s).aemeasurable hg).symm
  have he : ∀ s ω a, Real.cos s * (X a ω.1 + ω.2.1 a) + Real.sin s * (Y a ω.1 + ω.2.2 a) +
      ρ[id] a = Real.cos s * X a (R s ω).2 + Real.sin s * Y a (R s ω).2 + (R s ω).1 a :=
    fun s ω a => by
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmW : ∀ s, Measurable fun ω : (κ → ℝ) × Ω => W (n * Real.log (∑ a, Real.exp
      (Real.cos s * X a ω.2 + Real.sin s * Y a ω.2 + ω.1 a))) := fun s => by
    have := fun a => hXm a
    have := fun a => hYm a
    exact hW.continuous.measurable.comp (by fun_prop)
  have hmH := measurable_freeEnergyCompHessian_trig hXm hYm W n t
  have hHR : ∀ ω l k, freeEnergyCompHessian W n ρ[id]
      (fun a => Real.cos t * (X a ω.1 + ω.2.1 a) + Real.sin t * (Y a ω.1 + ω.2.2 a)) l k =
      freeEnergyCompHessian W n (R t ω).1
        (fun a => Real.cos t * X a (R t ω).2 + Real.sin t * Y a (R t ω).2) l k :=
    fun ω l k => freeEnergyCompHessian_congr W n (fun a => he t ω a) l k
  refine ⟨?_, fun l k => ?_, ?_⟩
  · have hder := hasDerivAt_integral_comp_log_sum_exp_trig_integral hXY' hX'0 hY'0 h0' hW hW0 hW1
      hW2 n ρ[id] t
    have hψ : ∀ s, ∫ ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * (X a ω.1 + ω.2.1 a) +
        Real.sin s * (Y a ω.1 + ω.2.2 a) + ρ[id] a))) ∂(P.prod (ρ₀.prod ρ₀)) =
        ∫ ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
          Real.sin s * Y a ω.2 + ω.1 a))) ∂(ρ.prod P) := fun s => by
      simp only [he]
      exact htr s _ (hmW s).aestronglyMeasurable
    rw [show (fun s => ∫ ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
        Real.sin s * Y a ω.2 + ω.1 a))) ∂(ρ.prod P)) = _ from funext fun s => (hψ s).symm]
    refine hder.congr_deriv ?_
    simp only [hcov, hHR]
    rw [htr t _ (Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun k _ =>
      (hmH l k).const_mul _).aestronglyMeasurable]
  · have h := integrable_freeEnergyCompHessian hXY' hW hW1 hW2 n ρ[id] t l k
    simp only [hHR] at h
    exact ((hR t).integrable_comp (hmH l k).aestronglyMeasurable).1 h
  · have h := integrable_comp_log_sum_exp_trig hXY' hW.continuous hW0 n ρ[id] t
    simp only [he] at h
    exact ((hR t).integrable_comp (hmW t).aestronglyMeasurable).1 h

/-- **Derivative of `𝔼 W (n log Z_s)` along the trigonometric path with a random external
field.**  The external field is `H η` for a jointly Gaussian family `H` of a variable `η`
independent of `(X, Y)`; this is `hasDerivAt_integral_comp_log_sum_exp_trig_gaussian_field` for
the law of `H`. -/
theorem hasDerivAt_integral_comp_log_sum_exp_trig_random_field {Ω E : Type*} [Nonempty κ]
    {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω} {X Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) (hXm : ∀ l, Measurable (X l))
    (hYm : ∀ l, Measurable (Y l)) {Q : Measure E} {H : E → κ → ℝ} (hH : HasGaussianLaw H Q)
    (hHm : Measurable H) {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    {C₀ c₀ C₁ c₁ C₂ c₂ : ℝ} (hW0 : ∀ x, |W x| ≤ C₀ * Real.exp (c₀ * |x|))
    (hW1 : ∀ x, |deriv W x| ≤ C₁ * Real.exp (c₁ * |x|))
    (hW2 : ∀ x, |deriv (deriv W) x| ≤ C₂ * Real.exp (c₂ * |x|)) (n t : ℝ) :
    HasDerivAt (fun s => ∫ ω : E × Ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
        Real.sin s * Y a ω.2 + H ω.1 a))) ∂(Q.prod P))
      (Real.sin t * Real.cos t * ∫ ω : E × Ω, ∑ l, ∑ k,
        ((∫ ω', Y l ω' * Y k ω' ∂P) - ∫ ω', X l ω' * X k ω' ∂P) *
          freeEnergyCompHessian W n (H ω.1)
            (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k ∂(Q.prod P)) t ∧
    (∀ l k, Integrable (fun ω : E × Ω => freeEnergyCompHessian W n (H ω.1)
      (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k) (Q.prod P)) ∧
    Integrable (fun ω : E × Ω => W (n * Real.log (∑ a, Real.exp (Real.cos t * X a ω.2 +
        Real.sin t * Y a ω.2 + H ω.1 a)))) (Q.prod P) := by
  have := hH.isProbabilityMeasure
  have := hXY.isProbabilityMeasure
  have : IsGaussian (Q.map H) := hH.isGaussian_map
  obtain ⟨hd, hi, hw⟩ := hasDerivAt_integral_comp_log_sum_exp_trig_gaussian_field hXY hX hY h0
    hXm hYm (Q.map H) hW hW0 hW1 hW2 n t
  have hT : MeasurePreserving (fun ω : E × Ω => (H ω.1, ω.2)) (Q.prod P) ((Q.map H).prod P) :=
    (hHm.measurePreserving Q).prod (MeasurePreserving.id P)
  have htr : ∀ g : (κ → ℝ) × Ω → ℝ, AEStronglyMeasurable g ((Q.map H).prod P) →
      ∫ ω, g (H ω.1, ω.2) ∂(Q.prod P) = ∫ ω, g ω ∂((Q.map H).prod P) := fun g hg => by
    rw [← hT.map_eq] at hg ⊢
    exact (integral_map hT.aemeasurable hg).symm
  have := fun a => hXm a
  have := fun a => hYm a
  have hmW : ∀ s, Measurable fun ω : (κ → ℝ) × Ω => W (n * Real.log (∑ a, Real.exp
      (Real.cos s * X a ω.2 + Real.sin s * Y a ω.2 + ω.1 a))) := fun s =>
    hW.continuous.measurable.comp (by fun_prop)
  have hmH : ∀ l k, Measurable fun ω : (κ → ℝ) × Ω => freeEnergyCompHessian W n ω.1
      (fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) l k := fun l k => by
    have hp : Measurable fun ω : (κ → ℝ) × Ω =>
        (ω.1, fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2) := by
      fun_prop
    exact (measurable_freeEnergyCompHessian (κ := κ) W n l k).comp (f := fun ω : (κ → ℝ) × Ω =>
      (ω.1, fun a => Real.cos t * X a ω.2 + Real.sin t * Y a ω.2)) hp
  refine ⟨?_, fun l k => (hT.integrable_comp (hmH l k).aestronglyMeasurable).2 (hi l k),
    (hT.integrable_comp (hmW t).aestronglyMeasurable).2 hw⟩
  rw [show (fun s => ∫ ω : E × Ω, W (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω.2 +
      Real.sin s * Y a ω.2 + H ω.1 a))) ∂(Q.prod P)) = _ from
    funext fun s => htr _ (hmW s).aestronglyMeasurable,
    htr _ (Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun k _ =>
      (hmH l k).const_mul _).aestronglyMeasurable]
  exact hd

end GaussianField

end ProbabilityTheory

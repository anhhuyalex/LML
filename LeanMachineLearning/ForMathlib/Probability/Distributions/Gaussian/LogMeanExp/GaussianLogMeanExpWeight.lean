/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpTangent
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import Mathlib.Probability.Moments.Tilted

/-!
# The log-mean-exponential of a Lipschitz function of a Gaussian variable, in the weight

For a function `A` with the Lipschitz constant `K` and a standard Gaussian variable `Z`, the
log-mean-exponential `t⁻¹ log 𝔼 exp (t A(x + s Z))` is a Lipschitz function of the weight `t ≥ 0`,
with the constant `K² s² / 2`. The derivative in `t` is `t⁻²` times the relative entropy of the
tilted measure, and the logarithmic Sobolev inequality bounds this entropy by `t² s² K² / 2`.

## Main results

* `LipschitzWith.abs_logMeanExp_sub_weight_le`: the Lipschitz bound in the weight.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {A : ℝ → ℝ}

/-- The Lipschitz bound for a continuously differentiable function. -/
private theorem logMeanExp_sub_weight_le_of_contDiff (hA : ContDiff ℝ 1 A) {D : ℝ}
    (hD : ∀ x, |deriv A x| ≤ D) (s x : ℝ) {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') :
    logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) t' -
      logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) t ≤ D ^ 2 * s ^ 2 / 2 * (t' - t) := by
  have hLip := (hA.differentiable one_ne_zero).lipschitzWith_of_abs_deriv_le hD
  have huniv : integrableExpSet (fun y => A (x + s * y)) (gaussianReal 0 1) = univ :=
    eq_univ_of_forall fun t => hLip.integrable_exp_mul_gaussianReal t x s
  have hcont := continuousOn_logMeanExp (μ := gaussianReal 0 1) fun y => A (x + s * y)
  rw [huniv, interior_univ, continuousOn_univ] at hcont
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1))
      (u⁻¹ * (∫ y, A (x + s * y) ∂(gaussianReal 0 1).tilted (fun y => u * A (x + s * y)) -
        logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) u)) u := by
    have h1 : HasDerivAt (cgf (fun y => A (x + s * y)) (gaussianReal 0 1))
        (∫ y, A (x + s * y) ∂(gaussianReal 0 1).tilted fun y => u * A (x + s * y)) u := by
      have hu' : u ∈ interior (integrableExpSet (fun y => A (x + s * y)) (gaussianReal 0 1)) := by
        simp [huniv]
      rw [integral_tilted_mul_self hu']
      exact (analyticAt_cgf hu').differentiableAt.hasDerivAt
    refine (((hasDerivAt_inv hu.ne').mul h1).congr_deriv ?_).congr_of_eventuallyEq
      ((eventually_ne_nhds hu.ne').mono fun v hv => ?_)
    · rw [logMeanExp_of_ne_zero hu.ne', cgf, mgf]
      field_simp
      ring
    · rw [logMeanExp_of_ne_zero hv]
      rfl
  have hanti : AntitoneOn (fun u => logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) u -
      D ^ 2 * s ^ 2 / 2 * u) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (by fun_prop)
      (fun u hu => (((hd u (by simpa using hu)).sub
        ((hasDerivAt_id u).const_mul _)).hasDerivWithinAt)) fun u hu => ?_
    have hu : 0 < u := by simpa using hu
    have h1 := (mul_integral_tilted_sub_logMeanExp_mem_Icc hA hD u s x).2
    have := isProbabilityMeasure_tilted (hLip.integrable_exp_mul_gaussianReal
      (m := 0) (v := 1) u x s)
    have h2 : ∫ y, deriv A (x + s * y) ^ 2 ∂(gaussianReal 0 1).tilted
        (fun y => u * A (x + s * y)) ≤ D ^ 2 :=
      (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const (D ^ 2))
        (ae_of_all _ fun y => sq_le_sq' (abs_le.1 (hD _)).1 (abs_le.1 (hD _)).2)).trans_eq (by simp)
    have h3 : 0 ≤ u ^ 2 * s ^ 2 / 2 := by positivity
    rw [mul_one, sub_nonpos, inv_mul_le_iff₀ hu]
    refine le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_left h2 h3).trans_eq ?_)) hu
    ring
  linarith [hanti (mem_Ici.2 ht) (mem_Ici.2 (ht.trans h)) h]

/-- **The log-mean-exponential of a Lipschitz function of a Gaussian variable is Lipschitz in the
weight:** if `A` has the Lipschitz constant `K` and `s` is the standard deviation, then
`|T_t A(x) - T_t' A(x)| ≤ K² s² / 2 * |t - t'|` for all weights `t, t' ≥ 0`. -/
theorem _root_.LipschitzWith.abs_logMeanExp_sub_weight_le {K : ℝ≥0} (hA : LipschitzWith K A)
    (s x : ℝ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) t -
      logMeanExp (fun y => A (x + s * y)) (gaussianReal 0 1) t'| ≤
        K ^ 2 * s ^ 2 / 2 * |t - t'| := by
  wlog h : t' ≤ t generalizing t t'
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this ht' ht (le_of_not_ge h)
  have hi {B : ℝ → ℝ} (hB : LipschitzWith K B) (u : ℝ) :
      Integrable (fun y => Real.exp (u * B (x + s * y))) (gaussianReal 0 1) :=
    hB.integrable_exp_mul_gaussianReal u x s
  have h0 {B : ℝ → ℝ} (hB : LipschitzWith K B) :
      Integrable (fun y => B (x + s * y)) (gaussianReal 0 1) :=
    hB.integrable_comp_add_mul_gaussianReal x s
  have hm := monotoneOn_logMeanExp (h0 hA) (hi hA t') (hi hA t) h
  rw [abs_of_nonneg (sub_nonneg.2 hm), abs_of_nonneg (sub_nonneg.2 h)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, hgK, hgA, -⟩ := hA.exists_contDiff_abs_sub_le (half_pos hε)
  have h1 := logMeanExp_sub_weight_le_of_contDiff (hg.of_le (by simp))
    (fun x => norm_deriv_le_of_lipschitz hgK) s x ht' h
  have h2 (u : ℝ) := abs_le.1 (abs_logMeanExp_sub_le (t := u) (fun _ => h0 hgK) (hi hgK u)
    (fun _ => h0 hA) (hi hA u) (ae_of_all _ fun y => hgA (x + s * y)))
  linarith [(h2 t).1, (h2 t').2]

end ProbabilityTheory

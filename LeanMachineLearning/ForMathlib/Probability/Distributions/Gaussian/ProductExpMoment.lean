/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# A product of three Gaussians has no exponential moment

The product `w₁ w₂ w₃` of independent standard Gaussians has all polynomial moments, but
`E exp (t w₁ w₂ w₃) = ∞` for every `t ≠ 0`. This is the output of a deep linear network of depth
three and width one, so the moment generating function of such a network does not exist.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

/-- **A product of three independent standard Gaussians has no exponential moment** of any nonzero
order. -/
theorem not_integrable_exp_mul_mul_mul_gaussianReal {t : ℝ} (ht : t ≠ 0) :
    ¬ Integrable (fun p : ℝ × ℝ × ℝ => exp (t * (p.1 * p.2.1 * p.2.2)))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  intro h
  have h2 : Integrable (fun q : ℝ × ℝ => exp ((t * (q.1 * q.2)) ^ 2 / 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine h.integral_norm_prod_right.congr (.of_forall fun q => ?_)
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * (q.1 * q.2))
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hm
    simp only
    rw [← hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [norm_of_nonneg (exp_pos _).le]
    ring_nf
  have h3 : ∀ᵐ y ∂gaussianReal 0 1, |t * y| < 1 := by
    filter_upwards [h2.prod_right_ae] with y hy
    have hmem : (1 : ℝ) ∈ integrableExpSet (fun z => (t * y) ^ 2 / 2 * z ^ 2)
        (gaussianReal 0 1) := by
      refine hy.congr (.of_forall fun z => ?_)
      simp only
      ring_nf
    rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff] at hmem
    exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  have h4 : ∀ᵐ y ∂(volume : Measure ℝ), y < |t|⁻¹ := by
    filter_upwards [(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h3] with y hy
    rw [abs_mul] at hy
    refine (le_abs_self y).trans_lt ?_
    rwa [inv_eq_one_div, lt_div_iff₀' (abs_pos.2 ht)]
  have h5 : volume (Set.Ici |t|⁻¹) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h4)
    exact not_lt.2 hy
  simp at h5

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# Integrability of Gaussian log-partition functions

The log-partition function `log ∑ₓ exp (a x ⬝ g + d x)` of an affine family of a standard
Gaussian vector `g`, or of two independent Gaussian blocks, is integrable.

## Main declarations

* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian`
* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian_prod`
* `ProbabilityTheory.integral_log_sum_exp_le_of_integral_sq_le`:
  `𝔼 log ∑ₐ exp (H a) ≤ log |A| + v / 2`
  for centered Gaussian variables `H a` of variance at most `v`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory

variable {α : Type*} [Fintype α]

/-- A finite log-partition function of an affine finite Gaussian family is integrable.
The deterministic offsets are arbitrary, so this is reusable for external fields as well as
for Gaussian Hamiltonians. -/
theorem integrable_log_sum_exp_linear_gaussian {κ : Type*} [Fintype κ]
    (a : α → κ → ℝ) (d : α → ℝ) :
    Integrable (fun g : κ → ℝ =>
      Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x)))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hi : ∀ x, Integrable (fun g : κ → ℝ => a x ⬝ᵥ g + d x)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    intro x
    refine (((ProbabilityTheory.hasGaussianLaw_dotProduct_family a).eval x).integrable.add
      (integrable_const (d x))).congr ?_
    exact ae_of_all _ fun g => by simp only [Pi.add_apply]
  exact integrable_log_sum_exp hi

/-- A finite log-partition function of an affine family of two independent Gaussian blocks is
integrable.  This is the product-space counterpart of `integrable_log_sum_exp`; it keeps the
configuration type and both coefficient arrays arbitrary. -/
theorem integrable_log_sum_exp_linear_gaussian_prod {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (a : α → κ₁ → ℝ) (b : α → κ₂ → ℝ) (d : α → ℝ) :
    Integrable (fun q : (κ₁ → ℝ) × (κ₂ → ℝ) =>
      Real.log (∑ x, Real.exp (a x ⬝ᵥ q.1 + b x ⬝ᵥ q.2 + d x)))
      ((Measure.pi fun _ : κ₁ => gaussianReal 0 1).prod
        (Measure.pi fun _ : κ₂ => gaussianReal 0 1)) := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : κ₁ ⊕ κ₂ => ℝ) (fun _ => gaussianReal 0 1)
  have h := integrable_log_sum_exp_linear_gaussian
    (fun x => Sum.elim (a x) (b x)) d
  refine (hmp.integrable_comp_of_integrable h).congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  congr 3
  funext x
  congr 2
  exact sumElim_dotProduct_sumElim (a x) q.1 (b x) q.2

/-- **The annealed bound for a Gaussian partition function.** For centered Gaussian variables `H a`,
`a ∈ A`, of variance at most `v`, `𝔼 log ∑ₐ exp (H a) ≤ log |A| + v / 2`. The variables need not be
jointly Gaussian. -/
theorem integral_log_sum_exp_le_of_integral_sq_le {A Ω : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] {μ : Measure Ω} {H : A → Ω → ℝ} {v : ℝ}
    (hG : ∀ a, HasGaussianLaw (H a) μ) (h0 : ∀ a, ∫ ω, H a ω ∂μ = 0)
    (hv : ∀ a, ∫ ω, H a ω ^ 2 ∂μ ≤ v) :
    ∫ ω, Real.log (∑ a, Real.exp (H a ω)) ∂μ ≤ Real.log (Fintype.card A) + v / 2 := by
  have : IsProbabilityMeasure μ := (hG (Classical.arbitrary A)).isProbabilityMeasure
  have hexp : ∀ a, Integrable (fun ω => Real.exp (H a ω)) μ := fun a => by
    simpa using integrable_exp_mul_of_hasGaussianLaw (hG a) 1
  have hb : ∀ a, ∫ ω, Real.exp (H a ω) ∂μ ≤ Real.exp (v / 2) := fun a => by
    have h := integral_exp_mul_of_hasGaussianLaw (hG a) 1
    rw [variance_of_integral_eq_zero (hG a).aemeasurable (h0 a), h0 a] at h
    simp only [one_mul] at h
    rw [h]
    exact Real.exp_le_exp.2 (by linarith [hv a])
  refine (integral_log_le_log_of_integral_le (K := Fintype.card A * Real.exp (v / 2))
    (ae_of_all _ fun ω => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    (integrable_finsetSum _ fun a _ => hexp a)
    (integrable_log_sum_exp fun a => (hG a).integrable) ?_).trans_eq ?_
  · rw [integral_finsetSum _ fun a _ => hexp a]
    simpa using Finset.sum_le_card_nsmul univ _ _ fun a _ => hb a
  · rw [Real.log_mul (by simp) (Real.exp_pos _).ne', Real.log_exp]

end ProbabilityTheory

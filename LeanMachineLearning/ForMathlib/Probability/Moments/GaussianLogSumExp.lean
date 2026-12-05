/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# Integrability of Gaussian log-partition functions

The log-partition function `log ∑ₓ exp (a x ⬝ g + d x)` of an affine family of a standard
Gaussian vector `g`, or of two independent Gaussian blocks, is integrable.

## Main declarations

* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian`
* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian_prod`
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [Nonempty α]

/-- A finite log-partition function of an affine finite Gaussian family is integrable.
The deterministic offsets are arbitrary, so this is reusable for external fields as well as
for Gaussian Hamiltonians. -/
theorem integrable_log_sum_exp_linear_gaussian {κ : Type*} [Fintype κ]
    (a : α → κ → ℝ) (d : α → ℝ) :
    Integrable (fun g : κ → ℝ =>
      Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x)))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hm : ∀ x, Measurable fun g : κ → ℝ => a x ⬝ᵥ g + d x := by
    intro x
    fun_prop
  have hi : ∀ x, Integrable (fun g : κ → ℝ => a x ⬝ᵥ g + d x)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    intro x
    refine (((ProbabilityTheory.hasGaussianLaw_dotProduct_family a).eval x).integrable.add
      (integrable_const (d x))).congr ?_
    exact ae_of_all _ fun g => by simp only [Pi.add_apply]
  simpa only [one_mul] using integrable_log_sum_exp one_pos hm hi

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

end ProbabilityTheory

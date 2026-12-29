/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# Integrability of Gaussian log-partition functions

The log-partition function `log ∑ₓ exp (a x ⬝ g + d x)` of an affine family of a standard
Gaussian vector `g`, or of two independent Gaussian blocks, is integrable.

## Main declarations

* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian`
* `ProbabilityTheory.integrable_log_sum_exp_linear_gaussian_prod`
* `ProbabilityTheory.integral_log_sum_exp_add_le_of_integral_sq_le`:
  `𝔼 log ∑ₐ exp (H a + h a) ≤ log ∑ₐ exp (h a) + v / 2`
  for centered Gaussian variables `H a` of variance at most `v`.
* `ProbabilityTheory.integral_log_sum_exp_prod_add_mem_Icc`: adding independent centered Gaussian
  variables of variance at most `v` to a random energy raises the expected log-partition function
  by a number in `[0, v / 2]`.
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

section Annealed

variable {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Ω] {μ : Measure Ω}
  {H : A → Ω → ℝ} {v : ℝ}

/-- **The annealed bound for a Gaussian partition function.** For centered Gaussian variables `H a`,
`a ∈ A`, of variance at most `v`, and a bias `h`,
`𝔼 log ∑ₐ exp (H a + h a) ≤ log ∑ₐ exp (h a) + v / 2`. The variables need not be jointly
Gaussian. -/
theorem integral_log_sum_exp_add_le_of_integral_sq_le (hG : ∀ a, HasGaussianLaw (H a) μ)
    (h0 : ∀ a, ∫ ω, H a ω ∂μ = 0) (hv : ∀ a, ∫ ω, H a ω ^ 2 ∂μ ≤ v) (h : A → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (H a ω + h a)) ∂μ ≤
      Real.log (∑ a, Real.exp (h a)) + v / 2 := by
  have : IsProbabilityMeasure μ := (hG (Classical.arbitrary A)).isProbabilityMeasure
  have hexp : ∀ a, Integrable (fun ω => Real.exp (H a ω)) μ := fun a => by
    simpa using (hG a).integrable_exp_mul_gaussianReal 1
  have hb : ∀ a, ∫ ω, Real.exp (H a ω) ∂μ ≤ Real.exp (v / 2) := fun a => by
    have h := integral_exp_mul_of_hasGaussianLaw (hG a) 1
    rw [variance_of_integral_eq_zero (hG a).aemeasurable (h0 a), h0 a] at h
    simp only [one_mul] at h
    rw [h]
    exact Real.exp_le_exp.2 (by linarith [hv a])
  have hpos : 0 < ∑ a, Real.exp (h a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog : Integrable (fun ω => Real.log (∑ a, Real.exp (H a ω + h a))) μ :=
    integrable_log_sum_exp fun a => (hG a).integrable.add (integrable_const (h a))
  simp only [Real.exp_add] at hlog ⊢
  refine (integral_log_le_log_of_integral_le (K := (∑ a, Real.exp (h a)) * Real.exp (v / 2))
    (ae_of_all _ fun ω => Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty)
    (integrable_finsetSum _ fun a _ => (hexp a).mul_const _) hlog ?_).trans_eq ?_
  · rw [integral_finsetSum _ fun a _ => (hexp a).mul_const _, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb a) (Real.exp_pos _).le
  · rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- The annealed bound without a bias: `𝔼 log ∑ₐ exp (H a) ≤ log |A| + v / 2`. -/
theorem integral_log_sum_exp_le_of_integral_sq_le (hG : ∀ a, HasGaussianLaw (H a) μ)
    (h0 : ∀ a, ∫ ω, H a ω ∂μ = 0) (hv : ∀ a, ∫ ω, H a ω ^ 2 ∂μ ≤ v) :
    ∫ ω, Real.log (∑ a, Real.exp (H a ω)) ∂μ ≤ Real.log (Fintype.card A) + v / 2 := by
  simpa using integral_log_sum_exp_add_le_of_integral_sq_le hG h0 hv 0

/-- **An independent Gaussian term changes the free energy by at most half its variance**
(Panchenko, Eq. (3.21)).  Let `X` be a random energy with an integrable log-partition function and
let `H a` be centered Gaussian variables of variance at most `v`, independent of `X`.  Then
`𝔼 log ∑ₐ exp (X a) ≤ 𝔼 log ∑ₐ exp (X a + H a) ≤ 𝔼 log ∑ₐ exp (X a) + v / 2`. -/
theorem integral_log_sum_exp_prod_add_mem_Icc {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X : Ω₀ → A → ℝ} (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P₀)
    (hG : ∀ a, HasGaussianLaw (H a) μ) (h0 : ∀ a, ∫ ω, H a ω ∂μ = 0)
    (hv : ∀ a, ∫ ω, H a ω ^ 2 ∂μ ≤ v) :
    Integrable (fun ω : Ω₀ × Ω => Real.log (∑ a, Real.exp (X ω.1 a + H a ω.2))) (P₀.prod μ) ∧
    ∫ ω, Real.log (∑ a, Real.exp (X ω.1 a + H a ω.2)) ∂(P₀.prod μ) ∈
      Set.Icc (∫ ω, Real.log (∑ a, Real.exp (X ω a)) ∂P₀)
        ((∫ ω, Real.log (∑ a, Real.exp (X ω a)) ∂P₀) + v / 2) := by
  have : IsProbabilityMeasure μ := (hG (Classical.arbitrary A)).isProbabilityMeasure
  have hi : Integrable (fun ω : Ω₀ × Ω => Real.log (∑ a, Real.exp (X ω.1 a + H a ω.2)))
      (P₀.prod μ) :=
    integrable_log_sum_exp_add_of_integrable (H := fun ω : Ω₀ × Ω => X ω.1)
      (fun a => (hX a).comp_fst) (hZ.comp_fst μ) fun a => (hG a).integrable.comp_snd P₀
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  constructor
  · refine integral_mono_ae hZ hi.integral_prod_left (ae_of_all _ fun ω => ?_)
    simpa [integral_add (integrable_const _) (hG _).integrable, h0] using
      log_sum_exp_integral_le (g := fun ω' a => X ω a + H a ω') fun a =>
        (integrable_const (X ω a)).add (hG a).integrable
  · calc ∫ ω, ∫ ω', Real.log (∑ a, Real.exp (X ω a + H a ω')) ∂μ ∂P₀ ≤
          ∫ ω, (Real.log (∑ a, Real.exp (X ω a)) + v / 2) ∂P₀ :=
        integral_mono hi.integral_prod_left (hZ.add (integrable_const _)) fun ω => by
          simpa only [add_comm] using integral_log_sum_exp_add_le_of_integral_sq_le hG h0 hv (X ω)
      _ = _ := by rw [integral_add hZ (integrable_const _)]; simp

end Annealed

end ProbabilityTheory

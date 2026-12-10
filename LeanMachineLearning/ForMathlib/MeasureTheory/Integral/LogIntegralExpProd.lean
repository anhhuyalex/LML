/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference

/-!
# Comparing a log partition function of a product with that of its second factor

* `MeasureTheory.abs_log_integral_integral_exp_sub_log_integral_exp_le`: for probability laws `μ`
  on `α` and `ν` on `β`, bounded measurable `F : α → β → ℝ` and `G : β → ℝ`,
  `|log ∫_ν ∫_μ exp F - log ∫_ν exp G| ≤ exp (2 B) ∫_μ ∫_ν |F - G|`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Log partition function of a product against that of its second factor.** For probability
laws `μ` on `α` and `ν` on `β`, energies `F a b` and `G b` bounded by `B` and jointly measurable,
the logarithm of `∫_ν ∫_μ exp (F a b)` differs from that of `∫_ν exp (G b)` by at most
`exp (2 B) ∫_μ ∫_ν |F a b - G b|`. This is
`abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub` on `μ.prod ν` followed by Fubini. -/
theorem abs_log_integral_integral_exp_sub_log_integral_exp_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {F : α → β → ℝ} {G : β → ℝ} (hF : Measurable (Function.uncurry F))
    (hG : Measurable G) {B : ℝ} (hFb : ∀ a b, |F a b| ≤ B) (hGb : ∀ b, |G b| ≤ B) :
    |Real.log (∫ b, ∫ a, Real.exp (F a b) ∂μ ∂ν) - Real.log (∫ b, Real.exp (G b) ∂ν)| ≤
      Real.exp (2 * B) * ∫ a, ∫ b, |F a b - G b| ∂ν ∂μ := by
  have hFm : Measurable fun x : α × β => F x.1 x.2 := hF
  have hGm : Measurable fun x : α × β => G x.2 := hG.comp measurable_snd
  have hFi : Integrable (fun x : α × β => Real.exp (F x.1 x.2)) (μ.prod ν) :=
    integrable_exp_of_ae_le hFm.aemeasurable
      (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _))
  have hlhs : (∫ b, ∫ a, Real.exp (F a b) ∂μ ∂ν) =
      ∫ x : α × β, Real.exp (F x.1 x.2) ∂(μ.prod ν) := (integral_prod_symm _ hFi).symm
  have hrhs : (∫ b, Real.exp (G b) ∂ν) = ∫ x : α × β, Real.exp (G x.2) ∂(μ.prod ν) :=
    (integral_prod_fun_snd_of_isProbabilityMeasure μ ν (fun b => Real.exp (G b))).symm
  rw [hlhs, hrhs]
  refine (abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub hFm.aemeasurable hGm.aemeasurable
    (ae_of_all _ fun x => hFb _ _) (ae_of_all _ fun x => hGb _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le)
  have hi : Integrable (fun x : α × β => |F x.1 x.2 - G x.2|) (μ.prod ν) :=
    Integrable.of_bound (C := B + B) (hFm.sub hGm).norm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (add_le_add (hFb _ _) (hGb _)))
  exact integral_prod _ hi

end MeasureTheory

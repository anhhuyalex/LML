/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The law of total variance for a kernel

Let `a` have the law `μ` and let `b` have the law `κ a` given `a`. The variance of a square
integrable `F (a, b)` is the mean of its conditional variance plus the variance of its conditional
mean. For a constant kernel this is the law of total variance on a product space.

## Main results

* `ProbabilityTheory.ae_memLp_two_and_memLp_two_integral_compProd`: the sections and the conditional
  mean of a square integrable function are square integrable.
* `ProbabilityTheory.memLp_two_compProd_of_ae_variance_le`: the converse for bounded conditional
  variances.
* `ProbabilityTheory.variance_compProd_eq`: the law of total variance.
* `ProbabilityTheory.variance_compProd_le_add_of_ae_variance_le`: the bound for conditional
  variances that are at most a constant.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {κ : Kernel α β} {F : α × β → ℝ}

/-- For `F ∈ L²(μ ⊗ₘ κ)`, almost every section `F (a, ·)` is in `L²(κ a)`, and the conditional mean
`a ↦ ∫ b, F (a, b) ∂κ a` is in `L²(μ)`. -/
theorem ae_memLp_two_and_memLp_two_integral_compProd [SFinite μ] [IsMarkovKernel κ]
    (hF : MemLp F 2 (μ ⊗ₘ κ)) : (∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 (κ a)) ∧
      MemLp (fun a => ∫ b, F (a, b) ∂κ a) 2 μ := by
  have hF2 := hF.integrable_sq
  have hsec : ∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 (κ a) := by
    filter_upwards [hF2.ae_of_compProd, hF.aestronglyMeasurable.compProd_mk_left] with a ha hm
    exact (memLp_two_iff_integrable_sq hm).2 ha
  have hm : AEStronglyMeasurable (fun a => ∫ b, F (a, b) ∂κ a) μ :=
    hF.aestronglyMeasurable.integral_kernel_compProd
  refine ⟨hsec, (memLp_two_iff_integrable_sq hm).2 ?_⟩
  refine hF2.integral_compProd.mono' (hm.pow 2) (hsec.mono fun a ha => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := variance_nonneg (fun b => F (a, b)) (κ a)
  rw [variance_eq_sub ha] at h
  exact sub_nonneg.1 h

/-- **Square integrability from the sections.** If almost every section `F (a, ·)` is square
integrable with a variance of at most `V`, and the conditional mean is square integrable, then `F`
is square integrable. A converse of `ae_memLp_two_and_memLp_two_integral_compProd`. -/
theorem memLp_two_compProd_of_ae_variance_le [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hF : AEStronglyMeasurable F (μ ⊗ₘ κ)) {V : ℝ}
    (h : ∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 (κ a) ∧ Var[fun b => F (a, b); κ a] ≤ V)
    (hm : MemLp (fun a => ∫ b, F (a, b) ∂κ a) 2 μ) : MemLp F 2 (μ ⊗ₘ κ) := by
  refine (memLp_two_iff_integrable_sq hF).2 ((Measure.integrable_compProd_iff (hF.pow 2)).2
    ⟨h.mono fun a ha => ha.1.integrable_sq, ?_⟩)
  refine ((integrable_const V).add hm.integrable_sq).mono'
    (hF.pow 2).norm.integral_kernel_compProd (h.mono fun a ⟨hmem, hvar⟩ => ?_)
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs, Pi.add_apply] at hvar ⊢
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

/-- **The law of total variance**: the variance of a square integrable `F` is the mean of the
conditional variances plus the variance of the conditional means. -/
theorem variance_compProd_eq [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hF : MemLp F 2 (μ ⊗ₘ κ)) : Var[F; μ ⊗ₘ κ] =
      ∫ a, Var[fun b => F (a, b); κ a] ∂μ + Var[fun a => ∫ b, F (a, b) ∂κ a; μ] := by
  have hF2 := hF.integrable_sq
  obtain ⟨hsec, hmL⟩ := ae_memLp_two_and_memLp_two_integral_compProd hF
  have hvar : (fun a => Var[fun b => F (a, b); κ a]) =ᵐ[μ]
      fun a => (∫ b, F (a, b) ^ 2 ∂κ a) - (∫ b, F (a, b) ∂κ a) ^ 2 :=
    hsec.mono fun a ha => variance_eq_sub ha
  have hi : Integrable (fun a => ∫ b, F (a, b) ^ 2 ∂κ a) μ := hF2.integral_compProd
  rw [variance_eq_sub hF, variance_eq_sub hmL, integral_congr_ae hvar,
    integral_sub hi hmL.integrable_sq]
  simp only [Pi.pow_apply]
  rw [Measure.integral_compProd hF2, Measure.integral_compProd (hF.integrable one_le_two)]
  ring

/-- **A bound of the variance under a composition-product**: if the variance of `F (a, ·)` is at
most `V` for almost every `a`, then the variance of `F` is at most `V` plus the variance of the
conditional mean. -/
theorem variance_compProd_le_add_of_ae_variance_le [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hF : MemLp F 2 (μ ⊗ₘ κ)) {V : ℝ} (h : ∀ᵐ a ∂μ, Var[fun b => F (a, b); κ a] ≤ V) :
    Var[F; μ ⊗ₘ κ] ≤ V + Var[fun a => ∫ b, F (a, b) ∂κ a; μ] := by
  rw [variance_compProd_eq hF]
  refine add_le_add ((integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _)
    (integrable_const V) h).trans_eq ?_) le_rfl
  rw [integral_const, probReal_univ, one_smul]

end ProbabilityTheory

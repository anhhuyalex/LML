/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The mean of a Gram kernel

The double average of the Gram kernel `⟪f a, f b⟫` of an integrable function with values in a
Hilbert space is `‖∫ f‖²`; for a finite family of real functions, the double average of
`∑ i, f i a * f i b` is the sum of the squared means.
-/

@[expose] public section

open MeasureTheory

/-- **The mean of a Gram kernel** in a Hilbert space: `∬ ⟪f a, f b⟫ = ‖∫ f‖²`. -/
theorem integral_integral_inner_eq_norm_integral_sq {α 𝕜 E : Type*} [MeasurableSpace α]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {f : α → E} (hf : Integrable f μ) :
    ∫ a, ∫ b, inner 𝕜 (f a) (f b) ∂μ ∂μ = (‖∫ a, f a ∂μ‖ : 𝕜) ^ 2 := by
  have h : ∀ v : E, ∫ a, inner 𝕜 (f a) v ∂μ = inner 𝕜 (∫ a, f a ∂μ) v := fun v => by
    simp_rw [← inner_conj_symm (𝕜 := 𝕜) _ v]
    rw [integral_conj, integral_inner hf, inner_conj_symm]
  simp_rw [integral_inner hf]
  rw [h, inner_self_eq_norm_sq_to_K]

/-- **The mean of a Gram kernel:**
`∬ ∑_{i ∈ s} f_i(a) f_i(b) dμ(b) dμ(a) = ∑_{i ∈ s} (∫ f_i dμ)²`. -/
theorem integral_integral_finset_sum_mul {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∫ b, ∑ i ∈ s, f i a * f i b ∂μ ∂μ = ∑ i ∈ s, (∫ a, f i a ∂μ) ^ 2 := by
  have h : ∀ i ∈ s, ∫ a, ∫ b, f i a * f i b ∂μ ∂μ = (∫ a, f i a ∂μ) ^ 2 := fun i hi => by
    have h := integral_integral_inner_eq_norm_integral_sq (𝕜 := ℝ) (hf i hi)
    simpa [mul_comm] using h
  have hin : ∀ a, ∫ b, ∑ i ∈ s, f i a * f i b ∂μ = ∑ i ∈ s, ∫ b, f i a * f i b ∂μ := fun a =>
    integral_finsetSum _ fun i hi => (hf i hi).const_mul _
  simp_rw [hin]
  rw [integral_finsetSum _ fun i hi => by
    simp_rw [integral_const_mul]
    exact (hf i hi).mul_const _]
  exact Finset.sum_congr rfl h

namespace MeasureTheory

open scoped RealInnerProductSpace

/-- The squared norm of the integral of a Euclidean vector is the sum of its squared
coordinate integrals. -/
theorem norm_integral_sq_eq_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hi : Integrable X μ) :
    ‖∫ ω, X ω ∂μ‖ ^ 2 = ∑ i, (∫ ω, X ω i ∂μ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x : ℝ => x ^ 2)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm

/-- The average overlap of two independent copies of a vector is the sum of the squares
of its coordinate means. The vector can have any integrable law. -/
theorem integral_prod_inner_eq_sum_sq_integral_apply {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [SFinite μ]
    {X : Ω → EuclideanSpace ℝ ι} (hi : Integrable X μ) :
    (∫ p : Ω × Ω, ⟪X p.1, X p.2⟫ ∂(μ.prod μ)) =
      ∑ i, (∫ ω, X ω i ∂μ) ^ 2 := by
  calc
    _ = ‖∫ ω, X ω ∂μ‖ ^ 2 := by
      have h := integral_prod_bilin (innerSL ℝ) hi hi
      change (∫ p : Ω × Ω, ⟪X p.1, X p.2⟫ ∂(μ.prod μ)) =
        ⟪∫ ω, X ω ∂μ, ∫ ω, X ω ∂μ⟫ at h
      exact h.trans (real_inner_self_eq_norm_sq _)
    _ = _ := norm_integral_sq_eq_sum_sq hi

end MeasureTheory

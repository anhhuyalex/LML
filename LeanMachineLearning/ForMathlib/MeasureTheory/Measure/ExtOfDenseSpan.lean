/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Measures on a compact space and functions with a dense span

On a compact space `K`, the integral of `w · ψ(Y)` is a continuous linear function of `ψ ∈ C(K, ℝ)`.
So an identity between such integrals holds for all `ψ` if it holds for functions `ψ` with a dense
span. In particular, such functions determine a finite measure on `K`.

## Main declarations

* `MeasureTheory.exists_continuousLinearMap_eq_integral_mul_comp`: the continuous linear function.
* `MeasureTheory.Measure.ext_of_integral_eq_of_dense_span`: the uniqueness theorem.
-/

@[expose] public section

namespace MeasureTheory

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

/-- The integral of `w · ψ(Y)`, for an integrable weight `w` and a random point `Y` of a compact
space, is a continuous linear function of the continuous function `ψ`. -/
theorem exists_continuousLinearMap_eq_integral_mul_comp [OpensMeasurableSpace K] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} (hw : Integrable w μ) {Y : Ω → K}
    (hY : Measurable Y) : ∃ L : C(K, ℝ) →L[ℝ] ℝ, ∀ ψ, L ψ = ∫ ω, w ω * ψ (Y ω) ∂μ := by
  have hi : ∀ ψ : C(K, ℝ), Integrable (fun ω => w ω * ψ (Y ω)) μ := fun ψ =>
    hw.mul_bdd (c := ‖ψ‖) (ψ.continuous.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun ω => ψ.norm_coe_le_norm _)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ψ => ∫ ω, w ω * ψ (Y ω) ∂μ
      map_add' := fun ψ ψ' => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hi ψ) (hi ψ')
      map_smul' := fun c ψ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (w _), integral_const_mul,
          RingHom.id_apply] } (∫ ω, |w ω| ∂μ) fun ψ => ?_, fun ψ => rfl⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (hi ψ).norm (hw.abs.mul_const _) fun ω => ?_
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (abs_nonneg _)

/-- **Finite measures on a compact space are determined by the integrals of functions with a dense
span.** -/
theorem Measure.ext_of_integral_eq_of_dense_span [HasOuterApproxClosed K] [BorelSpace K]
    {s : Set C(K, ℝ)} (hs : Dense (Submodule.span ℝ s : Set C(K, ℝ))) {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ ψ ∈ s, ∫ x, ψ x ∂μ = ∫ x, ψ x ∂ν) : μ = ν := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_integral_mul_comp (integrable_const (μ := μ) 1)
    (measurable_id (α := K))
  obtain ⟨L', hL'⟩ := exists_continuousLinearMap_eq_integral_mul_comp
    (integrable_const (μ := ν) 1) (measurable_id (α := K))
  simp only [one_mul, id] at hL hL'
  have key : L = L' := ContinuousLinearMap.ext_on hs fun ψ hψ => by rw [hL, hL', h ψ hψ]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact (hL f.toContinuousMap).symm.trans ((congrArg (· f.toContinuousMap) key).trans (hL' _))

end MeasureTheory

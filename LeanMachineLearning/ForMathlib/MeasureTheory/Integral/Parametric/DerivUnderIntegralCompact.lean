/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation under the integral sign for a measure carried by a compact set

If `(t, x) ↦ f t x` is continuous with continuous `t`-derivative `f' t x` on `u ×ˢ k`, where `u`
is a neighbourhood of `t₀` and `k` is compact, then `t ↦ ∫ f t x ∂μ` is differentiable at `t₀`
with derivative `∫ f' t₀ x ∂μ`, for any finite measure `μ` on a Hausdorff space that is almost
surely carried by `k`.
No domination argument is needed: compactness bounds the derivative.

## Main results

* `MeasureTheory.hasDerivAt_integral_of_continuousOn_of_ae_mem`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-- **Differentiation under the integral sign for a measure carried by a compact set.** -/
theorem hasDerivAt_integral_of_continuousOn_of_ae_mem {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : Set X} (hk : IsCompact k) (hμk : ∀ᵐ x ∂μ, x ∈ k) {f f' : ℝ → X → ℝ} {t₀ : ℝ}
    {u : Set ℝ} (hu : u ∈ 𝓝 t₀) (hf : ContinuousOn f.uncurry (u ×ˢ k))
    (hf' : ContinuousOn f'.uncurry (u ×ˢ k))
    (hd : ∀ x ∈ k, ∀ t ∈ u, HasDerivAt (fun s => f s x) (f' t x) t) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, f' t₀ x ∂μ) t₀ := by
  have hfd (x : X) (hx : x ∈ k) (t : ℝ) (ht : t ∈ u) :
      fderiv ℝ (fun s => f s x) t = f' t x • (1 : ℝ →L[ℝ] ℝ) := by
    rw [(hd x hx t ht).hasFDerivAt.fderiv]; ext; simp [mul_comm]
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (𝕜 := ℝ) (F := f) hu hk
    (s := k) (hk.measurableSet) (measure_ne_top _ _) subset_rfl hf
    (fun x hx t ht => (hd x hx t ht).differentiableAt.differentiableWithinAt)
    (by
      refine (hf'.smul continuousOn_const (g := fun _ => (1 : ℝ →L[ℝ] ℝ))).congr fun p hp => ?_
      exact hfd p.2 hp.2 p.1 hp.1)
  have hμ : μ.restrict k = μ := Measure.restrict_eq_self_of_ae_mem hμk
  simp only [hμ] at h
  have hint : ∫ x, fderiv ℝ (fun s => f s x) t₀ ∂μ = (∫ x, f' t₀ x ∂μ) • (1 : ℝ →L[ℝ] ℝ) := by
    refine (integral_congr_ae ?_).trans (integral_smul_const _ _)
    filter_upwards [hμk] with x hx using hfd x hx t₀ (mem_of_mem_nhds hu)
  rw [hint] at h
  simpa using h.hasDerivAt


end MeasureTheory

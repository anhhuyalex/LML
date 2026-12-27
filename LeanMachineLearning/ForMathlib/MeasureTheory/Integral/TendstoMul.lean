/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of products of functions that converge in `L¹`

If `u i → f` and `v i → g` in `L¹(μ)`, the products need not converge in `L¹(μ)`. They do if the
functions `u i` are uniformly bounded and `g` is bounded, and then the integrals converge.

## Main results

* `MeasureTheory.tendsto_integral_mul_of_tendsto_integral_norm_sub`: `∫ u i * v i → ∫ f * g`.
-/

open Filter
open scoped Topology

public section

namespace MeasureTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι} [NormedRing E]
  [NormedAlgebra ℝ E]

/-- **Products of functions converging in `L¹`.** Let `u i → f` and `v i → g` in `L¹(μ)`, with
values in a normed algebra. If the `u i` are uniformly bounded and `g` is bounded, then
`∫ u i * v i → ∫ f * g`. -/
theorem tendsto_integral_mul_of_tendsto_integral_norm_sub {u v : ι → Ω → E} {f g : Ω → E}
    {C D : ℝ} (hum : ∀ i, AEStronglyMeasurable (u i) μ) (hgm : AEStronglyMeasurable g μ)
    (hC : ∀ i, ∀ᵐ x ∂μ, ‖u i x‖ ≤ C) (hD : ∀ᵐ x ∂μ, ‖g x‖ ≤ D)
    (hu : ∀ i, Integrable (fun x ↦ u i x - f x) μ) (hv : ∀ i, Integrable (fun x ↦ v i x - g x) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hlu : Tendsto (fun i ↦ ∫ x, ‖u i x - f x‖ ∂μ) l (𝓝 0))
    (hlv : Tendsto (fun i ↦ ∫ x, ‖v i x - g x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, u i x * v i x ∂μ) l (𝓝 (∫ x, f x * g x ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using (hlv.const_mul C).add (hlu.mul_const D)))
  have h1 : Integrable (fun x ↦ u i x * (v i x - g x)) μ := (hv i).bdd_mul (hum i) (hC i)
  have h2 : Integrable (fun x ↦ (u i x - f x) * g x) μ := (hu i).mul_bdd hgm hD
  have h12 : Integrable (fun x ↦ u i x * (v i x - g x) + (u i x - f x) * g x) μ := h1.add h2
  have huv (x : Ω) : u i x * v i x = u i x * (v i x - g x) + (u i x - f x) * g x + f x * g x := by
    noncomm_ring
  simp_rw [huv]
  rw [integral_add h12 hfg, add_sub_cancel_right, integral_add h1 h2]
  rw [← integral_const_mul, ← integral_mul_const]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_integral_le_of_norm_le ((hv i).norm.const_mul C) ((hC i).mono fun x hx ↦ ?_)
    exact (norm_mul_le _ _).trans (by gcongr)
  · refine norm_integral_le_of_norm_le ((hu i).norm.mul_const D) (hD.mono fun x hx ↦ ?_)
    exact (norm_mul_le _ _).trans (by gcongr)

end MeasureTheory

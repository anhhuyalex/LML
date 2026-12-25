/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Convergence of integrals of compositions

If `f i → g` almost everywhere on a finite measure space, then `∫ D (f i x) → ∫ D (g x)` for every
bounded continuous function `D`. For varying integrands of polynomial growth composed with
convergent continuous linear maps, the corresponding moment gives dominated convergence.
-/

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

open MeasureTheory

/-- The integrals of a bounded continuous function of `f i` converge if `f i` converges almost
everywhere on a finite measure space. -/
theorem tendsto_integral_comp_of_ae_tendsto {ι α X E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] (D : X →ᵇ E) {f : ι → α → X} {g : α → X}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, D (f i x) ∂μ) l (𝓝 (∫ x, D (g x) ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => ‖D‖)
    (hf.mono fun _ hi => D.continuous.comp_aestronglyMeasurable hi)
    (.of_forall fun _ => ae_of_all _ fun _ => D.norm_coe_le_norm _) (integrable_const _)
    (h.mono fun _ hx => (D.continuous.tendsto _).comp hx)

end BoundedContinuousFunction

namespace MeasureTheory

/-- Integrals of varying integrands of polynomial growth composed with convergent continuous
linear maps converge under an integrable growth bound and the corresponding input moment. -/
theorem tendsto_integral_comp_clm_of_polynomial_growth {ι Ω 𝕜 V W E : Type*}
    [MeasurableSpace Ω] [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → V →L[𝕜] W} {A₀ : V →L[𝕜] W} (hA : Tendsto A l (𝓝 A₀))
    {X : Ω → V} {p : ℕ} (hX : Integrable (fun x => ‖X x‖ ^ p) μ)
    {F : ι → Ω → W → E} {F₀ : Ω → W → E} {B : Ω → ℝ} (hB : Integrable B μ)
    {D : ℝ}
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x => F i x (A i (X x))) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ∀ z, ‖F i x z‖ ≤ B x + D * ‖z‖ ^ p)
    (hlim : ∀ᵐ x ∂μ, ∀ (z : ι → W) z₀, Tendsto z l (𝓝 z₀) →
      Tendsto (fun i => F i x (z i)) l (𝓝 (F₀ x z₀))) :
    Tendsto (fun i => ∫ x, F i x (A i (X x)) ∂μ) l
      (𝓝 (∫ x, F₀ x (A₀ (X x)) ∂μ)) := by
  set C := ‖A₀‖ + 1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => B x + (|D| * C ^ p) * ‖X x‖ ^ p) hm ?_
    (hB.add (hX.const_mul _)) ?_
  · filter_upwards [hb, hA.norm.eventually (eventually_le_nhds (lt_add_one _))] with i hi hAi
    filter_upwards [hi] with x hx
    rw [mul_assoc, ← mul_pow]
    refine (hx _).trans (add_le_add_right ((mul_le_mul_of_nonneg_right
      (le_abs_self D) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg D))) _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((A i).le_opNorm (X x) |>.trans
      (mul_le_mul_of_nonneg_right hAi (norm_nonneg _))) _
  · filter_upwards [hlim] with x hx
    exact hx _ _ (((ContinuousLinearMap.apply 𝕜 W (X x)).continuous.tendsto A₀).comp hA)

end MeasureTheory

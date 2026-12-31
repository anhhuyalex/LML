/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Derivatives of integrals along random paths and in coordinates

Two forms of differentiation under the integral sign between normed spaces.

* `MeasureTheory.hasDerivAt_integral_comp_path`: if `Φ` is differentiable with a bounded derivative
  and `r ↦ z r ω` is a random path whose velocity is dominated by an integrable function, then
  `r ↦ 𝔼 Φ(z r)` has the derivative `𝔼 Φ'(z t) (z' t)`.
* `MeasureTheory.hasFDerivAt_integral_of_dominated_of_sum_smul`: if the derivative of the integrand
  is a combination `∑ₗ cₗ pₗ` of fixed linear maps `pₗ`, then the derivative of the integral is
  `∑ₗ (∫ cₗ) pₗ`.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- **Derivative of an expectation along a random path.** The velocity `z'` need not be assumed
measurable, since it is a derivative of measurable functions. -/
theorem hasDerivAt_integral_comp_path {Ω V W : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : V → W} {Φ' : V → V →L[ℝ] W} (hΦ : ∀ v, HasFDerivAt Φ (Φ' v) v) {C : ℝ}
    (hC : ∀ v, ‖Φ' v‖ ≤ C) {z z' : ℝ → Ω → V} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hz : ∀ᵐ ω ∂P, ∀ r ∈ s, HasDerivAt (fun q => z q ω) (z' r ω) r)
    (hzm : ∀ r, AEStronglyMeasurable (z r) P) (hi : Integrable (fun ω => Φ (z t ω)) P)
    {g : Ω → ℝ} (hg : Integrable g P) (hgb : ∀ᵐ ω ∂P, ∀ r ∈ s, ‖z' r ω‖ ≤ g ω) :
    HasDerivAt (fun r => ∫ ω, Φ (z r ω) ∂P) (∫ ω, Φ' (z t ω) (z' t ω) ∂P) t := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun v => (hΦ v).continuousAt
  have hm (r : ℝ) : AEStronglyMeasurable (fun ω => Φ (z r ω)) P :=
    hc.comp_aestronglyMeasurable (hzm r)
  have hd : ∀ᵐ ω ∂P, ∀ r ∈ s, HasDerivAt (fun q => Φ (z q ω)) (Φ' (z r ω) (z' r ω)) r :=
    hz.mono fun ω h r hr => (hΦ (z r ω)).comp_hasDerivAt r (h r hr)
  refine hasDerivAt_integral_of_dominated_loc_of_hasDerivAt
    (F' := fun r ω => Φ' (z r ω) (z' r ω)) hs (.of_forall hm) hi
    (hgb.mono fun ω h r hr => ?_) (hg.const_mul C) hd
  exact (Φ' (z r ω)).le_of_opNorm_le_of_le (hC _) (h r hr)

/-- **Differentiation under the integral sign, in coordinates.** If the integrand has the derivative
`∑ₗ cₗ(z, a) pₗ` with fixed linear maps `pₗ` and coefficients dominated near `z₀`, then the
derivative of the integral is `∑ₗ (∫ cₗ(z₀, a) dμ) pₗ`. -/
theorem hasFDerivAt_integral_of_dominated_of_sum_smul {β ι V W : Type*} [MeasurableSpace β]
    {ρ : Measure β} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ι → V →L[ℝ] W}
    {F : V → β → W} {c : V → β → ι → ℝ} {z₀ : V} {s : Set V} (hs : s ∈ 𝓝 z₀)
    (hF : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) ρ) (hFi : Integrable (F z₀) ρ)
    (hc : ∀ l, Integrable (fun a => c z₀ a l) ρ) {g : β → ℝ} (hg : Integrable g ρ)
    (hcg : ∀ᵐ a ∂ρ, ∀ z ∈ s, ∀ l, |c z a l| ≤ g a)
    (hd : ∀ᵐ a ∂ρ, ∀ z ∈ s, HasFDerivAt (fun w => F w a) (∑ l, c z a l • p l) z) :
    HasFDerivAt (fun z => ∫ a, F z a ∂ρ) (∑ l, (∫ a, c z₀ a l ∂ρ) • p l) z₀ := by
  have hi (l : ι) : Integrable (fun a => c z₀ a l • p l) ρ := (hc l).smul_const _
  have hsum : ∑ l, (∫ a, c z₀ a l ∂ρ) • p l = ∫ a, ∑ l, c z₀ a l • p l ∂ρ := by
    rw [integral_finsetSum _ fun l _ => hi l]
    exact Finset.sum_congr rfl fun l _ => (integral_smul_const (fun a => c z₀ a l) (p l)).symm
  rw [hsum]
  have hm : AEStronglyMeasurable (fun a => ∑ l, c z₀ a l • p l) ρ :=
    Finset.aestronglyMeasurable_fun_sum _ fun l _ => (hc l).aestronglyMeasurable.smul_const (p l)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (s := s)
    (F' := fun z a => ∑ l, c z a l • p l) (bound := fun a => g a * ∑ l, ‖p l‖) hs hF hFi hm
    (hcg.mono fun a ha z hz => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)) (hg.mul_const (∑ l, ‖p l‖)) hd
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha z hz l) (norm_nonneg _)

end MeasureTheory

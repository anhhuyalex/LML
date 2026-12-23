/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# Differentiation under the integral with a constant bound and within a set

Under a finite measure, a uniform constant bound on the derivative is an integrable dominating
function. This specializes Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` to that
case, with global differentiability in the parameter. The measurability of the derivative is not a
hypothesis: the derivative is a limit of measurable difference quotients.

## Main declarations

* `hasDerivAt_integral_of_norm_deriv_le_const`: if `x ↦ F x a` has derivative `F' x a`
  everywhere and `‖F' x a‖ ≤ M`, then `x ↦ ∫ F x a ∂μ` has derivative `∫ F' x₀ a ∂μ` at `x₀`.
* `hasDerivWithinAt_integral_of_dominated_loc_of_lip`: differentiation within a set, for example
  from the right, for any measure and an integrable Lipschitz bound at `x₀`.
-/

@[expose] public section

open MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- **Differentiation under the integral, constant bound.** Under a finite measure, if
`x ↦ F x a` has derivative `F' x a` at every `x` and `‖F' x a‖ ≤ M` for a.e. `a`, then
`x ↦ ∫ F x a ∂μ` has derivative `∫ F' x₀ a ∂μ` at every `x₀`. -/
theorem hasDerivAt_integral_of_norm_deriv_le_const [IsFiniteMeasure μ]
    {F F' : 𝕜 → α → E} {x₀ : 𝕜} (M : ℝ)
    (hF_meas : ∀ x, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x, ‖F' x a‖ ≤ M)
    (h_diff : ∀ᵐ a ∂μ, ∀ x, HasDerivAt (F · a) (F' x a) x) :
    HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M) univ_mem
    (Eventually.of_forall hF_meas) hF_int
    (aestronglyMeasurable_of_hasDerivAt_param (h_diff.mono fun _ h => h x₀) hF_meas)
    (h_bound.mono fun _ h x _ => h x)
    (integrable_const M) (h_diff.mono fun _ h x _ => h x)).2

/-- **Differentiation under the integral sign within a set.** If `F x` is integrable for `x ∈ s`
near `x₀`, `‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖` with an integrable `bound`, and almost every
`x ↦ F x a` has a derivative within `s` at `x₀`, then the derivative of the integral within `s` is
the integral of the derivatives. With `s = Set.Ici x₀` this is the right derivative. The derivative
`F'` need not be assumed measurable. -/
theorem hasDerivWithinAt_integral_of_dominated_loc_of_lip {F : 𝕜 → α → E} {F' : α → E} {s : Set 𝕜}
    {x₀ : 𝕜} {bound : α → ℝ} (hF : ∀ᶠ x in 𝓝[s] x₀, Integrable (F x) μ)
    (hF₀ : Integrable (F x₀) μ)
    (hlip : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (hb : Integrable bound μ) (hd : ∀ᵐ a ∂μ, HasDerivWithinAt (fun x => F x a) (F' a) s x₀) :
    HasDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) s x₀ := by
  have hle : 𝓝[s \ {x₀}] x₀ ≤ 𝓝[s] x₀ := nhdsWithin_mono _ Set.sdiff_subset
  have hne : ∀ᶠ x in 𝓝[s \ {x₀}] x₀, x ≠ x₀ := eventually_nhdsWithin_of_forall fun x hx => hx.2
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_integral_filter_of_dominated_convergence bound
    (F := fun x a => slope (fun y => F y a) x₀ x) ?_ ?_ hb
    (hd.mono fun a ha => hasDerivWithinAt_iff_tendsto_slope.1 ha)).congr' ?_
  · filter_upwards [hle hF] with x hx
    exact (hx.sub hF₀).aestronglyMeasurable.const_smul (x - x₀)⁻¹
  · filter_upwards [hle hlip, hne] with x hx hxne
    filter_upwards [hx] with a ha
    rw [slope_def_module, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxne)),
      mul_comm]
    exact ha
  · filter_upwards [hle hF] with x hx
    simp only [slope_def_module]
    rw [integral_smul, integral_sub hx hF₀]

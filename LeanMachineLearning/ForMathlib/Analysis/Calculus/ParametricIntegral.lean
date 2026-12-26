/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv

/-!
# Differentiation under the integral, also with a constant bound and within a set

Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs the measurability of the
derivative. Here it is not a hypothesis: the derivative is a limit of measurable difference
quotients. Under a finite measure, a uniform constant bound on the derivative is an integrable
dominating function.

## Main declarations

* `hasDerivAt_integral_of_dominated_loc_of_hasDerivAt`: an integrable bound for the derivative on a
  neighbourhood of `x₀`, for any measure.
* `hasDerivAt_integral_of_norm_deriv_le_const`: if `x ↦ F x a` has derivative `F' x a`
  everywhere and `‖F' x a‖ ≤ M`, then `x ↦ ∫ F x a ∂μ` has derivative `∫ F' x₀ a ∂μ` at `x₀`.
* `hasDerivWithinAt_integral_of_dominated_loc_of_lip`: differentiation within a set, for example
  from the right, for any measure and an integrable Lipschitz bound at `x₀`.
* `integrable_of_hasDerivWithinAt_of_dominated_loc_of_lip`: in that setting the derivative is
  integrable.
-/

@[expose] public section

open MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- **Differentiation under the integral, with no hypothesis on the measurability of the
derivative.** Let `s` be a neighbourhood of `x₀`. If for almost every `a` the function `x ↦ F x a`
has the derivative `F' x a` at every `x ∈ s`, with `‖F' x a‖ ≤ bound a` for an integrable `bound`,
and `F x` is measurable for `x` near `x₀`, then `x ↦ ∫ F x a ∂μ` has the derivative `∫ F' x₀ a ∂μ`
at `x₀`. In Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` the measurability of
`F' x₀` is a hypothesis. -/
theorem hasDerivAt_integral_of_dominated_loc_of_hasDerivAt {F F' : 𝕜 → α → E} {x₀ : 𝕜}
    {s : Set 𝕜} {bound : α → ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ) (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasDerivAt (F · a) (F' x a) x) :
    HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    (aestronglyMeasurable_of_hasDerivAt_param_of_eventually
      (h_diff.mono fun _ h => h x₀ (mem_of_mem_nhds hs)) hF_meas) h_bound hb h_diff).2

/-- **Differentiation under the integral, constant bound.** Under a finite measure, if
`x ↦ F x a` has derivative `F' x a` at every `x` and `‖F' x a‖ ≤ M` for a.e. `a`, then
`x ↦ ∫ F x a ∂μ` has derivative `∫ F' x₀ a ∂μ` at every `x₀`. -/
theorem hasDerivAt_integral_of_norm_deriv_le_const [IsFiniteMeasure μ]
    {F F' : 𝕜 → α → E} {x₀ : 𝕜} (M : ℝ)
    (hF_meas : ∀ x, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x, ‖F' x a‖ ≤ M)
    (h_diff : ∀ᵐ a ∂μ, ∀ x, HasDerivAt (F · a) (F' x a) x) :
    HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ :=
  hasDerivAt_integral_of_dominated_loc_of_hasDerivAt univ_mem (.of_forall hF_meas) hF_int
    (h_bound.mono fun _ h x _ => h x) (integrable_const M) (h_diff.mono fun _ h x _ => h x)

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

omit [NormedSpace ℝ E] in
/-- **The derivative of a dominated family is integrable.** If `F x` is measurable for `x ∈ s` near
`x₀`, `‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖` with an integrable `bound`, and almost every
`x ↦ F x a` has the derivative `F' a` within `s` at `x₀`, an accumulation point of `s`, then `F'` is
integrable. -/
theorem integrable_of_hasDerivWithinAt_of_dominated_loc_of_lip {F : 𝕜 → α → E} {F' : α → E}
    {s : Set 𝕜} {x₀ : 𝕜} {bound : α → ℝ} [(𝓝[s \ {x₀}] x₀).NeBot]
    (hF : ∀ᶠ x in 𝓝[s] x₀, AEStronglyMeasurable (F x) μ) (hF₀ : AEStronglyMeasurable (F x₀) μ)
    (hlip : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (hb : Integrable bound μ) (hd : ∀ᵐ a ∂μ, HasDerivWithinAt (fun x => F x a) (F' a) s x₀) :
    Integrable F' μ := by
  have hle : 𝓝[s \ {x₀}] x₀ ≤ 𝓝[s] x₀ := nhdsWithin_mono _ Set.sdiff_subset
  have hne : ∀ᶠ x in 𝓝[s \ {x₀}] x₀, x ≠ x₀ := eventually_nhdsWithin_of_forall fun x hx => hx.2
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[s \ {x₀}] x₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually ((hF.filter_mono hle).and
    ((hlip.filter_mono hle).and hne)))
  have hu' : Tendsto (fun n => u (n + N)) atTop (𝓝[s \ {x₀}] x₀) :=
    hu.comp (tendsto_add_atTop_nat N)
  have hlim : ∀ᵐ a ∂μ, Tendsto (fun n => slope (fun y => F y a) x₀ (u (n + N))) atTop (𝓝 (F' a)) :=
    hd.mono fun a ha => (hasDerivWithinAt_iff_tendsto_slope.1 ha).comp hu'
  refine hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hlim) ?_
  · exact ((hN _ (Nat.le_add_left N n)).1.sub hF₀).const_smul (u (n + N) - x₀)⁻¹
  · filter_upwards [hlim, ae_all_iff.2 fun n => (hN _ (Nat.le_add_left N n)).2.1] with a ha hba
    refine le_of_tendsto ha.norm (.of_forall fun n => ?_)
    have h0 : 0 < ‖u (n + N) - x₀‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (hN _ (Nat.le_add_left N n)).2.2)
    rw [slope_def_module, norm_smul, norm_inv]
    exact (inv_mul_le_iff₀' h0).2 (hba n)

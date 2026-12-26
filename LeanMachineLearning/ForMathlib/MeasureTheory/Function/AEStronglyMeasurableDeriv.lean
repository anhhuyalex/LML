/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SlopeNat
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.AEMeasurableSequence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of a parametric derivative

If `s ↦ G ω s` has a derivative at `x` for almost every parameter `ω` and `ω ↦ G ω s` is
a.e. strongly measurable for every `s`, then the derivative `ω ↦ G' ω` at `x` is a.e. strongly
measurable: it is
the limit of the measurable difference quotients along `x + 1/(n+1)`.

* `MeasureTheory.aestronglyMeasurable_of_hasDerivAt_param`, and
  `MeasureTheory.aestronglyMeasurable_of_hasDerivAt_param_of_eventually` for a family that is
  measurable only for parameters near `x`.
* `MeasureTheory.aestronglyMeasurable_of_hasFDerivAt_param_of_eventually`: the same for a parameter
  in a finite-dimensional space.
* `MeasureTheory.stronglyMeasurable_of_hasDerivAt_param` and
  `MeasureTheory.stronglyMeasurable_of_hasDerivAt_param_of_eventually`: the everywhere versions, and
  `MeasureTheory.measurable_of_hasDerivAt_param_of_eventually` for measurable families.
* `MeasureTheory.stronglyMeasurable_of_forall_hasDerivAt`: a function which is a derivative
  everywhere is strongly measurable, with values in any real normed space (no completeness).
* `MeasureTheory.stronglyMeasurable_uncurry_of_hasDerivAt`: the derivative of a jointly strongly
  measurable family is jointly strongly measurable in the parameter and the variable.
* `MeasureTheory.stronglyMeasurable_fderiv_apply_of_differentiable`: the directional derivative of
  a differentiable function is strongly measurable.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MeasureTheory

variable {α F 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [RCLike 𝕜]
  [NormedSpace 𝕜 F]

/-- **The derivative of a measurable family is measurable.** The family needs to be measurable only
for parameters near `x`. -/
theorem aestronglyMeasurable_of_hasDerivAt_param_of_eventually {G : α → 𝕜 → F} {G' : α → F} {x : 𝕜}
    (hG : ∀ᵐ ω ∂μ, HasDerivAt (G ω) (G' ω) x)
    (hm : ∀ᶠ s in 𝓝 x, AEStronglyMeasurable (fun ω => G ω s) μ) : AEStronglyMeasurable G' μ := by
  have hx : Tendsto (fun n : ℕ => x + 1 / ((n : 𝕜) + 1)) atTop (𝓝 x) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hm)
  exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun n => ((hN (n + N) (Nat.le_add_left N n)).sub hm.self_of_nhds).const_smul
      (1 / (((n + N : ℕ) : 𝕜) + 1))⁻¹)
    (hG.mono fun _ hω => hω.tendsto_slope_one_div_add_one.comp (tendsto_add_atTop_nat N))

/-- **The Fréchet derivative of a measurable family is measurable**, for a parameter in a
finite-dimensional space. The family needs to be measurable only for parameters near `x`. This is
false for a separable space of infinite dimension: the coefficients `r` of the linear form
`y ↦ ∑ n, r n * y n` on `ℓ¹` can be independent random signs, and then the derivative `r` has no
separable essential range in the dual space `ℓ^∞`. -/
theorem aestronglyMeasurable_of_hasFDerivAt_param_of_eventually {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {G : α → E → F} {G' : α → E →L[𝕜] F} {x : E}
    (hG : ∀ᵐ ω ∂μ, HasFDerivAt (G ω) (G' ω) x)
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω => G ω y) μ) : AEStronglyMeasurable G' μ := by
  obtain ⟨s, hs, hsm⟩ := eventually_iff_exists_mem.1 hm
  have h : ∀ᵐ ω ∂μ, HasFDerivAt (s.indicator (G ω)) (G' ω) x := hG.mono fun ω h =>
    h.congr_of_eventuallyEq (eventually_of_mem hs fun y hy => Set.indicator_of_mem hy _)
  refine (TauCeti.aestronglyMeasurable_fderiv_of_ae_differentiableAt
    (f := fun ω => s.indicator (G ω)) (fun y => ?_) (h.mono fun _ h => h.differentiableAt)).congr
      (h.mono fun _ h => h.fderiv)
  by_cases hy : y ∈ s
  · simpa only [Set.indicator_of_mem hy] using hsm y hy
  · simpa only [Set.indicator_of_notMem hy] using aestronglyMeasurable_const

/-- **The derivative of a measurable family is measurable.** -/
theorem aestronglyMeasurable_of_hasDerivAt_param {G : α → 𝕜 → F} {G' : α → F} {x : 𝕜}
    (hG : ∀ᵐ ω ∂μ, HasDerivAt (G ω) (G' ω) x) (hm : ∀ s, AEStronglyMeasurable (fun ω => G ω s) μ) :
    AEStronglyMeasurable G' μ :=
  aestronglyMeasurable_of_hasDerivAt_param_of_eventually hG (.of_forall hm)

/-- **The derivative of a strongly measurable family is strongly measurable.** The family needs to
be strongly measurable only for parameters near `x`. -/
theorem stronglyMeasurable_of_hasDerivAt_param_of_eventually {G : α → 𝕜 → F} {G' : α → F} {x : 𝕜}
    (hG : ∀ ω, HasDerivAt (G ω) (G' ω) x)
    (hm : ∀ᶠ s in 𝓝 x, StronglyMeasurable fun ω => G ω s) : StronglyMeasurable G' := by
  have hx : Tendsto (fun n : ℕ => x + 1 / ((n : 𝕜) + 1)) atTop (𝓝 x) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hm)
  exact stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (fun n => ((hN (n + N) (Nat.le_add_left N n)).sub hm.self_of_nhds).const_smul
      (1 / (((n + N : ℕ) : 𝕜) + 1))⁻¹)
    (tendsto_pi_nhds.2 fun ω =>
      (hG ω).tendsto_slope_one_div_add_one.comp (tendsto_add_atTop_nat N))

/-- **The derivative of a strongly measurable family is strongly measurable.** -/
theorem stronglyMeasurable_of_hasDerivAt_param {G : α → 𝕜 → F} {G' : α → F} {x : 𝕜}
    (hG : ∀ ω, HasDerivAt (G ω) (G' ω) x) (hm : ∀ s, StronglyMeasurable fun ω => G ω s) :
    StronglyMeasurable G' :=
  stronglyMeasurable_of_hasDerivAt_param_of_eventually hG (.of_forall hm)

/-- **The derivative of a measurable family is measurable**, for values in a separable space. -/
theorem measurable_of_hasDerivAt_param_of_eventually [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {G : α → 𝕜 → F} {G' : α → F} {x : 𝕜}
    (hG : ∀ ω, HasDerivAt (G ω) (G' ω) x) (hm : ∀ᶠ s in 𝓝 x, Measurable fun ω => G ω s) :
    Measurable G' :=
  (stronglyMeasurable_of_hasDerivAt_param_of_eventually hG
    (hm.mono fun _ h => h.stronglyMeasurable)).measurable

/-- A function which is everywhere the derivative of another function is strongly measurable. -/
theorem stronglyMeasurable_of_forall_hasDerivAt [NormedSpace ℝ F] {f f' : ℝ → F}
    (hf : ∀ y, HasDerivAt f (f' y) y) : StronglyMeasurable f' := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  exact stronglyMeasurable_of_hasDerivAt_param (G := fun y s => f (y + s)) (x := 0)
    (fun y => HasDerivAt.comp_const_add y 0 (by simpa only [add_zero] using hf y))
    fun s => (hfc.comp (continuous_add_const s)).stronglyMeasurable

/-- **The derivative of a jointly measurable family is jointly measurable.** If `G ω` has the
derivative `G' ω y` at every point `y`, and `(ω, y) ↦ G ω y` is strongly measurable, then
`(ω, y) ↦ G' ω y` is strongly measurable, with values in any normed space. -/
theorem stronglyMeasurable_uncurry_of_hasDerivAt {G G' : α → 𝕜 → F}
    (hG : StronglyMeasurable (Function.uncurry G)) (h : ∀ ω y, HasDerivAt (G ω) (G' ω y) y) :
    StronglyMeasurable (Function.uncurry G') :=
  stronglyMeasurable_of_hasDerivAt_param (G := fun (p : α × 𝕜) s => G p.1 (p.2 + s)) (x := 0)
    (fun p => HasDerivAt.comp_const_add p.2 0
      (by simpa only [add_zero, Function.uncurry_def] using h p.1 p.2))
    fun s => hG.comp_measurable (g := fun p : α × 𝕜 => (p.1, p.2 + s)) (by fun_prop)

/-- The derivative of a differentiable function in a fixed direction is strongly measurable,
with values in any real normed space. -/
theorem stronglyMeasurable_fderiv_apply_of_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {f : E → F} (hf : Differentiable ℝ f) (w : E) :
    StronglyMeasurable fun x => fderiv ℝ f x w := by
  refine stronglyMeasurable_of_hasDerivAt_param (G := fun x (s : ℝ) => f (x + s • w)) (x := 0)
    (fun x => ?_) fun s => (hf.continuous.comp (continuous_add_const _)).stronglyMeasurable
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h := (hf (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [Function.comp_def, zero_smul, add_zero] using h

end MeasureTheory

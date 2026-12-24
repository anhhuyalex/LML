/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a quenched pressure under the integral sign

If the energies `E r ω a` depend on a real parameter `r` and a random environment `ω`, the
quenched pressure `r ↦ ∫ log ∫ exp (E r ω a) ∂μ ∂P` is differentiated in two stages. The inner
derivative, a Gibbs average, is `hasDerivAt_log_integral_exp_of_dominated`; this file proves the
outer stage once: `hasDerivAt_integral_log_integral_exp_of_dominated`. It supplies the measurability
bookkeeping and the call of Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace MeasureTheory

/-- **Derivative of a quenched pressure under the integral sign.** Let `E r ω a` be a jointly
measurable energy and `E' r ω a` a candidate `r`-derivative. If for almost every `ω` the log
partition function `r ↦ log ∫ exp (E r ω a) ∂μ` has derivative `∫ E' r ω a` against the Gibbs
measure `μ.tilted (E r ω)` for `r` in a neighbourhood `s` of `t`, these Gibbs averages are
dominated by an integrable `g`, and `log ∫ exp (E t ω a) ∂μ` is integrable at `t`, then
`r ↦ ∫ log ∫ exp (E r ω a) ∂μ ∂P` has at `t` the derivative `∫ ∫ E' t ω a ∂μ.tilted (E t ω) ∂P`.
Neither measure needs to be finite or nonzero, apart from `μ` being s-finite. -/
theorem hasDerivAt_integral_log_integral_exp_of_dominated {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} [SFinite μ]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r, Measurable fun p : Ω × α => E r p.1 p.2)
    (hE' : Measurable fun p : Ω × α => E' t p.1 p.2)
    (hlog : Integrable (fun ω => Real.log (∫ a, Real.exp (E t ω a) ∂μ)) P)
    {g : Ω → ℝ} (hg : Integrable g P)
    (hbound : ∀ᵐ ω ∂P, ∀ r ∈ s, |∫ a, E' r ω a ∂μ.tilted (E r ω)| ≤ g ω)
    (hinner : ∀ᵐ ω ∂P, ∀ r ∈ s, HasDerivAt (fun r' => Real.log (∫ a, Real.exp (E r' ω a) ∂μ))
      (∫ a, E' r ω a ∂μ.tilted (E r ω)) r) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ a, Real.exp (E r ω a) ∂μ) ∂P)
      (∫ ω, ∫ a, E' t ω a ∂μ.tilted (E t ω) ∂P) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) hs
    (Eventually.of_forall fun r => (Real.measurable_log.comp
      (Real.measurable_exp.comp (hE r)).stronglyMeasurable.integral_prod_right'.measurable
      ).aestronglyMeasurable) hlog
    (measurable_integral_tilted_dep (hE t) hE').aestronglyMeasurable
    (hbound.mono fun ω h r hr => by rw [Real.norm_eq_abs]; exact h r hr) hg
    (hinner.mono fun ω h r hr => h r hr)).2

end MeasureTheory

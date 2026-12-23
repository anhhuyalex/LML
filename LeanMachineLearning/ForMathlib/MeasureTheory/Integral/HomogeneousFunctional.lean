/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib

/-!
# Homogeneous functionals of a randomly rescaled variable

Let a functional `ψ` be homogeneous of degree `e` for a family of maps `δ c`. The mean of `ψ` at a
variable that is rescaled by an independent random factor `c` depends only on the moment
`∫ c ^ e`.

## Main declarations

* `ProbabilityTheory.lintegral_comp_eq_of_homogeneous`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **A homogeneous functional only sees one moment of a random scale.** Let `δ c` act on a space
`E`, and let `ψ` satisfy `ψ (δ c p) = c ^ e * ψ p`. If for almost every `ξ` the variable `X (ξ, ·)`
has the law of `δ (c ξ) V`, and `C ^ e = ∫ c ^ e`, then `ψ` has the same integral for `X` as for
`δ C V`. This is the induction step of the equalities in law for a tilted cascade. -/
theorem lintegral_comp_eq_of_homogeneous {T S E : Type*} [MeasurableSpace T]
    [MeasurableSpace S] [MeasurableSpace E] {μ : Measure T} [IsProbabilityMeasure μ]
    {κ : Measure S} [SFinite κ]
    {ψ : E → ℝ≥0∞} (hψ : Measurable ψ) {δ : ℝ≥0∞ → E → E} {e : ℝ}
    (hδ : ∀ c p, ψ (δ c p) = c ^ e * ψ p) {X : T × S → E} (hX : Measurable X) {V : S → E}
    (hV : Measurable V) {c : T → ℝ≥0∞} (hc : AEMeasurable c μ) {C : ℝ≥0∞}
    (hC : C ^ e = ∫⁻ ξ, c ξ ^ e ∂μ)
    (h : ∀ᵐ ξ ∂μ, IdentDistrib (fun s => X (ξ, s)) (fun s => δ (c ξ) (V s)) κ κ) :
    ∫⁻ p, ψ (X p) ∂μ.prod κ = ∫⁻ p, ψ (δ C (V p.2)) ∂μ.prod κ := by
  have hψV : Measurable fun s => ψ (V s) := hψ.comp hV
  simp_rw [hδ]
  rw [lintegral_prod (fun p => ψ (X p)) (hψ.comp hX).aemeasurable,
    lintegral_prod (fun p => C ^ e * ψ (V p.2))
      ((hψV.comp measurable_snd).const_mul _).aemeasurable]
  simp_rw [lintegral_const_mul _ hψV]
  rw [lintegral_const, measure_univ, mul_one, hC, ← lintegral_mul_const'' _ (hc.pow_const _)]
  refine lintegral_congr_ae (h.mono fun ξ hξ => ((hξ.comp hψ).lintegral_eq).trans ?_)
  simp only [Function.comp_def, hδ]
  exact lintegral_const_mul _ hψV

end ProbabilityTheory

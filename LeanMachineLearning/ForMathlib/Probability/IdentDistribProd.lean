/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.IdentDistrib

/-!
# Equivariant mixtures: invariance in law of `F (R, ξ)`

Let `R` be a random parameter and `ξ ~ γ` an independent noise.  Suppose a measurable map `φ` of
the parameter space leaves the law of `R` invariant, and that for almost every parameter `a`, the
law of `ρ (F (a, ξ))` equals the law of `F (φ a, ξ)`.  Then `ρ (F (R, ξ))` and `F (R, ξ)` have the
same law (`ProbabilityTheory.identDistrib_prod_comp_of_ae_map_eq`).  This is the mechanism by which
an exchangeable random covariance gives an exchangeable Gaussian array: `F` colors the noise with
the covariance, `φ` and `ρ` are the permutation actions on the covariance and on the array.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Y Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [MeasurableSpace Z]

/-- **Invariance in law of an equivariant mixture.** -/
theorem identDistrib_prod_comp_of_ae_map_eq {P : Measure Ω}
    {γ : Measure Ξ} [SFinite γ] {R : Ω → Y} (hR : Measurable R) {F : Y × Ξ → Z}
    (hF : Measurable F) {ρ : Z → Z} (hρ : Measurable ρ) {φ : Y → Y} (hφ : Measurable φ)
    (h1 : ∀ᵐ ω ∂P, γ.map (fun ξ => ρ (F (R ω, ξ))) = γ.map (fun ξ => F (φ (R ω), ξ)))
    (h2 : IdentDistrib (φ ∘ R) R P P) :
    IdentDistrib (fun z : Ω × Ξ => ρ (F (R z.1, z.2))) (fun z => F (R z.1, z.2))
      (P.prod γ) (P.prod γ) := by
  have hFR : Measurable fun z : Ω × Ξ => F (R z.1, z.2) :=
    hF.comp ((hR.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(hρ.comp hFR).aemeasurable, hFR.aemeasurable, ?_⟩
  ext S hS
  -- the law of a function of the pair is the mixture of its laws for a fixed first variable
  have key {K : Ω × Ξ → Z} (hK : Measurable K) :
      (P.prod γ).map K S = ∫⁻ ω, γ.map (fun ξ => K (ω, ξ)) S ∂P := by
    rw [Measure.map_apply hK hS, Measure.prod_apply (hK hS)]
    exact lintegral_congr fun ω => (Measure.map_apply (hK.comp measurable_prodMk_left) hS).symm
  have hg : Measurable fun a : Y => γ.map (fun ξ => F (a, ξ)) S := by
    have h : Measurable fun a : Y => γ (Prod.mk a ⁻¹' (F ⁻¹' S)) :=
      measurable_measure_prodMk_left (hF hS)
    convert h using 1
    exact funext fun a => Measure.map_apply (hF.comp measurable_prodMk_left) hS
  rw [key (K := fun z => ρ (F (R z.1, z.2))) (hρ.comp hFR), key hFR]
  exact (lintegral_congr_ae (h1.mono fun ω hω => congrArg (· S) hω)).trans
    (h2.comp hg).lintegral_eq

end ProbabilityTheory

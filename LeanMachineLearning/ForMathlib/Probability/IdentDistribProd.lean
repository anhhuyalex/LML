/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.HasLaw
public import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.IdentDistrib

/-!
# Equal laws on product spaces

Let `R` be a random parameter and `ξ ~ γ` an independent noise.  Suppose a map `φ` of
the parameter space leaves the law of `R` invariant, and that for almost every parameter `a`, the
law of `ρ (F (a, ξ))` equals the law of `F (φ a, ξ)`.  Then `ρ (F (R, ξ))` and `F (R, ξ)` have the
same law (`ProbabilityTheory.identDistrib_prod_comp_of_ae_map_eq`).  This is the mechanism by which
an exchangeable random covariance gives an exchangeable Gaussian array: `F` colors the noise with
the covariance, `φ` and `ρ` are the permutation actions on the covariance and on the array.

The second result is on sums of two independent parts: if each part can be replaced by another one
with the same law, then so can the sum (`ProbabilityTheory.IdentDistrib.add_prod`). The third one
gives the symmetries of a sum over independent variables
(`ProbabilityTheory.identDistrib_sum_comp_of_measurePreserving`).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Y Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [MeasurableSpace Z]

/-- **Invariance in law of an equivariant mixture.** -/
theorem identDistrib_prod_comp_of_ae_map_eq {P : Measure Ω}
    {γ : Measure Ξ} [SFinite γ] {R : Ω → Y} (hR : Measurable R) {F : Y × Ξ → Z}
    (hF : Measurable F) {ρ : Z → Z} (hρ : Measurable ρ) {φ : Y → Y}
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

/-- **Sums on a product space.** If `X` and `X'` have the same law under `P`, and `Y` and `Y'` have
the same law under `Q`, then `X z.1 + Y z.2` and `X' z.1 + Y' z.2` have the same law under
`P.prod Q`. -/
theorem IdentDistrib.add_prod {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] [Add E] [MeasurableAdd₂ E] {P : Measure Ω₁} {Q : Measure Ω₂}
    [SFinite Q] {X X' : Ω₁ → E} {Y Y' : Ω₂ → E} (hX : IdentDistrib X X' P P)
    (hY : IdentDistrib Y Y' Q Q) :
    IdentDistrib (fun z => X z.1 + Y z.2) (fun z => X' z.1 + Y' z.2) (P.prod Q) (P.prod Q) := by
  have h : IdentDistrib (fun z => (X z.1, Y z.2)) (fun z => (X' z.1, Y' z.2)) (P.prod Q)
      (P.prod Q) := by
    refine ⟨hX.aemeasurable_fst.comp_fst.prodMk hY.aemeasurable_fst.comp_snd,
      hX.aemeasurable_snd.comp_fst.prodMk hY.aemeasurable_snd.comp_snd, ?_⟩
    exact (Measure.map_prod_map_of_aemeasurable P Q hX.aemeasurable_fst
      hY.aemeasurable_fst).symm.trans ((congrArg₂ Measure.prod hX.map_eq hY.map_eq).trans
        (Measure.map_prod_map_of_aemeasurable P Q hX.aemeasurable_snd hY.aemeasurable_snd))
  exact h.comp measurable_add

/-- **A symmetry of a sum over independent variables.** Let `x a` be independent variables with the
laws `P a`, and let `T` be a map of the parameter `σ`. If `f a (T σ) x = f a σ (c a x)` for maps
`c a` that preserve the law `P a`, then the random functions `σ ↦ ∑ a, f a (T σ) (x a)` and
`σ ↦ ∑ a, f a σ (x a)` have the same law. -/
theorem identDistrib_sum_comp_of_measurePreserving {S K E : Type*} [Fintype K]
    [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {X : K → Type*}
    [∀ a, MeasurableSpace (X a)] {P : ∀ a, Measure (X a)} [∀ a, SigmaFinite (P a)]
    {f : ∀ a, S → X a → E} (hf : ∀ a σ, Measurable (f a σ)) {c : ∀ a, X a → X a}
    (hc : ∀ a, MeasurePreserving (c a) (P a) (P a)) {T : S → S}
    (hT : ∀ a σ x, f a (T σ) x = f a σ (c a x)) :
    IdentDistrib (fun (x : ∀ a, X a) σ => ∑ a, f a (T σ) (x a)) (fun x σ => ∑ a, f a σ (x a))
      (Measure.pi P) (Measure.pi P) := by
  simp only [hT]
  exact (measurePreserving_pi P P hc).identDistrib_comp (T := fun x σ => ∑ a, f a σ (x a))
    (measurable_pi_iff.2 fun σ => by fun_prop)

end ProbabilityTheory

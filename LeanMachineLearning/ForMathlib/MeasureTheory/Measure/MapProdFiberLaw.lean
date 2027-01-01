/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# A function whose fibre laws are constant is independent of the parameter

If `F : α × β → γ` has, for almost every parameter `a`, the same law `lam` under `B` of
`b ↦ F (a, b)`, then under the product measure `A ⊗ B` the pair `(a, F (a, b))` has the law
`A ⊗ lam`; hence `F` has law `lam` and is independent of the parameter `a`.  This is the
"conditionally standard Gaussian, hence independent" step (Talagrand, Lemma 1.7.6).  The version
`indepFun_fst_comp_of_measurePreserving` transports it along a measure preserving map into the
product, e.g. the split of the disorder of an `(N+1)`-spin system into old and new couplings.
`map_prodMk_prod_congr` is the general form: fibre laws that agree, possibly depending on `a`, give
equal joint laws. `map_prod_fst_eq_withDensity` is the form for fibre laws with densities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Mapping a product measure is the mixture of the maps of its right-hand fibres.
Only the right measure needs to be s-finite. -/
theorem map_prod_eq_bind_map (μ : Measure α) (ν : Measure β) [SFinite ν]
    {G : α × β → γ} (hG : Measurable G) :
    (μ.prod ν).map G = μ.bind (fun a => ν.map (fun b => G (a, b))) := by
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hG.aemeasurable]
  congr 1
  funext a
  exact Measure.map_map hG (measurable_const.prodMk measurable_id)

/-- If for `A`-a.e. `a` the random variables `F (a, ·)` under `B` and `G (a, ·)` under `C` have
the same law, then the pairs `(a, F (a, b))` and `(a, G (a, c))` have the same law. -/
theorem map_prodMk_prod_congr {δ : Type*} [MeasurableSpace δ] (A : Measure α) {B : Measure β}
    {C : Measure δ} [SFinite B] [SFinite C] {F : α × β → γ} {G : α × δ → γ} (hF : Measurable F)
    (hG : Measurable G)
    (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = C.map fun c => G (a, c)) :
    (A.prod B).map (fun w => (w.1, F w)) = (A.prod C).map fun w => (w.1, G w) := by
  ext s hs
  have hF' : Measurable fun w : α × β => (w.1, F w) := measurable_fst.prodMk hF
  have hG' : Measurable fun w : α × δ => (w.1, G w) := measurable_fst.prodMk hG
  rw [map_apply hF' hs, map_apply hG' hs, prod_apply (hF' hs), prod_apply (hG' hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  have hs' : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  have hFa : Measurable fun b => F (a, b) := hF.comp measurable_prodMk_left
  have hGa : Measurable fun c => G (a, c) := hG.comp measurable_prodMk_left
  have hx := congrArg (fun m : Measure γ => m (Prod.mk a ⁻¹' s)) ha
  rw [map_apply hFa hs', map_apply hGa hs'] at hx
  exact hx

/-- **Fibre laws with densities give a joint density.** If, for `A`-a.e. `a`, the law of
`b ↦ F (a, b)` under `B` has the density `D (a, ·)` with respect to `lam`, then `(a, F (a, b))` has
the density `D` with respect to `A ⊗ lam` under `A ⊗ B`. -/
theorem map_prod_fst_eq_withDensity (A : Measure α) (B : Measure β) [SFinite B]
    {lam : Measure γ} [SFinite lam] {F : α × β → γ} (hF : Measurable F) {D : α × γ → ENNReal}
    (hD : AEMeasurable D (A.prod lam))
    (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = lam.withDensity fun c => D (a, c)) :
    (A.prod B).map (fun w => (w.1, F w)) = (A.prod lam).withDensity D := by
  ext s hs
  have hF' : Measurable fun w : α × β => (w.1, F w) := measurable_fst.prodMk hF
  rw [map_apply hF' hs, prod_apply (hF' hs), withDensity_prod_apply hD hs]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  have hs' : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  have hx := congrArg (fun m : Measure γ => m (Prod.mk a ⁻¹' s)) ha
  rw [map_apply (by fun_prop) hs', withDensity_apply _ hs'] at hx
  exact hx

/-- **Constant fibre law ⟹ product law.**  If, for `A`-a.e. `a`, the law of `b ↦ F (a, b)` under
`B` is `lam`, then `(a, F (a, b))` has the law `A ⊗ lam` under `A ⊗ B`. -/
theorem map_prod_fst_eq_prod (A : Measure α) (B : Measure β) [SFinite B]
    {lam : Measure γ} [SFinite lam] {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = lam) :
    (A.prod B).map (fun w => (w.1, F w)) = A.prod lam := by
  simpa only [withDensity_one] using map_prod_fst_eq_withDensity A B hF (D := 1)
    measurable_one.aemeasurable (h.mono fun a ha => ha.trans withDensity_one.symm)

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace Ω]

/-- If the fibre laws `B.map (F (a, ·))` equal `lam` for `A`-a.e. `a`, with `A` and `B` probability
measures, then `lam` is a probability measure. -/
theorem isProbabilityMeasure_of_ae_map_eq (A : Measure α) (B : Measure β) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] {lam : Measure γ} {F : α × β → γ}
    (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = lam) : IsProbabilityMeasure lam := by
  obtain ⟨a, ha⟩ := h.exists
  rw [← ha]
  infer_instance

/-- A function of `(a, b)` whose law in `b` is the same measure `lam` for a.e. `a` is
independent of `a` under `A ⊗ B`, and has law `lam`. (`lam` is then automatically a probability
measure, `isProbabilityMeasure_of_ae_map_eq`.) -/
theorem indepFun_fst_of_ae_map_eq (A : Measure α) (B : Measure β) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] {lam : Measure γ} {F : α × β → γ}
    (hF : Measurable F) (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = lam) :
    IndepFun (fun w : α × β => w.1) F (A.prod B) ∧ (A.prod B).map F = lam := by
  have := isProbabilityMeasure_of_ae_map_eq A B h
  have hpair := Measure.map_prod_fst_eq_prod A B hF h
  have hmap : (A.prod B).map F = lam := by
    have : (A.prod B).map F = ((A.prod B).map (fun w => (w.1, F w))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk hF)]; rfl
    rw [this, hpair, Measure.map_snd_prod]; simp
  refine ⟨?_, hmap⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hF.aemeasurable, hpair,
    hmap, Measure.map_fst_prod]
  simp

/-- **Transport along a measure preserving map.**  If `e : Ω → α × β` carries `P` to `A ⊗ B` and
`b ↦ F (a, b)` has the law `lam` for a.e. `a`, then `F ∘ e` has law `lam` under `P` and is
independent of the first component of `e`. (`P` and `lam` are then automatically probability
measures.) -/
theorem indepFun_fst_comp_of_measurePreserving {P : Measure Ω}
    {A : Measure α} {B : Measure β} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    {lam : Measure γ} {e : Ω → α × β}
    (he : MeasurePreserving e P (A.prod B)) {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ a ∂A, B.map (fun b => F (a, b)) = lam) :
    IndepFun (fun ω => (e ω).1) (fun ω => F (e ω)) P ∧ P.map (fun ω => F (e ω)) = lam := by
  have : IsProbabilityMeasure (P.map e) := by rw [he.map_eq]; infer_instance
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map he.measurable.aemeasurable
  have := isProbabilityMeasure_of_ae_map_eq A B h
  obtain ⟨hind, hlaw⟩ := indepFun_fst_of_ae_map_eq A B hF h
  have h1 : AEMeasurable (fun ω => (e ω).1) P := (measurable_fst.comp he.measurable).aemeasurable
  have h2 : AEMeasurable (fun ω => F (e ω)) P := (hF.comp he.measurable).aemeasurable
  have hmap : P.map (fun ω => F (e ω)) = lam := by
    rw [← hlaw, ← he.map_eq, Measure.map_map hF he.measurable]; rfl
  refine ⟨?_, hmap⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map h1 h2, hmap]
  have hG : Measurable fun w : α × β => (w.1, F w) := measurable_fst.prodMk hF
  have e1 : P.map (fun ω => ((e ω).1, F (e ω))) = (A.prod B).map (fun w => (w.1, F w)) := by
    rw [← he.map_eq, Measure.map_map hG he.measurable]; rfl
  have e2 : P.map (fun ω => (e ω).1) = A := by
    have : (A.prod B).map Prod.fst = A := by rw [Measure.map_fst_prod]; simp
    rw [← this, ← he.map_eq, Measure.map_map measurable_fst he.measurable]; rfl
  rw [e1, e2, Measure.map_prod_fst_eq_prod A B hF h]

end ProbabilityTheory

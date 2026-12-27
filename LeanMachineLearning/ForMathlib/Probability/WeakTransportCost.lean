/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.OptimalTransport.Kernel
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Weak transport costs

A coupling of `μ` and `ν` with first marginal `μ` is a Markov kernel `κ` with `κ ∘ₘ μ = ν`. In a
*weak transport cost* the price of moving the mass at `x` depends on the whole law `κ x` of its
destination:
`weakTransportCost C μ ν = inf ∫⁻ x, C x (κ x) ∂μ`.
The cost `C x ρ = ∫⁻ y, c (x, y) ∂ρ` is the usual transport cost, and `C x ρ = ρ {y | y ≠ x} ^ 2`
gives Marton's asymmetric distance.

## Main results

* `ProbabilityTheory.weakTransportCost`: the weak transport cost.
* `ProbabilityTheory.weakTransportCost_map_le`: invariance under measurable equivalences.
* `ProbabilityTheory.exists_kernel_weakTransportCost_le`: measurable selection of almost optimal
  kernels.

## References

* R. van Handel, *Probability in High Dimension*, Proposition 4.27.
* N. Gozlan, C. Roberto, P.-M. Samson and P. Tetali, *Kantorovich duality for general transport
  costs and applications*, J. Funct. Anal. 273 (2017).
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace ProbabilityTheory

section Basic

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y']

/-- The **weak transport cost** from `μ` to `ν`: the infimum of `∫⁻ x, C x (κ x) ∂μ` over the Markov
kernels `κ` which send `μ` to `ν`. The cost `C x ρ` of spreading a unit mass at `x` according to `ρ`
need not be linear in `ρ`. -/
noncomputable def weakTransportCost (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    ℝ≥0∞ :=
  ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν), ∫⁻ x, C x (κ x) ∂μ

/-- The weak transport cost as an infimum over Markov kernels. -/
theorem weakTransportCost_def (C : X → Measure Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    weakTransportCost C μ ν = ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ) (_ : κ ∘ₘ μ = ν),
      ∫⁻ x, C x (κ x) ∂μ :=
  (rfl)

/-- Every Markov kernel from `μ` to `ν` bounds the weak transport cost. -/
theorem weakTransportCost_le {C : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    (κ : Kernel X Y) [hκ : IsMarkovKernel κ] (h : κ ∘ₘ μ = ν) :
    weakTransportCost C μ ν ≤ ∫⁻ x, C x (κ x) ∂μ :=
  iInf₂_le_of_le κ hκ (iInf_le _ h)

/-- A weak transport cost below `b` is realized by a kernel of cost below `b`. -/
theorem weakTransportCost_lt_iff {C : X → Measure Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
    {b : ℝ≥0∞} : weakTransportCost C μ ν < b ↔
      ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧ ∫⁻ x, C x (κ x) ∂μ < b := by
  simp only [weakTransportCost, iInf_lt_iff, exists_prop]

/-- Weak transport costs along measurable equivalences. -/
theorem weakTransportCost_map_le (C : X' → Measure Y' → ℝ≥0∞) (e : X ≃ᵐ X') (f : Y ≃ᵐ Y')
    (μ : Measure X) (ν : Measure Y) :
    weakTransportCost C (μ.map e) (ν.map f) ≤
      weakTransportCost (fun x ρ => C (e x) (ρ.map f)) μ ν := by
  refine le_iInf₂ fun κ hκ => le_iInf fun h => ?_
  have hκ' : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map _ f.measurable
  refine (weakTransportCost_le ((κ.map f).comap e.symm e.symm.measurable) ?_).trans_eq ?_
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable, lintegral_map_equiv,
      lintegral_map_equiv, ← h]
    rw [Measure.lintegral_bind (f := fun y => g (f y)) (Kernel.aemeasurable _)
      (hg.comp f.measurable).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.map_apply _ f.measurable,
      lintegral_map_equiv]
  · rw [lintegral_map_equiv]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, e.symm_apply_apply, Kernel.map_apply _ f.measurable]

/-- A cost which is measurable on probability measures can be evaluated along a Markov kernel. -/
theorem measurable_cost_kernel {W : Type*} [MeasurableSpace W] {C : X → Measure Y → ℝ≥0∞}
    (hC : Measurable fun q : X × ProbabilityMeasure Y => C q.1 q.2.toMeasure) {f : W → X}
    (hf : Measurable f) (κ : Kernel W Y) [IsMarkovKernel κ] :
    Measurable fun w => C (f w) (κ w) :=
  hC.comp (f := fun w => (f w, (⟨κ w, inferInstance⟩ : ProbabilityMeasure Y)))
    (hf.prodMk κ.measurable.subtype_mk)

end Basic

section Selection

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z]

/-- The weak cost of a coupling, as a function of the coupling, through the conditional kernel of
the identity kernel on couplings. -/
private lemma measurable_lintegral_condKernel_val {C : Y → Measure Z → ℝ≥0∞}
    (hC : Measurable fun q : Y × ProbabilityMeasure Z => C q.1 q.2.toMeasure)
    (K : Kernel (ProbabilityMeasure (Y × Z)) (Y × Z)) [IsMarkovKernel K] :
    Measurable fun p => ∫⁻ y, C y (K.condKernel (p, y)) ∂(K.fst p) :=
  Measurable.lintegral_kernel_prod_right' (κ := K.fst)
    (f := fun q : ProbabilityMeasure (Y × Z) × Y => C q.2 (K.condKernel q))
    (measurable_cost_kernel hC measurable_snd K.condKernel)

omit [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] in
/-- A weak transport cost at most `b` is realized by a kernel up to an additive error. -/
private lemma exists_kernel_lintegral_le_add {C : Y → Measure Z → ℝ≥0∞} {μ : Measure Y}
    [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν] {b ε : ℝ≥0∞}
    (h : weakTransportCost C μ ν ≤ b) (hε : 0 < ε) :
    ∃ η : Kernel Y Z, IsMarkovKernel η ∧ η ∘ₘ μ = ν ∧ ∫⁻ y, C y (η y) ∂μ ≤ b + ε := by
  rcases eq_or_ne b ∞ with rfl | htop
  · exact ⟨Kernel.const _ ν, inferInstance, by simp, by simp⟩
  · obtain ⟨η, hη, hmarg, hlt⟩ :=
      weakTransportCost_lt_iff.1 (h.trans_lt (ENNReal.lt_add_right htop hε.ne'))
    exact ⟨η, hη, hmarg, hlt.le⟩

/-- Measurable selection of almost optimal kernels: if the weak transport cost from `κ₁ a` to
`κ₂ a` is at most `b a` for every `a`, then one kernel on the product does this for almost every
`a`, up to an additive error. -/
theorem exists_kernel_weakTransportCost_le {C : Y → Measure Z → ℝ≥0∞}
    (hC : Measurable fun q : Y × ProbabilityMeasure Z => C q.1 q.2.toMeasure)
    (κ₁ : Kernel A Y) (κ₂ : Kernel A Z)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {ρ : Measure A} [SFinite ρ] {b : A → ℝ≥0∞}
    (hb : Measurable b) (h : ∀ a, weakTransportCost C (κ₁ a) (κ₂ a) ≤ b a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ η : Kernel (A × Y) Z, IsMarkovKernel η ∧ ∀ᵐ a ∂ρ,
      η.sectR a ∘ₘ κ₁ a = κ₂ a ∧ ∫⁻ y, C y (η (a, y)) ∂κ₁ a ≤ b a + ε := by
  let K : Kernel (ProbabilityMeasure (Y × Z)) (Y × Z) :=
    ⟨fun p => p.toMeasure, measurable_subtypeVal⟩
  have hK : IsMarkovKernel K := ⟨fun p => inferInstanceAs (IsProbabilityMeasure p.toMeasure)⟩
  let J := fun p => ∫⁻ y, C y (K.condKernel (p, y)) ∂(K.fst p)
  have hJ (p : ProbabilityMeasure (Y × Z)) (η : Kernel Y Z) [IsMarkovKernel η]
      (hη : p.toMeasure = p.toMeasure.fst ⊗ₘ η) :
      J p = ∫⁻ y, C y (η y) ∂p.toMeasure.fst := by
    have h1 := Kernel.condKernel_apply_eq_condKernel K p
    have h2 := eq_condKernel_of_measure_eq_compProd η hη
    simp only [J]
    rw [Kernel.fst_apply] at h1 ⊢
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
    rfl
  let R := fun a (π : Measure (Y × Z)) => ∃ p : ProbabilityMeasure (Y × Z),
    p.toMeasure = π ∧ J p ≤ b a + ε
  have hR : MeasurableSet {q : A × ProbabilityMeasure (Y × Z) | R q.1 q.2.toMeasure} := by
    have : {q : A × ProbabilityMeasure (Y × Z) | R q.1 q.2.toMeasure} =
        {q | J q.2 ≤ b q.1 + ε} := by
      ext q
      refine ⟨fun ⟨p, hp, hle⟩ => ?_, fun hle => ⟨q.2, rfl, hle⟩⟩
      rwa [show p = q.2 from Subtype.ext hp] at hle
    rw [this]
    exact measurableSet_le ((measurable_lintegral_condKernel_val hC K).comp measurable_snd)
      ((hb.comp measurable_fst).add measurable_const)
  obtain ⟨ξ, hξ, hsel⟩ := κ₁.exists_ae_isCoupling_and κ₂ (μ := ρ) hR (.of_forall fun a => by
    obtain ⟨η, hη, hmarg, hcost⟩ := exists_kernel_lintegral_le_add (h a) hε
    let p : ProbabilityMeasure (Y × Z) := ⟨κ₁ a ⊗ₘ η, inferInstance⟩
    have hp : p.toMeasure = κ₁ a ⊗ₘ η := rfl
    refine ⟨κ₁ a ⊗ₘ η, ⟨Measure.fst_compProd _ _, (Measure.snd_compProd _ _).trans hmarg⟩,
      p, hp, ?_⟩
    rw [hJ p η (by rw [hp, Measure.fst_compProd]), hp, Measure.fst_compProd]
    exact hcost)
  refine ⟨ξ.condKernel, inferInstance, hsel.mono fun a ⟨hπ, p, hp, hcost⟩ => ?_⟩
  have hfst : (ξ a).fst = κ₁ a := hπ.fst_eq
  have hdis : ξ a = (ξ a).fst ⊗ₘ ξ.condKernel.sectR a := by
    conv_lhs => rw [← (ξ a).disintegrate (ξ a).condKernel]
    have hae := Kernel.condKernel_apply_eq_condKernel ξ a
    rw [Kernel.fst_apply] at hae
    exact Measure.compProd_congr (hae.mono fun y hy => hy.symm)
  constructor
  · rw [← hfst, ← Measure.snd_compProd, ← hdis]
    exact hπ.snd_eq
  · rw [hJ p (ξ.condKernel.sectR a) (by rw [hp]; exact hdis), hp, hfst] at hcost
    exact hcost

end Selection

end ProbabilityTheory

end

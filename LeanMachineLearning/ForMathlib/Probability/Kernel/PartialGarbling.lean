/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.WithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointUnion
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Kernels that garble an observation, or keep it

An observation `y` with the density `p` with respect to `ν` is replaced by a random variable `w`
with the density `g · y` given `y`. Then `w` has the density `∫ g w y p y dν(y)`. In a second
construction, the observation is kept with probability `1 - ε`, and it is replaced with probability
`ε`. Both are Markov kernels that do not depend on `p`. So if `p` depends on a parameter, then the
new observation contains at most as much information on the parameter as the old one.

## Main results

* `ProbabilityTheory.exists_kernel_comp_withDensity_eq`: the kernel with a given density.
* `ProbabilityTheory.exists_kernel_comp_eq_add`: keep the observation, or apply another kernel.
* `ProbabilityTheory.partialGarblingDensity`: the density of an observation that is kept with
  probability `1 - ε` and garbled with probability `ε`.
* `ProbabilityTheory.exists_kernel_comp_withDensity_eq_partialGarblingDensity`: the kernel for it.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]

/-- **The Markov kernel with the density `g`.** Here `∫ g w y dρ(w) = 1` for every `y`. It maps the
law with the density `p` to the law with the density `∫ g w y p y dν(y)`. -/
theorem exists_kernel_comp_withDensity_eq {ν : Measure Y} [SFinite ν] {ρ : Measure W} [SFinite ρ]
    {g : W → Y → ℝ} (hg : Measurable (Function.uncurry g)) (hg0 : ∀ w y, 0 ≤ g w y)
    (hg1 : ∀ y, ∫ w, g w y ∂ρ = 1) :
    ∃ η : Kernel Y W, IsMarkovKernel η ∧ ∀ p : Y → ℝ, Measurable p → (∀ y, 0 ≤ p y) →
      (∀ w, Integrable (fun y => g w y * p y) ν) →
        η ∘ₘ ν.withDensity (fun y => ENNReal.ofReal (p y)) =
          ρ.withDensity fun w => ENNReal.ofReal (∫ y, g w y * p y ∂ν) := by
  have hm : Measurable (Function.uncurry fun y w => ENNReal.ofReal (g w y)) :=
    (hg.comp measurable_swap).ennreal_ofReal
  have hη (y : Y) : (Kernel.const Y ρ).withDensity (fun y w => ENNReal.ofReal (g w y)) y =
      ρ.withDensity fun w => ENNReal.ofReal (g w y) := by
    rw [Kernel.withDensity_apply _ hm, Kernel.const_apply]
  refine ⟨(Kernel.const Y ρ).withDensity fun y w => ENNReal.ofReal (g w y), ⟨fun y => ?_⟩,
    fun p hp hp0 hi => ?_⟩
  · rw [hη]
    exact TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
      (.of_forall fun w => hg0 w y) (hg1 y)
  · ext s hs
    have hsm : Measurable fun y => ∫⁻ w in s, ENNReal.ofReal (g w y) ∂ρ :=
      hm.lintegral_prod_right'
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), withDensity_apply _ hs]
    simp only [hη, withDensity_apply _ hs]
    rw [lintegral_withDensity_eq_lintegral_mul _ hp.ennreal_ofReal hsm]
    calc _ = ∫⁻ y, ∫⁻ w in s, ENNReal.ofReal (g w y * p y) ∂ρ ∂ν := by
          refine lintegral_congr fun y => ?_
          simp only [Pi.mul_apply, ENNReal.ofReal_mul (hg0 _ y)]
          have hgy : Measurable fun w => g w y := hg.comp measurable_prodMk_right
          rw [lintegral_mul_const _ hgy.ennreal_ofReal, mul_comm]
      _ = ∫⁻ w in s, ∫⁻ y, ENNReal.ofReal (g w y * p y) ∂ν ∂ρ :=
          lintegral_lintegral_swap ((hg.comp measurable_swap).mul
            (hp.comp measurable_fst)).ennreal_ofReal.aemeasurable
      _ = _ := lintegral_congr fun w => (ofReal_integral_eq_lintegral_ofReal (hi w)
          (.of_forall fun y => mul_nonneg (hg0 w y) (hp0 y))).symm

/-- **Keep the observation or replace it.** With probability `1 - ε` the kernel returns the
observation, and with probability `ε` it applies the kernel `η`. The two cases are kept apart by the
disjoint union. -/
theorem exists_kernel_comp_eq_add (η : Kernel Y W) [IsMarkovKernel η] {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    ∃ κ : Kernel Y (Y ⊕ W), IsMarkovKernel κ ∧ ∀ P : Measure Y, κ ∘ₘ P =
      ENNReal.ofReal (1 - ε) • P.map Sum.inl + ENNReal.ofReal ε • (η ∘ₘ P).map Sum.inr := by
  have hl (y : Y) {s : Set (Y ⊕ W)} (hs : MeasurableSet s) :
      ((Measure.dirac y).map Sum.inl : Measure (Y ⊕ W)) s =
        (Sum.inl ⁻¹' s).indicator 1 y := by
    rw [Measure.map_apply measurable_inl hs, Measure.dirac_apply' _ (measurable_inl hs)]
  have hr (y : Y) {s : Set (Y ⊕ W)} (hs : MeasurableSet s) :
      ((η y).map Sum.inr : Measure (Y ⊕ W)) s = η y (Sum.inr ⁻¹' s) :=
    Measure.map_apply measurable_inr hs
  let κ : Kernel Y (Y ⊕ W) := ⟨fun y => ENNReal.ofReal (1 - ε) • (Measure.dirac y).map Sum.inl +
    ENNReal.ofReal ε • (η y).map Sum.inr, Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [add_apply, smul_apply, smul_eq_mul, hl _ hs, hr _ hs]
      exact ((measurable_one.indicator (measurable_inl hs)).const_mul _).add
        ((η.measurable_coe (measurable_inr hs)).const_mul _)⟩
  have hκ (y : Y) {s : Set (Y ⊕ W)} (hs : MeasurableSet s) : κ y s = ENNReal.ofReal (1 - ε) *
      (Sum.inl ⁻¹' s).indicator 1 y + ENNReal.ofReal ε * η y (Sum.inr ⁻¹' s) := by
    rw [← hl y hs, ← hr y hs]
    rfl
  refine ⟨κ, ⟨fun y => ⟨?_⟩⟩, fun P => ?_⟩
  · rw [hκ y .univ]
    simp [← ENNReal.ofReal_add (sub_nonneg.2 hε.2) hε.1]
  · ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp only [hκ _ hs, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs]
    have h1 := (measurable_one (α := ENNReal)).indicator (measurable_inl (β := W) hs)
    rw [lintegral_add_left (h1.const_mul _), lintegral_const_mul _ h1,
      lintegral_const_mul _ (η.measurable_coe (measurable_inr hs))]
    rw [lintegral_indicator_one (measurable_inl hs),
      Measure.bind_apply (measurable_inr hs) η.aemeasurable]

/-- The density of an observation that is kept with probability `1 - ε` and garbled with probability
`ε`. The observation has the density `p` with respect to `ν`, and the garbled observation has the
density `g · y` given the observation `y`. -/
noncomputable def partialGarblingDensity (ν : Measure Y) (ε : ℝ) (g : W → Y → ℝ) (p : Y → ℝ) :
    Y ⊕ W → ℝ :=
  Sum.elim (fun y => (1 - ε) * p y) fun w => ε * ∫ y, g w y * p y ∂ν

omit [MeasurableSpace W] in
theorem partialGarblingDensity_def (ν : Measure Y) (ε : ℝ) (g : W → Y → ℝ) (p : Y → ℝ) :
    partialGarblingDensity ν ε g p =
      Sum.elim (fun y => (1 - ε) * p y) fun w => ε * ∫ y, g w y * p y ∂ν := by
  rfl

/-- **Keep an observation with a density, or garble it.** With probability `1 - ε` the observation
`y` is kept, and with probability `ε` it is replaced by a random variable with the density `g · y`.
A Markov kernel that does not depend on the density `p` of the observation gives this law. -/
theorem exists_kernel_comp_withDensity_eq_partialGarblingDensity {ν : Measure Y} [SFinite ν]
    {ρ : Measure W} [SFinite ρ] {g : W → Y → ℝ} (hg : Measurable (Function.uncurry g))
    (hg0 : ∀ w y, 0 ≤ g w y) (hg1 : ∀ y, ∫ w, g w y ∂ρ = 1) {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    ∃ κ : Kernel Y (Y ⊕ W), IsMarkovKernel κ ∧ ∀ p : Y → ℝ, Measurable p → (∀ y, 0 ≤ p y) →
      (∀ w, Integrable (fun y => g w y * p y) ν) →
        κ ∘ₘ ν.withDensity (fun y => ENNReal.ofReal (p y)) =
          (ν.map Sum.inl + ρ.map Sum.inr).withDensity fun z =>
            ENNReal.ofReal (partialGarblingDensity ν ε g p z) := by
  obtain ⟨η, hη, hηp⟩ := exists_kernel_comp_withDensity_eq (ν := ν) hg hg0 hg1
  obtain ⟨κ, hκ, hκP⟩ := exists_kernel_comp_eq_add η hε
  refine ⟨κ, hκ, fun p hp hp0 hi => ?_⟩
  rw [hκP, hηp p hp hp0 hi, withDensity_map_inl_add_map_inr]
  simp only [partialGarblingDensity_def, Sum.elim_inl, Sum.elim_inr,
    ENNReal.ofReal_mul (sub_nonneg.2 hε.2), ENNReal.ofReal_mul hε.1]
  have h1 := withDensity_smul (μ := ν) (ENNReal.ofReal (1 - ε)) hp.ennreal_ofReal
  have h2 := withDensity_smul (μ := ρ) (ENNReal.ofReal ε) (StronglyMeasurable.integral_prod_right'
    (ν := ν) (hg.mul (hp.comp measurable_snd)).stronglyMeasurable).measurable.ennreal_ofReal
  rw [← Measure.map_smul (hf := measurable_inl.aemeasurable),
    ← Measure.map_smul (hf := measurable_inr.aemeasurable)]
  exact congrArg₂ (fun P Q => P.map Sum.inl + Q.map Sum.inr) h1.symm h2.symm

end ProbabilityTheory

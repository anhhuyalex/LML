/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Lp functions with respect to a composition of kernels and measures

Also: Fubini's theorem when the inner measure is a random measure indexed by the first factor
(`integral_prod_integral_eq_integral_integral_integral`).
-/

@[expose] public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

lemma AEStronglyMeasurable.ae_of_comp {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [TopologicalSpace E] {κ : Kernel α β} {μ : Measure α} {f : β → E}
    (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable f (κ x) := by
  obtain ⟨g, hg, hfg⟩ := hf
  filter_upwards [Measure.ae_ae_of_ae_comp hfg] with x hx using ⟨g, hg, hx⟩

/-- **Tower property for the composition of a measure and a kernel.** If `f` is integrable for
`κ ∘ₘ μ`, then `∫ f d(κ ∘ₘ μ) = ∫ a, ∫ f d(κ a) dμ`. This is `Kernel.integral_comp` for the
constant kernel `Kernel.const Unit μ`.

The statement and proof are by Matteo Cipollina, from `Measure.integral_comp` in the
`gibbs-measure` library of Yaël Dillies and collaborators
(<https://github.com/YaelDillies/gibbs-measure>, file `GibbsMeasure/Mathlib/Probability/Kernel/
Composition/IntegralCompProd.lean`, pull request 31, Apache 2.0). -/
protected lemma Measure.integral_comp {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {κ : Kernel α β} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : β → E} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, ∫ b, f b ∂(κ a) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa [Kernel.const_apply] using Kernel.integral_comp hf

protected lemma Measure.memLp_comp_iff
    {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E]
    {κ : Kernel α β} {μ : Measure α} {f : β → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    MemLp f p (κ ∘ₘ μ)
      ↔ (∀ᵐ x ∂μ, MemLp f p (κ x)) ∧ Integrable (fun x ↦ ∫ y, ‖f y‖ ^ p.toReal ∂κ x) μ := by
  rw [← integrable_norm_rpow_iff (by fun_prop) hp0 hp_top, Measure.integrable_comp_iff]
  swap; · exact (hf.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
  congr! 1
  · suffices ∀ᵐ x ∂μ, Integrable (fun x ↦ ‖f x‖ ^ p.toReal) (κ x) ↔ MemLp f p (κ x) by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        <;> filter_upwards [h, this] with x hx h_iff
      · rwa [h_iff] at hx
      · rwa [← h_iff] at hx
    filter_upwards [hf.ae_of_comp] with ω hω
    rw [integrable_norm_rpow_iff hω hp0 hp_top]
  · congr! 4 with y
    simp only [Real.norm_eq_abs, abs_eq_self]
    positivity

/-- **Fubini under a random measure of the first factor.** Integrate a bounded jointly measurable
`F x y` against a random probability measure `G a` in `y`, and then against a product `P ⊗ ν` in
`(a, x)`. The result is the iterated integral, first over `y`, then over `x`, then over `a`. -/
theorem integral_prod_integral_eq_integral_integral_integral {A X Y E : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure A} {ν : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure ν]
    {G : A → Measure Y} [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {F : X → Y → E}
    (hF : StronglyMeasurable (Function.uncurry F)) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ∫ z, ∫ y, F z.2 y ∂G z.1 ∂(P.prod ν) = ∫ a, ∫ x, ∫ y, F x y ∂G a ∂ν ∂P := by
  let κ : Kernel (A × X) Y := ⟨fun z => G z.1, hG.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun z => show IsProbabilityMeasure (G z.1) from inferInstance⟩
  have hm : StronglyMeasurable fun w : (A × X) × Y => F w.1.2 w.2 :=
    hF.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine integral_prod _ (Integrable.of_bound
    (hm.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable C (.of_forall fun z => ?_))
  exact (norm_integral_le_of_norm_le_const (.of_forall fun y => hC _ y)).trans (by simp)

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Independent blocks of coordinates under an averaged Gibbs measure

If the state space is a product of two blocks, the energy is a sum of a function of the first block
and a function of the second block, and the two functions depend on independent parts of the
disorder, then observables of the two blocks are uncorrelated under the averaged replica measure.
`integral_integral_pi_tilted_eq_mul_of_measurePreserving` gives the two factors as averages for the
two blocks; here they are averages for the whole system.
-/

public section

namespace MeasureTheory

/-- **Independent blocks.** Let `e` split a state into two blocks and let `Φ` split the disorder
into two independent parts. If the energy is the sum of a function of the first parts and a
function of the second parts, then the average of `F(first blocks) * G(second blocks)` over
finitely many replicas and over the disorder is the product of the two averages. -/
theorem integral_integral_pi_tilted_mul_eq_mul_of_measurePreserving
    {𝕜 Ω Z₁ Z₂ α β γ I : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Z₁]
    [MeasurableSpace Z₂] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {η₁ : Measure Z₁} {η₂ : Measure Z₂} [SFinite η₁]
    [SFinite η₂] {Φ : Ω → Z₁ × Z₂} (hΦ : MeasurePreserving Φ P (η₁.prod η₂))
    {μ : Measure α} {μ₁ : Measure β} {μ₂ : Measure γ} [SigmaFinite μ₁] [SigmaFinite μ₂]
    {e : α ≃ᵐ β × γ} (he : MeasurePreserving e μ (μ₁.prod μ₂))
    {E : Ω → α → ℝ} (hμ : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {E₁ : Z₁ → β → ℝ} (hE₁ : Measurable fun p : Z₁ × β => E₁ p.1 p.2)
    {E₂ : Z₂ → γ → ℝ} (hE₂ : Measurable fun p : Z₂ × γ => E₂ p.1 p.2)
    (hE : ∀ ω x, E ω x = E₁ (Φ ω).1 (e x).1 + E₂ (Φ ω).2 (e x).2)
    {F : (I → β) → 𝕜} (hF : StronglyMeasurable F) {G : (I → γ) → 𝕜} (hG : StronglyMeasurable G) :
    (∫ ω, ∫ σ : I → α, F (fun i => (e (σ i)).1) * G (fun i => (e (σ i)).2)
      ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P) =
    (∫ ω, ∫ σ : I → α, F (fun i => (e (σ i)).1) ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P) *
      ∫ ω, ∫ σ : I → α, G (fun i => (e (σ i)).2)
        ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P := by
  have key {F : (I → β) → 𝕜} (hF : StronglyMeasurable F) {G : (I → γ) → 𝕜}
      (hG : StronglyMeasurable G) :=
    integral_integral_pi_tilted_eq_mul_of_measurePreserving P η₁ η₂ hΦ μ μ₁ μ₂ e he E E₁ E₂ hE F G
      (stronglyMeasurable_integral_pi_tilted hE₁
        (hF.comp_measurable measurable_snd)).aestronglyMeasurable
      (stronglyMeasurable_integral_pi_tilted hE₂
        (hG.comp_measurable measurable_snd)).aestronglyMeasurable
  -- the same factorization with `1` in place of `F`, of `G`, and of both
  have hF1 := key hF (G := fun _ => 1) stronglyMeasurable_const
  have h1G := key (F := fun _ => 1) stronglyMeasurable_const hG
  have h11 := key (F := fun _ => 1) stronglyMeasurable_const (G := fun _ => 1)
    stronglyMeasurable_const
  simp only [mul_one, one_mul] at hF1 h1G h11
  have hone : ∫ ω, ∫ _ : I → α, (1 : 𝕜) ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P = 1 := by
    simp only [integral_const, probReal_univ, one_smul]
  have hmul {a b c d : 𝕜} (h : c * d = 1) : a * b = a * d * (c * b) := by
    linear_combination -(a * b) * h
  rw [key hF hG, hF1, h1G]
  exact hmul (h11.symm.trans hone)

end MeasureTheory

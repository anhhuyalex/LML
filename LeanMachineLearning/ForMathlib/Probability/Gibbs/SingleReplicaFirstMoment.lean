/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment

/-!
# First moment against second moment for a single Gibbs state

* `MeasureTheory.integral_integral_tilted_abs_le_sqrt`: the environment-averaged Gibbs average of
  `|G|` is at most the square root of that of `G²`, for one replica.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- **First moment against second moment for one Gibbs state.** For a jointly measurable energy
`E` with probability Gibbs laws `μ.tilted (E ω)`, a probability law `P` on the environment and a
bounded jointly measurable observable `G`, `∫ ∫ |G| ≤ (∫ ∫ G²)^{1/2}`. This is the case of a
one-point replica index of `integral_integral_pi_tilted_abs_le_sqrt`. -/
theorem integral_integral_tilted_abs_le_sqrt {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → α → ℝ}
    (hG : Measurable fun p : Ω × α => G p.1 p.2) {C : ℝ} (hGb : ∀ ω a, |G ω a| ≤ C) :
    ∫ ω, ∫ a, |G ω a| ∂(μ.tilted (E ω)) ∂P ≤
      √(∫ ω, ∫ a, G ω a ^ 2 ∂(μ.tilted (E ω)) ∂P) := by
  have h := integral_integral_pi_tilted_abs_le_sqrt (ι := Unit) (μ := μ) hE hprob (P := P)
    (G := fun ω σ => G ω (σ default))
    (hG.comp (measurable_fst.prodMk ((measurable_pi_apply default).comp measurable_snd)))
    (C := C) fun ω σ => hGb ω _
  have h1 (ω : Ω) : ∫ σ : Unit → α, |G ω (σ default)|
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) = ∫ a, |G ω a| ∂(μ.tilted (E ω)) :=
    integral_pi_unique (ι := Unit) (μ.tilted (E ω)) (fun a => |G ω a|)
  have h2 (ω : Ω) : ∫ σ : Unit → α, G ω (σ default) ^ 2
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) = ∫ a, G ω a ^ 2 ∂(μ.tilted (E ω)) :=
    integral_pi_unique (ι := Unit) (μ.tilted (E ω)) (fun a => G ω a ^ 2)
  simp only [h1, h2] at h
  exact h

end MeasureTheory

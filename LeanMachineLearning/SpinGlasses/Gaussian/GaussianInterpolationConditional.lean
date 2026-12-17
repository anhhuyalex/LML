/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianInterpolationReplica

/-!
# Replica derivative averaged over independent base disorder

Talagrand's Lemma 1.4.2 conditionally on a random base energy `B η`: the derivative of the
iterated average `𝔼_η 𝔼_ω ⟨Φ⟩` along the trigonometric path is the average of the conditional
derivative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function

namespace SpinGlasses

/-- **Lemma 1.4.2 with a random base energy.**  The base energy `B η` is part of the Gibbs
weight and depends on independent disorder `η ∼ P₀`; the Gaussian fields `X, Y` are independent
of it.  Only a.e. measurability of the base energy is needed: on a finite configuration set every
replica observable is bounded, so the conditional derivative has a constant bound. -/
theorem hasDerivAt_integral_conditional_replica_trig
    {Ω₀ Ω α R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [Nonempty α] [Fintype R]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {P : Measure Ω} {X Y : α → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (U : α → α → ℝ)
    (hU : ∀ a b, U a b = ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P)
    (B : Ω₀ → α → ℝ) (hB : ∀ a, AEMeasurable (fun η => B η a) P₀) (Φ : (R → α) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ η, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + B η a) ∂P ∂P₀)
      (∫ η, Real.sin t * Real.cos t * ∫ ω, ∫ τ : Option (Option R) → α,
        Φ (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
            Fintype.card R * U (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option R) =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + B η a)
        ∂P ∂P₀) t := by
  have hP := hXY.isProbabilityMeasure
  obtain ⟨M, hM⟩ := (Set.finite_range fun σ => |Φ σ|).bddAbove
  have hF (s : ℝ) : Integrable (fun η => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + B η a) ∂P) P₀ :=
    ((memLp_integral_pi_count_tilted_of_bound (μ := P₀.prod P) 1
      (fun x a => Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a)
      (fun a => (((hXY.eval (Sum.inl a)).aemeasurable.comp_snd.const_mul _).add
        ((hXY.eval (Sum.inr a)).aemeasurable.comp_snd.const_mul _)).add (hB a).comp_fst)
      (fun _ => Φ) (fun _ => aemeasurable_const) M
      (ae_of_all _ fun _ σ => hM ⟨σ, rfl⟩)).integrable le_rfl).integral_prod_left
  obtain ⟨D, hD⟩ := Real.exists_forall_abs_sin_mul_cos_mul_le fun τ : Option (Option R) → α =>
    Φ (fun r => τ (some (some r))) *
      ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
        2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
        Fintype.card R * U (τ (some none)) (τ (some none)) +
        Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
  refine hasDerivAt_integral_of_norm_deriv_le_const (μ := P₀) D (fun s => (hF s).1) (hF t)
    (ae_of_all _ fun η s => ?_)
    (ae_of_all _ fun η s => hasDerivAt_integral_replica_trig hXY hX hY h0 U hU (B η) Φ s)
  simp only [← integral_const_mul]
  exact abs_integral_integral_le_of_forall_le P _ _ (hD s)

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral

/-!
# Splitting off independent terms of a random Gibbs energy

Let the energy of a configuration `s` of a finite set be `∑ a, u s (x a) + H t s`, a sum of terms
of independent samples `x a` of a law `ρ`, indexed by a finite set `ι`, plus a term of an
independent variable `t`. Split `ι` into two blocks, `φ : κ₁ ⊕ κ₂ ≃ ι`. Then the averages of the
replicas under this random Gibbs measure are the averages under the Gibbs measure of the terms of
the first block, tilted by the terms of the second block, and averaged over both blocks. The
tilt brings the normalizing factor `(∫ exp (∑ j, u s (ω j)))⁻¹ ^ n` for `n` replicas.

For the perceptron with `M + 2` patterns, this writes the Gibbs measure as the Gibbs measure with
`M` patterns reweighted by the fields of the last two patterns (the cavity method in the number of
patterns).

## Main declarations

* `ProbabilityTheory.integral_pi_count_tilted_sum_split_eq`: the identity.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {X T S : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace S] [Finite S]
  [Nonempty S] [DiscreteMeasurableSpace S]

/-- **Splitting off a block of independent terms of a random Gibbs energy.** The energy of `s` is a
sum of terms `u s (x a)` of independent samples `x a` of `ρ`, `a ∈ ι`, plus a term `H t s` of an
independent `t`. For a split `φ : κ₁ ⊕ κ₂ ≃ ι`, the replica averages under this Gibbs measure are
the replica averages under the Gibbs measure of the terms in `κ₁`, tilted by the terms in `κ₂` and
averaged over them. The replicas are indexed by a finite type, and the bounded observable `Y` may
depend on the samples of the terms in `κ₂`. -/
theorem integral_pi_count_tilted_sum_split_eq {ι κ₁ κ₂ R : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype R] (φ : κ₁ ⊕ κ₂ ≃ ι) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : Measure T) [IsProbabilityMeasure τ] {u : S → X → ℝ} (hu : ∀ s, Measurable (u s))
    {H : T → S → ℝ}
    (hH : ∀ s, Measurable fun t => H t s) {Y : (κ₂ → X) → (R → S) → ℝ}
    (hY : ∀ σ, Measurable fun ω => Y ω σ) {K : ℝ} (hK : ∀ ω σ, |Y ω σ| ≤ K) :
    ∫ b, ∫ σ, Y (fun j => b.1 (φ (Sum.inr j))) σ ∂Measure.pi (fun _ =>
        (Measure.count : Measure S).tilted fun s => ∑ a, u s (b.1 a) + H b.2 s)
        ∂((Measure.pi fun _ : ι => ρ).prod τ) =
      ∫ b, ∫ ω, (∫ s, Real.exp (∑ j, u s (ω j)) ∂(Measure.count : Measure S).tilted
          fun s => ∑ a, u s (b.1 a) + H b.2 s)⁻¹ ^ Fintype.card R *
        ∫ σ, Y ω σ * ∏ k, Real.exp (∑ j, u (σ k) (ω j)) ∂Measure.pi (fun _ =>
          (Measure.count : Measure S).tilted fun s => ∑ a, u s (b.1 a) + H b.2 s)
        ∂(Measure.pi fun _ : κ₂ => ρ) ∂((Measure.pi fun _ : κ₁ => ρ).prod τ) := by
  have := Fintype.ofFinite S
  set E : (κ₁ → X) × T → S → ℝ := fun b s => ∑ a, u s (b.1 a) + H b.2 s
  set V : (κ₂ → X) → S → ℝ := fun ω s => ∑ j, u s (ω j)
  set Φ : ((κ₁ → X) × T) × (κ₂ → X) → ℝ := fun p => ∫ σ, Y p.2 σ ∂Measure.pi
    (fun _ => (Measure.count : Measure S).tilted fun s => E p.1 s + V p.2 s)
  have hΘ := measurePreserving_pi_sum_split_prod φ ρ τ
  have hG : Measurable fun p : ((κ₁ → X) × T) × (κ₂ → X) =>
      Measure.pi fun _ : R => (Measure.count : Measure S).tilted fun s => E p.1 s + V p.2 s :=
    Measure.measurable_pi_const (measurable_count_tilted _ fun s => by
      simp only [E, V]; fun_prop)
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.integral_of_measurable hG
    (measurable_from_prod_countable_left
      (f := fun w : (((κ₁ → X) × T) × (κ₂ → X)) × (R → S) => Y w.1.2 w.2)
      fun σ => (hY σ).comp measurable_snd).stronglyMeasurable
  have hΦb (p : ((κ₁ → X) × T) × (κ₂ → X)) : ‖Φ p‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun σ => hK _ σ)).trans_eq (by simp)
  have hsplit (b : (ι → X) × T) : (fun s => ∑ a, u s (b.1 a) + H b.2 s) =
      fun s => E (fun i => b.1 (φ (Sum.inl i)), b.2) s + V (fun j => b.1 (φ (Sum.inr j))) s := by
    funext s
    simp only [E, V, ← φ.sum_comp, Fintype.sum_sum_type]
    ring
  simp_rw [hsplit]
  refine (integral_map hΘ.measurable.aemeasurable hΦ.aestronglyMeasurable).symm.trans ?_
  rw [hΘ.map_eq, integral_prod _ (Integrable.of_bound hΦ.aestronglyMeasurable _
    (ae_of_all _ hΦb))]
  refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [Φ]
  rw [integral_pi_tilted_add_eq_div Integrable.of_finite]
  simp only [V, Real.exp_sum, div_eq_inv_mul, inv_pow]
  rfl

end ProbabilityTheory

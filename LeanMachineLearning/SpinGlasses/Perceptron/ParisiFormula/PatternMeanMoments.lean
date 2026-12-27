/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ExchangeableDisorder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternRestoration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted

/-!
# Limits of the moments of the empirical means over the patterns

Step (c) of the proof of Proposition 6.2 of the paper. For replicas `σ` and a function `A` of the
type and of the fields of one pattern, let `N⁻¹ ∑ a, A(θ_a, (b_a(σ k))_k)` be the empirical mean of
`A` over the patterns. The patterns are exchangeable, so its first moment is `M / N` times the mean
of `A` at one pattern, and its second moment is `(M / N)²` times the mean of the product of `A` at
two distinct patterns, up to the diagonal terms. These are at most a constant times `M / N²`, so
they vanish as `N → ∞`. The means at one and at two patterns are restored means, whose limits are
given by `tendsto_integral_integral_patterns_add`.

## Main results

* `SpinGlasses.tendsto_integral_integral_mul_mean_patterns`: the first moment, with a weight that
  depends on the covariances of the fields.
* `SpinGlasses.tendsto_integral_integral_mean_patterns_sq`: the second moment. This one needs
  `N → ∞`; see `OneSpinCounterexample.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ} {ι : Type*} {l : Filter ι}
  {S X Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
  [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)]
  {κ : ∀ i, Measure (X i)} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ} {q : ∀ i, S i → S i → ℝ}
  {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → S i → ℝ}
  {N M : ι → ℕ} {m : ℕ} {α : ℝ}
  {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
  {R : Type*} [Fintype R] {A : Θ → (R → ℝ) → ℝ} {K : ℝ}
  {Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}

/-- **The first moment of an empirical mean over the patterns.** Consider systems of size `N i` with
`M i + m` patterns, where `(M i + m) / N i → α`, and suppose that the laws of the covariance arrays
of the systems with `M i` patterns converge to `Γ`. Let `D` be a bounded weight of the covariances
and `A` a bounded function of the type and the fields of one pattern. If `Ψ` computes the restored
mean of `D A` at the pattern `j < m`, the mean of `D` times the empirical mean of `A` converges to
`α Ψ(Γ)`. -/
theorem tendsto_integral_integral_mul_mean_patterns
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hf : Measurable (uncurry f))
    (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    {D : (R → R → ℝ) → ℝ} (hD : Measurable D) {K' : ℝ} (hDb : ∀ r, |D r| ≤ K')
    (hA : Measurable (uncurry A)) (hAb : ∀ t y, |A t y| ≤ K) (j : Fin m)
    (hΨ : IsRestoredMean ν f (fun t p => D p.1 * A (t j) fun k => p.2 k j) Ψ) :
    Tendsto (fun i => ∫ ω, ∫ σ : R → S i, D (fun k k' => q i (σ k) (σ k')) *
        ((N i : ℝ)⁻¹ * ∑ a, A (θ i (ω.1 a)) fun k => g i (σ k) (ω.1 a))
        ∂Measure.pi (fun _ => typedGibbs[f, θ i, g i, H i, ω])
        ∂((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i))) l (𝓝 (α * Ψ Γ)) := by
  have hb (r : R → R → ℝ) (t : Θ) (y : R → ℝ) : |D r * A t y| ≤ K' * K := by
    rw [abs_mul]
    exact mul_le_mul (hDb _) (hAb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hDb r))
  refine (hα.mul (tendsto_integral_integral_patterns_add hg hf hH hlim (.of_forall hΛ)
    (F := fun t p => D p.1 * A (t j) fun k => p.2 k j)
    ((hD.comp measurable_snd.fst).mul (hA.comp (by fun_prop : Measurable
      fun x : (Fin m → Θ) × (R → R → ℝ) × (R → Fin m → ℝ) => (x.1 j, fun k => x.2.2 k j))))
    (fun t p => hb _ _ _) hΨ)).congr fun i => ?_
  have := (hg i).isProbabilityMeasure
  have hθ := (hg i).measurable_type
  have hgm := (hg i).measurable_field
  have h := integral_integral_sum_pi_count_tilted_eq_card_mul (ν := κ i) (Q := Q i) (H := H i)
    (hH i) (u := fun s x => f (θ i x) (g i s x)) (fun s => hf.comp (hθ.prodMk (hgm s)))
    (Φ := fun (τ : R → S i) x =>
      D (fun k k' => q i (τ k) (τ k')) * A (θ i x) fun k => g i (τ k) x)
    (fun τ => (hA.comp (hθ.prodMk (measurable_pi_iff.2 fun k => hgm (τ k)))).const_mul _)
    (fun τ x => hb _ _ _) (Fin.natAdd (M i) j)
  rw [Fintype.card_fin] at h
  rw [div_eq_inv_mul, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  ring

/-- **The second moment of an empirical mean over the patterns.** In the setting of
`tendsto_integral_integral_mul_mean_patterns`, let `N i → ∞` and let `Ψ` compute the restored mean
of the product of `A` at two distinct patterns `j ≠ j'`. The second moment of the empirical mean of
`A` converges to `α² Ψ(Γ)`. -/
theorem tendsto_integral_integral_mean_patterns_sq
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hf : Measurable (uncurry f))
    (hN : Tendsto N l atTop) (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hA : Measurable (uncurry A)) (hAb : ∀ t y, |A t y| ≤ K) {j j' : Fin m} (hj : j ≠ j')
    (hΨ : IsRestoredMean ν f
      (fun t p => A (t j) (fun k => p.2 k j) * A (t j') fun k => p.2 k j') Ψ) :
    Tendsto (fun i => ∫ ω, ∫ σ : R → S i,
        ((N i : ℝ)⁻¹ * ∑ a, A (θ i (ω.1 a)) fun k => g i (σ k) (ω.1 a)) ^ 2
        ∂Measure.pi (fun _ => typedGibbs[f, θ i, g i, H i, ω])
        ∂((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i))) l (𝓝 (α ^ 2 * Ψ Γ)) := by
  have hb (t t' : Θ) (y y' : R → ℝ) : |A t y * A t' y'| ≤ K * K := by
    rw [abs_mul]
    exact mul_le_mul (hAb _ _) (hAb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hAb t y))
  have := fun i => (hg i).isProbabilityMeasure
  have hAj (j : Fin m) : Measurable fun x : (Fin m → Θ) × (R → R → ℝ) × (R → Fin m → ℝ) =>
      A (x.1 j) fun k => x.2.2 k j :=
    hA.comp (by fun_prop : Measurable
      fun x : (Fin m → Θ) × (R → R → ℝ) × (R → Fin m → ℝ) => (x.1 j, fun k => x.2.2 k j))
  -- the mean of the product at two distinct patterns, and at one pattern
  have h1 := tendsto_integral_integral_patterns_add hg hf hH hlim (.of_forall hΛ)
    (F := fun t p => A (t j) (fun k => p.2 k j) * A (t j') fun k => p.2 k j')
    ((hAj j).mul (hAj j')) (fun t p => hb _ _ _ _) hΨ
  have hN' : Tendsto (fun i => (N i : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hαN := hα.mul hN'
  rw [mul_zero] at hαN
  let I i := ∫ ω, ∫ σ : R → S i,
    A (θ i (ω.1 (Fin.natAdd (M i) j))) (fun k => g i (σ k) (ω.1 (Fin.natAdd (M i) j))) *
      A (θ i (ω.1 (Fin.natAdd (M i) j))) (fun k => g i (σ k) (ω.1 (Fin.natAdd (M i) j)))
      ∂Measure.pi (fun _ => typedGibbs[f, θ i, g i, H i, ω])
      ∂((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i))
  have h2 : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i * (N i : ℝ)⁻¹ * I i) l (𝓝 0) := by
    refine hαN.zero_mul_isBoundedUnder_le ⟨K * K, eventually_map.2 (.of_forall fun i => ?_)⟩
    refine (norm_integral_le_of_norm_le_const (C := K * K) (.of_forall fun ω => ?_)).trans_eq
      (by simp)
    exact (norm_integral_le_of_norm_le_const (.of_forall fun σ => hb _ _ _ _)).trans_eq (by simp)
  have h := ((hα.pow 2).mul h1).sub (hαN.mul h1) |>.add h2
  rw [zero_mul, sub_zero, add_zero] at h
  refine h.congr fun i => ?_
  have hP : 1 ≤ M i + m := (Nat.succ_le_of_lt j.pos).trans (Nat.le_add_left _ _)
  have hθ := (hg i).measurable_type
  have hgm := (hg i).measurable_field
  have hAθ (τ : R → S i) : Measurable fun x => A (θ i x) fun k => g i (τ k) x :=
    hA.comp (hθ.prodMk (measurable_pi_iff.2 fun k => hgm (τ k)))
  have hs := integral_integral_sum_sum_pi_count_tilted_eq (ν := κ i) (Q := Q i) (H := H i) (hH i)
    (u := fun s x => f (θ i x) (g i s x)) (fun s => hf.comp (hθ.prodMk (hgm s)))
    (Ψ := fun (τ : R → S i) x y =>
      A (θ i x) (fun k => g i (τ k) x) * A (θ i y) fun k => g i (τ k) y)
    (fun τ => ((hAθ τ).comp measurable_fst).mul ((hAθ τ).comp measurable_snd))
    (fun τ x y => hb _ _ _ _) (a₀ := Fin.natAdd (M i) j) (a₁ := Fin.natAdd (M i) j')
    (by simpa using hj)
  simp_rw [mul_pow, integral_const_mul, sq (∑ _, _), Finset.sum_mul_sum]
  rw [hs, Fintype.card_fin]
  push_cast [hP]
  ring

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternExchangeability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternRestoration

/-!
# Limits of the moments of the empirical means over the patterns

Step (c) of the proof of Proposition 6.2 of the paper. For replicas `σ` and a function `A` of the
fields of one pattern, let `N⁻¹ ∑ a, A((b_a(σ k))_k)` be the empirical mean of `A` over the
patterns. The patterns are exchangeable, so its first moment is `M / N` times the mean of `A` at one
pattern, and its second moment is `(M / N)²` times the mean of the product of `A` at two distinct
patterns, up to the diagonal terms. These are at most a constant times `M / N²`, so they vanish as
`N → ∞`. The means at one and at two patterns are restored means, whose limits are given by
`tendsto_integral_integral_patterns_add`.

## Main results

* `SpinGlasses.tendsto_integral_integral_mul_mean_patterns`: the first moment, with a weight that
  depends on the overlaps.
* `SpinGlasses.tendsto_integral_integral_mean_patterns_sq`: the second moment. This one needs
  `N → ∞`; see `OneSpinCounterexample.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {u : ℝ → ℝ} {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {m : ℕ} {α : ℝ}
  {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ}
  {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
  {R : Type*} [Fintype R] {A : (R → ℝ) → ℝ} {K : ℝ}
  {Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}

/-- **The first moment of an empirical mean over the patterns.** Consider perceptrons with `N i`
spins and `M i + m` patterns, where `(M i + m) / N i → α`, and suppose that the overlap laws of the
systems with `M i` patterns converge to `Γ`. Let `D` be a bounded weight of the overlaps and `A` a
bounded function of the fields of one pattern. If `Ψ` computes the restored mean of `D A` at the
pattern `j < m`, the mean of `D` times the empirical mean of `A` converges to `α Ψ(Γ)`. -/
theorem tendsto_integral_integral_mul_mean_patterns (hu : Continuous u)
    (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i σ, Measurable fun q => H i q σ) (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = ((patternLaw[M i, N i].prod (Q i)).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ a, u patternField[N i, σ, z.1 a] + H i z.2 σ).map
          fun σ k k' => overlap[N i, σ k, σ k'])
    {D : (R → R → ℝ) → ℝ} (hD : Measurable D) {K' : ℝ} (hDb : ∀ q, |D q| ≤ K')
    (hA : Measurable A) (hAb : ∀ y, |A y| ≤ K) (j : Fin m)
    (hΨ : IsRestoredMean u (fun p => D p.1 * A fun k => p.2 k j) Ψ) :
    Tendsto (fun i => ∫ b, ∫ σ : R → Fin (N i) → ℤˣ, D (fun k k' => overlap[N i, σ k, σ k']) *
        ((N i : ℝ)⁻¹ * ∑ a, A fun k => patternField[N i, σ k, b.1 a]) ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ => ∑ a, u patternField[N i, σ, b.1 a] + H i b.2 σ)
        ∂(patternLaw[M i + m, N i].prod (Q i))) l (𝓝 (α * Ψ Γ)) := by
  have hb (q : R → R → ℝ) (y : R → ℝ) : |D q * A y| ≤ K' * K := by
    rw [abs_mul]
    exact mul_le_mul (hDb _) (hAb _) (abs_nonneg _) ((abs_nonneg _).trans (hDb q))
  refine (hα.mul (tendsto_integral_integral_patterns_add hu.measurable hH hlim (.of_forall hΛ)
    (F := fun p : (R → R → ℝ) × (R → Fin m → ℝ) => D p.1 * A fun k => p.2 k j)
    (by fun_prop) (fun p => hb _ _) hΨ)).congr fun i => ?_
  have h := integral_sum_pattern_eq_card_mul (Q := Q i) (hH i) hu (M := M i + m)
    (Φ := fun (τ : R → Fin (N i) → ℤˣ) x =>
      D (fun k k' => overlap[N i, τ k, τ k']) * A fun k => patternField[N i, τ k, x])
    (fun τ => by fun_prop) (fun τ x => hb _ _) (Fin.natAdd (M i) j)
  rw [div_eq_inv_mul, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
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
theorem tendsto_integral_integral_mean_patterns_sq (hu : Continuous u) (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i σ, Measurable fun q => H i q σ) (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = ((patternLaw[M i, N i].prod (Q i)).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ a, u patternField[N i, σ, z.1 a] + H i z.2 σ).map
          fun σ k k' => overlap[N i, σ k, σ k'])
    (hA : Measurable A) (hAb : ∀ y, |A y| ≤ K) {j j' : Fin m} (hj : j ≠ j')
    (hΨ : IsRestoredMean u (fun p => A (fun k => p.2 k j) * A fun k => p.2 k j') Ψ) :
    Tendsto (fun i => ∫ b, ∫ σ : R → Fin (N i) → ℤˣ,
        ((N i : ℝ)⁻¹ * ∑ a, A fun k => patternField[N i, σ k, b.1 a]) ^ 2 ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ => ∑ a, u patternField[N i, σ, b.1 a] + H i b.2 σ)
        ∂(patternLaw[M i + m, N i].prod (Q i))) l (𝓝 (α ^ 2 * Ψ Γ)) := by
  have hb (y y' : R → ℝ) : |A y * A y'| ≤ K * K := by
    rw [abs_mul]
    exact mul_le_mul (hAb _) (hAb _) (abs_nonneg _) ((abs_nonneg _).trans (hAb y))
  -- the mean of the product at two distinct patterns, and at one pattern
  have h1 := tendsto_integral_integral_patterns_add hu.measurable hH hlim (.of_forall hΛ)
    (F := fun p : (R → R → ℝ) × (R → Fin m → ℝ) => A (fun k => p.2 k j) * A fun k => p.2 k j')
    (by fun_prop) (fun p => hb _ _) hΨ
  have hN' : Tendsto (fun i => (N i : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hαN := hα.mul hN'
  rw [mul_zero] at hαN
  let I i := ∫ b, ∫ σ : R → Fin (N i) → ℤˣ,
    A (fun k => patternField[N i, σ k, b.1 (Fin.natAdd (M i) j)]) *
      A (fun k => patternField[N i, σ k, b.1 (Fin.natAdd (M i) j)]) ∂Measure.pi (fun _ =>
        Measure.count.tilted fun σ => ∑ a, u patternField[N i, σ, b.1 a] + H i b.2 σ)
      ∂(patternLaw[M i + m, N i].prod (Q i))
  have h2 : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i * (N i : ℝ)⁻¹ * I i) l (𝓝 0) := by
    refine hαN.zero_mul_isBoundedUnder_le ⟨K * K, eventually_map.2 (.of_forall fun i => ?_)⟩
    refine (norm_integral_le_of_norm_le_const (C := K * K) (.of_forall fun b => ?_)).trans_eq
      (by simp)
    exact (norm_integral_le_of_norm_le_const (.of_forall fun σ => hb _ _)).trans_eq (by simp)
  have h := ((hα.pow 2).mul h1).sub (hαN.mul h1) |>.add h2
  rw [zero_mul, sub_zero, add_zero] at h
  refine h.congr fun i => ?_
  have hP : 1 ≤ M i + m := (Nat.succ_le_of_lt j.pos).trans (Nat.le_add_left _ _)
  have hs := integral_sum_sum_pattern_eq (Q := Q i) (hH i) hu (M := M i + m)
    (Ψ := fun (τ : R → Fin (N i) → ℤˣ) x y =>
      A (fun k => patternField[N i, τ k, x]) * A fun k => patternField[N i, τ k, y])
    (fun τ => by fun_prop) (fun τ x y => hb _ _)
    (a₀ := Fin.natAdd (M i) j) (a₁ := Fin.natAdd (M i) j') (by simpa using hj)
  have hsq : ∫ b, ∫ σ : R → Fin (N i) → ℤˣ,
      ((N i : ℝ)⁻¹ * ∑ a, A fun k => patternField[N i, σ k, b.1 a]) ^ 2 ∂Measure.pi (fun _ =>
        Measure.count.tilted fun σ => ∑ a, u patternField[N i, σ, b.1 a] + H i b.2 σ)
      ∂(patternLaw[M i + m, N i].prod (Q i)) = (N i : ℝ)⁻¹ ^ 2 * ∫ b, ∫ σ : R → Fin (N i) → ℤˣ,
      ∑ a, ∑ a', A (fun k => patternField[N i, σ k, b.1 a]) *
        A (fun k => patternField[N i, σ k, b.1 a']) ∂Measure.pi (fun _ =>
        Measure.count.tilted fun σ => ∑ a, u patternField[N i, σ, b.1 a] + H i b.2 σ)
      ∂(patternLaw[M i + m, N i].prod (Q i)) := by
    simp_rw [mul_pow, integral_const_mul, sq (∑ _, _), Finset.sum_mul_sum]
  rw [hsq, hs]
  rw [Nat.cast_mul, Nat.cast_sub hP, Nat.cast_one]
  ring

end SpinGlasses

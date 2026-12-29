/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointSecondary
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Proposition 1.9.2 for the SK model (Talagrand, Section 1.9)

Beyond the Almeida--Thouless line, `β² (1 - 2q + q̂) > 1`, the overlap fluctuations are bounded
below: there is `δ > 0`, independent of `N`, with
`ν(|R₁₂ - q|³) ≥ δ ν((R₁₂ - q)²) ≥ δ²/N` for large `N`.

The proof combines Lemma 1.9.4 (`sk_overlap_second_moments_remainders`) with Lemma 1.9.3
(`sk_beta_sq_mul_one_sub_four_add_three_lt_one`), which makes the denominator
`1 - β² (1 - 4q + 3q̂)` positive, and applies `exists_cubic_lower_bounds`.
The fixed point is assumed to be positive (Lemma 1.9.3), and for `h = 0` this selects the
non-trivial fixed point.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.9.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Talagrand's Proposition 1.9.2 for the SK model.**  Let `q > 0` be a fixed point of
`q = 𝔼 tanh² (β z √q + h)`, `q̂ = 𝔼 tanh⁴ (β z √q + h)`, and assume `β² (1 - 2q + q̂) > 1`
(Eq. (1.266), beyond the AT line).  Then there are `δ > 0` and `N₀`, independent of `N`, such that
for every `N ≥ N₀` the `(N+1)`-spin system satisfies
`ν(|R₁₂ - q|³) ≥ δ ν((R₁₂ - q)²)` and `ν((R₁₂ - q)²) ≥ δ/(N+1)` (Eq. (1.269)). -/
theorem sk_overlap_moment_lower_bounds_of_beyond_at (β h q qhat : ℝ) (hq : 0 < q)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hAT : 1 < β ^ 2 * (1 - 2 * q + qhat)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      δ * (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤
        (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ∧
      δ / ((N : ℝ) + 1) ≤ (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = _ := ⟨_, rfl⟩
  obtain ⟨K, hK, hrem⟩ := sk_overlap_second_moments_remainders hfix hqhat (sub_neg.2 hAT).ne
    (sub_pos.2 (sk_beta_sq_mul_one_sub_four_add_three_lt_one hq hfix hqhat)).ne' hV
  have hq1 : |q| ≤ 1 := abs_le.2 ⟨by linarith, (fixedPoint_mem_Icc hfix).2⟩
  have ha : 0 < 1 - 2 * q + qhat := pos_of_mul_pos_right (one_pos.trans hAT) (sq_nonneg β)
  refine exists_cubic_lower_bounds ha hAT hK
    (fun N => sk_avg_nonneg N β h 4 _ (fun _ => rfl) _ fun σ => sq_nonneg _)
    (fun N => skPairLimitVariance_eq_div β q qhat ▸ (hrem N _ (fun _ => rfl) _ fun _ => rfl).1)
    (fun N => (hrem N _ (fun _ => rfl) _ fun _ => rfl).2)
    (fun N => sk_avg_nonneg N β h 2 _ (fun _ => rfl) _ fun σ => by positivity) fun N => ?_
  refine (sk_replica_avg_mono N 2 β h _ (fun _ => rfl) _ _ fun σ => ?_).trans_eq
    (sk_replica_avg_smul N 2 β h _ (fun _ => rfl) 2 _)
  rw [pow_succ', sq_abs]
  exact mul_le_mul_of_nonneg_right
    (abs_inv_mul_units_dotProduct_sub_le_two (by simp) hq1 (σ 0) (σ 1)) (sq_nonneg _)

end SpinGlasses

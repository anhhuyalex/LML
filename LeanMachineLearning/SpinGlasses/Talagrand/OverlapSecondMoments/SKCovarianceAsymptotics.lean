/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsOverlapCovariances
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKTBasisSecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsMeanTrick
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# The overlap covariances to second order (Talagrand, Theorem 1.8.12)

The three overlap covariances `U = ν((R₁₂ - q)²)`, `V = ν((R₁₂ - q)(R₁₃ - q))`,
`W = ν((R₁₂ - q)(R₃₄ - q))` of the `(N+1)`-spin SK system are
`U = A² + 2B² + C²`, `V = B² + C²`, `W = C²` up to `O(M^{-3/2})`, `M = N + 1`, where
`A², B², C²` are the limits of `ν(T₁₂²)`, `ν(T₁²)`, `ν(T²)` (Eqs. (1.248), (1.256), (1.262)).

The formula for `U` is the second statement of
`IsUniformlyReplicaSymmetric.exists_abs_sk_overlap_second_moments_sub_le`. For every Gibbs measure
`⟨(R₁₂ - q)(R₁₃ - q)⟩ = ⟨T₁²⟩ + T²` and `⟨(R₁₂ - q)(R₃₄ - q)⟩ = T²`, so the formulas for `V` and `W`
follow from `sk_T_basis_second_moments`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.8.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Talagrand's Theorem 1.8.12 (Eq. (1.265)).** Let `Θ` be a uniformly replica symmetric set of
parameters. There is `K` such that for `(β, h, q) ∈ Θ`, `q̂ = 𝔼 tanh⁴ (β √q z + h)` and every `N`,
with `M = N + 1`, the averages `U = ν((R₁₂ - q)²)`, `V = ν((R₁₂ - q)(R₁₃ - q))`,
`W = ν((R₁₂ - q)(R₃₄ - q))` over the replicas of the `(N+1)`-spin system satisfy
`U = (A² + 2B² + C²) / M`, `V = (B² + C²) / M`, `W = C² / M` up to `K / M^{3/2}`, where `A²`, `B²`,
`C²` are `skPairLimitVariance`, `skSingleLimitVariance` and `skGlobalLimitVariance` (Eqs. (1.248),
(1.256), (1.262)). -/
theorem sk_overlap_covariances {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qhat : ℝ, (β, h, q) ∈ Θ →
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 4 ∂(gaussianReal 0 1) = qhat) →
      ∀ N : ℕ,
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          (skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
            skGlobalLimitVariance β q qhat) / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 3 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 3 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          (skSingleLimitVariance β q qhat + skGlobalLimitVariance β q qhat) / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          skGlobalLimitVariance β q qhat / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨K₁, hK₁, H₁⟩ := hΘ.exists_abs_sk_overlap_second_moments_sub_le
  obtain ⟨K₂, hK₂, H₂⟩ := sk_T_basis_second_moments hΘ
  refine ⟨K₁ + 2 * K₂, by positivity, fun β h q qhat hx hqhat N => ?_⟩
  have hU := (H₁ β h q qhat hx hqhat N _ (fun _ => rfl) _ fun _ => rfl).2
  obtain ⟨-, hB, hC⟩ := H₂ β h q qhat hx hqhat N _ fun _ _ => rfl
  let φ : Fin (N + 1) → (Fin (N + 1) → ℤˣ) → ℝ := fun i y => ((y i : ℤˣ) : ℝ)
  let R (y z : Fin (N + 1) → ℤˣ) : ℝ :=
    (N + 1 : ℝ)⁻¹ * ((fun i => (y i : ℝ)) ⬝ᵥ fun i => (z i : ℝ)) - q
  let μ (g : FinPairs (N + 1) → ℝ) : Measure (Fin (N + 1) → ℤˣ) :=
    Measure.count.tilted ((skEnergy% N β h) g)
  have iV := integrable_integral_sk_replica N 3 β h fun σ => R (σ 0) (σ 1) * R (σ 0) (σ 2)
  have iW := integrable_integral_sk_replica N 4 β h fun σ => R (σ 0) (σ 1) * R (σ 2) (σ 3)
  -- the exact decompositions for every disorder
  have gV g := integral_overlap_mul_overlap_eq (μ g) φ ((N + 1 : ℝ)⁻¹) q _ (fun _ => rfl) _
    fun _ _ => rfl
  have gW g := integral_overlap_mul_overlap_disjoint_eq (μ g) φ ((N + 1 : ℝ)⁻¹) q _ fun _ => rfl
  have gB g := integral_dev_dot_mean_sq_eq (μ g) φ _ (fun _ => rfl) (0 : Fin 1) ((N + 1 : ℝ)⁻¹)
  dsimp only [φ, μ] at gV gW gB
  dsimp only [R] at iV iW
  simp only [dotProduct] at hU
  simp only [dotProduct, ← sq (_ - q), gV, gW] at iV iW ⊢
  simp only [gB] at hB
  rw [integral_add ((integrable_add_iff_integrable_left iW).1 iV) iW]
  simp only [add_div, mul_div_assoc] at hU ⊢
  have hK₁' : 0 ≤ K₁ / √((N : ℝ) + 1) ^ 3 := by positivity
  have hK₂' : 0 ≤ K₂ / √((N : ℝ) + 1) ^ 3 := by positivity
  obtain ⟨b₁, b₂⟩ := abs_le.1 hB
  obtain ⟨c₁, c₂⟩ := abs_le.1 hC
  refine ⟨hU.trans ?_, abs_le.2 ⟨?_, ?_⟩, hC.trans ?_⟩ <;> linarith

end SpinGlasses

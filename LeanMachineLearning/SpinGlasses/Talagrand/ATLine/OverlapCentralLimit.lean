/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.UniformReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.OverlapCentralLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The central limit theorem for the overlaps up to the de Almeida–Thouless line

For a nonzero field `h` and parameters strictly below the de Almeida–Thouless line, the rescaled
overlaps of finitely many replicas of the SK model converge jointly to a Gaussian vector. The
overlap of two replicas converges to a centred Gaussian variable with positive variance.

These are the theorems of `OverlapCLT.OverlapCentralLimit` for the set of one point, which is
uniformly replica symmetric by `SpinGlasses.isUniformlyReplicaSymmetric_singleton`. For `h = 0` the
uniform replica symmetry strictly below the line is not proved here.

## Main results

* `SpinGlasses.tendsto_integral_sk_overlaps_of_almeidaThouless_lt_one`: several replicas.
* `SpinGlasses.tendsto_integral_sk_overlap_of_almeidaThouless_lt_one`: two replicas.
* `SpinGlasses.sk_overlap_limit_variance_pos_of_almeidaThouless_lt_one`: the variance is positive.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Real Topology Matrix BoundedContinuousFunction

namespace SpinGlasses

/-- **The joint central limit theorem for the overlaps below the de Almeida–Thouless line.** Let
`h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)` and `q̂ = 𝔼 tanh⁴ (β √q Z + h)`, and assume
`β² (1 - 2 q + q̂) < 1`. The rescaled overlaps `√(N + 1) (R_{r,s} - q)` of finitely many replicas
converge jointly in distribution to `√A z_{r,s} + √B z_r + √B z_s + √C z`, where all `z` are
independent standard Gaussian variables and `A`, `B`, `C` are the limiting variances of the pair,
single and global components. -/
theorem tendsto_integral_sk_overlaps_of_almeidaThouless_lt_one {β h q qhat : ℝ} (hh : h ≠ 0)
    (hfix : ∫ t, Real.tanh (β * √q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * (1 - 2 * q + qhat) < 1)
    {R : Type*} [Fintype R] [LinearOrder R]
    (f : ({p : R × R // p.1 < p.2} → ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, f (fun p => √(N + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i => (σ p.val.1 i : ℝ)) ⬝ᵥ fun i => (σ p.val.2 i : ℝ)) - q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ z, f (fun p => √(skPairLimitVariance β q qhat) * z (.inl p) +
          √(skSingleLimitVariance β q qhat) * z (.inr (.inl p.val.1)) +
          √(skSingleLimitVariance β q qhat) * z (.inr (.inl p.val.2)) +
          √(skGlobalLimitVariance β q qhat) * z (.inr (.inr ())))
        ∂(Measure.pi fun _ : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) => gaussianReal 0 1))) :=
  tendsto_integral_sk_overlaps (isUniformlyReplicaSymmetric_singleton hh hfix (by
    rwa [integral_one_sub_tanh_sq_sq_eq, hfix, hqhat])) (Set.mem_singleton _) hqhat f

/-- The variance of the limit of the rescaled overlap is positive below the de Almeida–Thouless
line. -/
theorem sk_overlap_limit_variance_pos_of_almeidaThouless_lt_one {β h q qhat : ℝ} (hh : h ≠ 0)
    (hfix : ∫ t, Real.tanh (β * √q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * (1 - 2 * q + qhat) < 1) :
    0 < 3 * (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
      2 * (1 - 4 * q + 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) -
      (2 * q + q ^ 2 - 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) ^ 2 :=
  sk_overlap_limit_variance_pos (isUniformlyReplicaSymmetric_singleton hh hfix (by
    rwa [integral_one_sub_tanh_sq_sq_eq, hfix, hqhat])) (Set.mem_singleton _) hqhat

/-- **The central limit theorem for the overlap below the de Almeida–Thouless line** (Kusuoka and
Nakajima, Theorem 1.2). Let `h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)` and
`q̂ = 𝔼 tanh⁴ (β √q Z + h)`, and assume `β² (1 - 2 q + q̂) < 1`. Then `√(N + 1) (R₁₂ - q)` converges
in distribution to `𝒩(0, v)`. -/
theorem tendsto_integral_sk_overlap_of_almeidaThouless_lt_one {β h q qhat v : ℝ} (hh : h ≠ 0)
    (hfix : ∫ t, Real.tanh (β * √q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * (1 - 2 * q + qhat) < 1)
    (hv : v = 3 * (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
      2 * (1 - 4 * q + 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) -
      (2 * q + q ^ 2 - 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) ^ 2) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, f (√(N + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i => (σ 0 i : ℝ)) ⬝ᵥ fun i => (σ 1 i : ℝ)) - q))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 v.toNNReal)) :=
  tendsto_integral_sk_overlap (isUniformlyReplicaSymmetric_singleton hh hfix (by
    rwa [integral_one_sub_tanh_sq_sq_eq, hfix, hqhat])) (Set.mem_singleton _) hqhat hv f

end SpinGlasses

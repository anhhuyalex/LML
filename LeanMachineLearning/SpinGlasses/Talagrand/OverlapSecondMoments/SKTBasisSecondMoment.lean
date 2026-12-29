/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.SKOverlapCLTMultiIndex
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The second moments of `T_{12}`, `T_1` and `T` (Talagrand, Section 1.8)

For the `(N+1)`-spin SK system, `M = N+1`, put `b_i = ⟨σ_i⟩` and
`T_{12} = (σ¹ - b)·(σ² - b)/M`, `T_1 = (σ¹ - b)·b/M`, `T = b·b/M - q` (Eq. (1.245)). Then
`ν(T_{12}²) = A² + O(M^{-3/2})`, `ν(T_1²) = B² + O(M^{-3/2})`, `ν(T²) = C² + O(M^{-3/2})`.

The book proves each of these by its own cavity computation. Here they are the moments of degree two
in Talagrand's Theorem 1.10.1 (`sk_T_multiindex_gaussian_moment_uniform`), whose proof does not use
them. So they hold on every uniformly replica symmetric set of parameters, not only for `β < 1/2`.

## Main declarations

* `SpinGlasses.sk_T_basis_second_moments`: Propositions 1.8.7, 1.8.10 and 1.8.11.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Propositions 1.8.7, 1.8.10 and 1.8.11 (second moments of `T_{12}`, `T_1` and `T`).** Let `Θ`
be a uniformly replica symmetric set of parameters. There is `K` such that for `(β, h, q) ∈ Θ`,
`q̂ = 𝔼 tanh⁴`, every `N` and the Gibbs mean `b g i = ⟨σ_i⟩` of the `(N+1)`-spin system, with
`M = N + 1`, the averages `ν(T_{12}²)`, `ν(T_1²)`, `ν(T²)` are `A² / M`, `B² / M`, `C² / M` up to
`K / M^{3/2}`, where `A²`, `B²`, `C²` are `skPairLimitVariance`, `skSingleLimitVariance` and
`skGlobalLimitVariance` (Eqs. (1.248), (1.256) and (1.262)), `T_{12} = (σ¹ - b)·(σ² - b)/M`,
`T_1 = (σ¹ - b)·b/M` and `T = b·b/M - q`. -/
theorem sk_T_basis_second_moments {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q qhat : ℝ, (β, h, q) ∈ Θ →
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 4 ∂(gaussianReal 0 1) = qhat) →
      ∀ (N : ℕ) (b : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ),
      (∀ g i, b g i = ∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ∑ i, (((τ 0 i : ℤˣ) : ℝ) - b g i) * (((τ 1 i : ℤˣ) : ℝ) - b g i)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted ((skEnergy% N β h) g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          skPairLimitVariance β q qhat / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ τ : Fin 1 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ∑ i, (((τ 0 i : ℤˣ) : ℝ) - b g i) * b g i) ^ 2
          ∂(Measure.pi fun _ : Fin 1 => Measure.count.tilted ((skEnergy% N β h) g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          skSingleLimitVariance β q qhat / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 ∧
      |(∫ g : FinPairs (N + 1) → ℝ, ((N + 1 : ℝ)⁻¹ * ∑ i, b g i * b g i - q) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
          skGlobalLimitVariance β q qhat / ((N : ℝ) + 1)|
        ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  have hsq {A : ℝ} (hA : 0 ≤ A) : ∫ x : ℝ, (Real.sqrt A * x) ^ 2 ∂gaussianReal 0 1 = A := by
    simp_rw [mul_pow, Real.sq_sqrt hA, integral_const_mul]
    exact (congrArg (A * ·) integral_sq_gaussianReal_zero_one).trans (mul_one A)
  obtain ⟨K₁, hK₁, H₁⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 2)
    (fun p => if p = (0, 1) then 2 else 0) 0 0 (by decide)
  obtain ⟨K₂, hK₂, H₂⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 1) 0 2 0 (by simp)
  obtain ⟨K₃, hK₃, H₃⟩ := sk_T_multiindex_gaussian_moment_uniform hΘ (R := Fin 1) 0 0 2 (by simp)
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  obtain ⟨A₁, hV⟩ := hΘ.exists_skPairLimitVariance_mem_Icc
  refine ⟨K₁ + K₂ + K₃, by positivity, fun β h q qhat hx hqhat N b hb => ?_⟩
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [← integral_tanh_pow_mul_z_sqrt_eq] at hqhat
  -- the three variances are nonnegative
  have hA := div_nonneg (hqhat ▸ (hV hx).1) hM.le
  have hB := div_nonneg (sk_single_variance_coefficient_bounds (one_pos.trans_le hA₀)
    (hΘ.fixedPoint hx) hqhat.symm (hqhat ▸ (hbd hx).2)).2.2.1 hM.le
  have hC := div_nonneg (sk_T_global_variance_nonneg hΘ hx hqhat.symm) hM.le
  have h₁ := H₁ β h q qhat hx hqhat N b hb
  have h₂ := H₂ β h q qhat hx hqhat N b hb
  have h₃ := H₃ β h q qhat hx hqhat N b hb
  have hexp : ((N : ℝ) + 1) ^ (3 / 2 : ℝ) = Real.sqrt ((N : ℝ) + 1) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hM.le]
    norm_num
  simp only [pow_ite, pow_zero, Finset.prod_ite_eq', Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h₁ h₂ h₃
  norm_num [hexp] at h₁ h₂ h₃
  rw [Fintype.prod_eq_single (0, 1) (fun p hp => by simp [hp])] at h₁
  simp only [ite_true, hsq hA] at h₁
  rw [hsq hB] at h₂
  rw [hsq hC] at h₃
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩ <;> gcongr <;> linarith

end SpinGlasses

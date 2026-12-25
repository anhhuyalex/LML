/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.UniformReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance

/-!
# The limits of the second moments of the overlap

On a uniformly replica symmetric set of parameters the overlap `R₁₂` of two replicas of the SK model
differs from `q` by a quantity of order `N^{-1/2}`. This file computes the limit of
`N 𝔼 ⟨(R₁₂ - q)²⟩` and the limit of the replicon susceptibility. The result holds for `4 β² < 1`,
and for `h ≠ 0` in the whole region strictly below the de Almeida–Thouless line.

The cavity equations of Talagrand's Section 1.9 hold for every `β`, with an error of the order of
the third absolute moment of `R₁₂ - q`. This moment is `O(N^{-3/2})`.

## Main results

* `SpinGlasses.tendsto_mul_sk_overlap_second_moments`: the limits on a uniformly replica symmetric
  set.
* `SpinGlasses.tendsto_mul_sk_overlap_second_moments_of_almeidaThouless_lt_one`: the limits below
  the de Almeida–Thouless line.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1, Eqs. (1.10) and (1.12). They prove the
  estimates on the whole interpolation path. This file treats the SK model itself.
* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.8 and 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- If `|x N - y / (N + 1)| ≤ C / (N + 1)^{3/2}` for every `N`, then `(N + 1) x N` tends to `y`. -/
private theorem tendsto_mul_of_abs_sub_div_le {x : ℕ → ℝ} {y C : ℝ}
    (h : ∀ N : ℕ, |x N - y / ((N : ℝ) + 1)| ≤ C / √((N : ℝ) + 1) ^ 3) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * x N) atTop (𝓝 y) := by
  have h1 : Tendsto (fun N : ℕ => C / √((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h1)
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : ((N : ℝ) + 1) * x N - y = ((N : ℝ) + 1) * (x N - y / ((N : ℝ) + 1)) := by
    rw [mul_sub, mul_div_cancel₀ _ hM.ne']
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos hM]
  refine (mul_le_mul_of_nonneg_left (h N) hM.le).trans_eq ?_
  nth_rewrite 1 [← Real.sq_sqrt hM.le]
  field_simp

/-- **The second moments of the overlap.** Let `(β, h, q)` belong to a uniformly replica symmetric
set, and let `q̂ = 𝔼 tanh⁴ (β √q Z + h)`. For the SK model with `M = N + 1` spins
`M 𝔼 ⟨(R₁₂ - q)²⟩` converges to `V = A² + 2B² + C²`, `M 𝔼 ⟨((σ¹ - σ²)⬝(σ³ - σ⁴) / M)²⟩`
converges to `4 A²`, where `A²`, `B²`, `C²` are `skPairLimitVariance`, `skSingleLimitVariance` and
`skGlobalLimitVariance`, and `M 𝔼 ⟨|R₁₂ - q|³⟩` converges to `0`.

The cavity equations determine the second moments up to a multiple of the third moment, which is of
the order `M^{-3/2}`. -/
theorem tendsto_mul_sk_overlap_second_moments {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat V : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hV : V = skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
      skGlobalLimitVariance β q qhat)
    (ν₂ : (N : ℕ) → ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : ∀ N, skReplicaAverage% N β h (ν₂ N) 2)
    (ν₄ : (N : ℕ) → ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : ∀ N, skReplicaAverage% N β h (ν₄ N) 4) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2))
        atTop (𝓝 V) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₄ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2))
        atTop (𝓝 (4 * skPairLimitVariance β q qhat)) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))
        atTop (𝓝 0) := by
  have hfix := hΘ.fixedPoint hx
  obtain ⟨δ, hδ, hAT⟩ := hΘ.exists_almeidaThouless_le
  obtain ⟨hD₁, hD₂⟩ := le_abs_one_sub_of_almeidaThouless_le hfix (hAT hx)
  rw [hqhat] at hD₁ hD₂
  obtain ⟨K, hK, hrem⟩ := sk_overlap_second_moments_remainders hfix hqhat
    (abs_pos.1 (hδ.trans_le hD₁)) (abs_pos.1 (hδ.trans_le hD₂)) hV
  obtain ⟨K₃, -, hthird⟩ := hΘ.exists_abs_moment_le 3
  have hD (N : ℕ) := hthird β h q hx N _ (hν₂ N)
  have herr (N : ℕ) : K * ((√((N : ℝ) + 1))⁻¹ ^ 3 + ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) ≤
      K * (1 + K₃) / √((N : ℝ) + 1) ^ 3 := by
    rw [mul_div_assoc, add_div, one_div, ← inv_pow]
    gcongr
    exact hD N
  refine ⟨tendsto_mul_of_abs_sub_div_le fun N => (hrem N _ (hν₂ N) _ (hν₄ N)).2.trans (herr N),
    tendsto_mul_of_abs_sub_div_le (C := K * (1 + K₃)) fun N => ?_,
    tendsto_mul_of_abs_sub_div_le (C := K₃) fun N => ?_⟩
  · rw [mul_div_right_comm]
    exact (hrem N _ (hν₂ N) _ (hν₄ N)).1.trans (herr N)
  · rw [zero_div, sub_zero,
      abs_of_nonneg (sk_avg_nonneg N β h 2 _ (hν₂ N) _ fun σ => by positivity)]
    exact hD N

/-- **The second moment of the overlap below the de Almeida–Thouless line.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)` and `q̂ = 𝔼 tanh⁴ (β √q Z + h)`, and assume the strict de
Almeida–Thouless condition `β² (1 - 2q + q̂) < 1`. For the SK model with `M = N + 1` spins
`M 𝔼 ⟨(R₁₂ - q)²⟩` converges to `V = A² + 2B² + C²`, `M 𝔼 ⟨((σ¹ - σ²)⬝(σ³ - σ⁴) / M)²⟩`
converges to `4 A²`, where `A²`, `B²`, `C²` are `skPairLimitVariance`, `skSingleLimitVariance` and
`skGlobalLimitVariance`, and `M 𝔼 ⟨|R₁₂ - q|³⟩` converges to `0`. This is
`tendsto_mul_sk_overlap_second_moments` for the set with the single point `(β, h, q)`. -/
theorem tendsto_mul_sk_overlap_second_moments_of_almeidaThouless_lt_one {β h q qhat V : ℝ}
    (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * (1 - 2 * q + qhat) < 1)
    (hV : V = skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
      skGlobalLimitVariance β q qhat)
    (ν₂ : (N : ℕ) → ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : ∀ N, skReplicaAverage% N β h (ν₂ N) 2)
    (ν₄ : (N : ℕ) → ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : ∀ N, skReplicaAverage% N β h (ν₄ N) 4) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2))
        atTop (𝓝 V) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₄ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2))
        atTop (𝓝 (4 * skPairLimitVariance β q qhat)) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))
        atTop (𝓝 0) :=
  tendsto_mul_sk_overlap_second_moments (isUniformlyReplicaSymmetric_singleton hh hfix
    (by rwa [integral_one_sub_tanh_sq_sq_eq, hfix, hqhat])) rfl hqhat hV ν₂ hν₂ ν₄ hν₄

end SpinGlasses

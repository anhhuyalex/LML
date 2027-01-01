/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSELimit

/-!
# The optimal error in the spiked Wishart model

Let `Y = √(lam / n) u v^T + Z` be the `m × n` observation of the spiked Wishart model, with
`m / n → α > 0`. This file computes the limit of the minimum mean square error of the matrix
`u v^T` for all but countably many signal-to-noise ratios `lam`. The limit is
`E[u²] E[v²] - q₁ q₂`, where `(q₁, q₂)` solves the fixed-point equations of state evolution
`q₁ = Q₁(lam q₂)` and `q₂ = Q₂(lam α q₁)` and attains the value of the replica-symmetric formula.
Here `Q₁` and `Q₂` are the overlaps of the scalar channels with the two priors.

The error is a derivative of the free entropy in `lam`. The free entropies are convex in `lam`, so
it is enough to differentiate the limit. Every solution of the fixed-point equations gives a convex
function of `lam` below the formula, and there is a solution for which the two functions touch.

## Main results

* `ProbabilityTheory.tendsto_mmse_spikeWishart`: the limit of the optimal error.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Theorem 1 and Proposition 2.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {lam α : ℝ}

/-! ### The optimal error -/

section Error

variable {κ : Type*} {l : Filter κ} {ι₁ ι₂ : κ → Type*} [∀ i, Fintype (ι₁ i)]
  [∀ i, Fintype (ι₂ i)] {R : ℝ}

/-- **The optimal error in the spiked Wishart model.** For bounded priors let `|ι₁ i| → ∞` and
`|ι₁ i| / |ι₂ i| → α > 0`, and let the replica-symmetric formula be differentiable at `lam > 0`. Let
`(q₁, q₂)` be the optimal overlaps. Then the mean square
error per entry of the posterior mean of the matrix `u v^T` tends to `E[u²] E[v²] - q₁ q₂`. -/
theorem tendsto_mmse_spikeWishart [∀ i, Nonempty (ι₂ i)] (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R)
    (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (hlam : 0 < lam) (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) {q₁ q₂ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    Tendsto (fun i => ((Fintype.card (ι₁ i) : ℝ) * Fintype.card (ι₂ i))⁻¹ * ∑ k : ι₁ i × ι₂ i,
      ∫ p, (p.1.1 k.1 * p.1.2 k.2 - separableMean
          ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
          (fun _ => √(lam / Fintype.card (ι₂ i))) (fun k x => x.1 k.1 * x.2 k.2) p.1 p.2 k) ^ 2
        ∂((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).prod
          (Measure.pi fun _ => gaussianReal 0 1)) l
      (𝓝 ((∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) - q₁ * q₂)) := by
  have h₁ := integrable_sq_of_ae_abs_le hμ₁
  have h₂ := integrable_sq_of_ae_abs_le hμ₂
  have h := tendsto_mul_sum_integral_sq_sub_separableMean (l := l)
    (ν := fun i => (Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
    (u := fun i (k : ι₁ i × ι₂ i) x => x.1 k.1 * x.2 k.2) (B := fun _ => R * R)
    (c := fun i _ => √(1 / Fintype.card (ι₂ i))) (r := fun i => (Fintype.card (ι₁ i) : ℝ)⁻¹)
    (fun i k => by fun_prop) (fun i => ae_abs_mul_le_prod_pi hμ₁ hμ₂) (fun i k => sqrt_nonneg _)
    (fun i => by positivity) le_rfl ⟨hlam, lt_add_one lam⟩
    (g := fun y => α⁻¹ * spikeWishartRSFreeEntropy μ₁ μ₂ y α) (fun y hy => ?_)
    (hdiff.const_mul α⁻¹) (s := (∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂) ?_
  · rw [deriv_const_mul _ hdiff, deriv_spikeWishartRSFreeEntropy h₁ h₂ hlam hα.le hdiff hq]
      at h
    convert h using 2 with i
    · simp only [sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / Fintype.card (ι₂ i)), ← Finset.mul_sum,
        ← sqrt_mul hlam.le, mul_one_div]
      rw [mul_inv, one_div, mul_assoc]
    · field_simp
  · refine ((hlim.inv₀ hα.ne').mul
      (tendsto_freeEntropy_spikeWishart h₁ h₂ hy.1.le hlim hcard)).congr fun i => ?_
    have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [separableFreeEntropy_congr_mul _ (a' := fun _ => √y * √(1 / Fintype.card (ι₂ i)))
      (u' := fun k x => x.1 k.1 * x.2 k.2) fun k x => by
        rw [spikeWishartSignal_def, ← sqrt_mul hy.1.le]
        ring_nf]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard.eventually_gt_atTop 0] with i hi
    have hm : (Fintype.card (ι₁ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
    have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [integral_sq_mul_prod_pi, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / Fintype.card (ι₂ i)),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp

end Error

end ProbabilityTheory

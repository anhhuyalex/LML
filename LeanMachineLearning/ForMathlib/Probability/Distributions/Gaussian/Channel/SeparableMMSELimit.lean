/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableIMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE

/-!
# The limit of the minimum mean square error from the limit of the free entropy

Consider a sequence of Gaussian channels `Y_k = √lam c_k u_k(ξ) + z_k` with a growing number of
observations. By the I-MMSE relation the derivative of the free entropy in the signal-to-noise ratio
`lam` is half the weighted sum of the second moments of the posterior means `⟨u_k⟩`. The free
entropy is convex in `lam`. So if the normalized free entropies converge to a function `g` near a
point where `g` is differentiable, then the second moments converge to `2 g'`, and the error of the
posterior means converges to the limit of the second moments of the features minus `2 g'`.

This reduces the optimal error of a model to its free entropy, for example for spiked matrices.

## Main results

* `ProbabilityTheory.tendsto_mul_sum_integral_sq_separableMean`: the limit of the second moments of
  the posterior means.
* `ProbabilityTheory.tendsto_mul_sum_integral_sq_sub_separableMean`: the limit of the error.

## References

* D. Guo, S. Shamai and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory 51 (2005), for the derivative of the free entropy.
* M. Lelarge and L. Miolane, *Fundamental limits of symmetric low-rank matrix estimation*,
  Probab. Theory Related Fields 173 (2019), for the use of convexity in spiked matrix models.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {T : Type*} {l : Filter T} {K α : T → Type*} [∀ i, Fintype (K i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
  {ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)] {u : ∀ i, K i → α i → ℝ}
  {c : ∀ i, K i → ℝ} {r : T → ℝ} {g : ℝ → ℝ} {a b lam : ℝ}

/-- **The limit of the second moments of the posterior means.** Let the free entropies of the
channels `Y_k = √y c_k u_k(ξ) + z_k`, multiplied by normalizing factors `r i ≥ 0`, converge to `g y`
for every `y ∈ (a, b)`, where `0 ≤ a`. If `g` is differentiable at `lam ∈ (a, b)`, then
`r i * ∑ k, c_k² E ⟨u_k⟩²` converges to `2 g' lam`. The features `u_k` are square-integrable. -/
theorem tendsto_mul_sum_integral_sq_separableMean (hu : ∀ i k, Measurable (u i k))
    (h2 : ∀ i k, MemLp (u i k) 2 (ν i)) (hc : ∀ i k, 0 ≤ c i k) (hr : ∀ i, 0 ≤ r i)
    (ha : 0 ≤ a) (hlam : lam ∈ Ioo a b) (hlim : ∀ y ∈ Ioo a b, Tendsto
      (fun i => r i * separableFreeEntropy (ν i) (fun k => √y * c i k) (u i)) l (𝓝 (g y)))
    (hg : DifferentiableAt ℝ g lam) :
    Tendsto (fun i => r i * ∑ k, c i k ^ 2 *
      ∫ p, separableMean (ν i) (fun k => √lam * c i k) (u i) p.1 p.2 k ^ 2
        ∂(ν i).prod (Measure.pi fun _ : K i => gaussianReal 0 1)) l (𝓝 (2 * deriv g lam)) := by
  have e (i : T) (y : ℝ) : (fun k => √(0 + y * c i k ^ 2)) = fun k => √y * c i k :=
    funext fun k => by rw [zero_add, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (hc i k)]
  have hconv (i : T) := convexOn_separableFreeEntropy_sqrt (hu i) (h2 i) (b := fun _ => 0)
    (fun _ => le_rfl) fun k => sq_nonneg (c i k)
  have hderiv (i : T) := hasDerivAt_separableFreeEntropy_sqrt (hu i) (h2 i) (b := fun _ => 0)
    (fun _ => le_rfl) (fun k => sq_nonneg (c i k)) (ha.trans_lt hlam.1)
  simp only [e] at hconv hderiv
  have h := (tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo hlam
    (.of_forall fun i => ((hconv i).subset (fun y (hy : y ∈ Ioo a b) => ha.trans hy.1.le)
      (convex_Ioo a b)).smul (hr i))
    (.of_forall fun i => (hderiv i).const_mul (r i)) hlim hg).const_mul 2
  refine h.congr fun i => ?_
  rw [mul_left_comm, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

/-- **The limit of the error of the posterior means.** In the situation of
`tendsto_mul_sum_integral_sq_separableMean` let the normalized sum of the second moments of the
features converge to `s`. Then the normalized error `r i * ∑ k, c_k² E (u_k - ⟨u_k⟩)²` converges to
`s - 2 g' lam`. -/
theorem tendsto_mul_sum_integral_sq_sub_separableMean (hu : ∀ i k, Measurable (u i k))
    (h2 : ∀ i k, MemLp (u i k) 2 (ν i)) (hc : ∀ i k, 0 ≤ c i k) (hr : ∀ i, 0 ≤ r i)
    (ha : 0 ≤ a) (hlam : lam ∈ Ioo a b) (hlim : ∀ y ∈ Ioo a b, Tendsto
      (fun i => r i * separableFreeEntropy (ν i) (fun k => √y * c i k) (u i)) l (𝓝 (g y)))
    (hg : DifferentiableAt ℝ g lam) {s : ℝ}
    (hs : Tendsto (fun i => r i * ∑ k, c i k ^ 2 * ∫ x, u i k x ^ 2 ∂ν i) l (𝓝 s)) :
    Tendsto (fun i => r i * ∑ k, c i k ^ 2 *
      ∫ p, (u i k p.1 - separableMean (ν i) (fun k => √lam * c i k) (u i) p.1 p.2 k) ^ 2
        ∂(ν i).prod (Measure.pi fun _ : K i => gaussianReal 0 1)) l
      (𝓝 (s - 2 * deriv g lam)) := by
  refine (hs.sub (tendsto_mul_sum_integral_sq_separableMean hu h2 hc hr ha hlam hlim hg)).congr
    fun i => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [integral_sq_sub_separableMean_eq (hu i) _ k (h2 i k), mul_sub]

end ProbabilityTheory

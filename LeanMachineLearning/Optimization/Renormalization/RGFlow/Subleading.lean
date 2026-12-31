/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.RGFlow.DepthInduction
public import LeanMachineLearning.Optimization.Renormalization.RGFlow.FourPointVertex

/-!
# Subleading corrections: the kernel and the next-to-leading-order metric

* `RGFlow.kernel`: the limit of the mean metric for infinite width, defined by its recursion,
  Roberts--Yaida, arXiv 2106.10165v2, (4.114).
* `RGFlow.tendsto_nloMetric_succ`: the recursion (4.115) for the coefficient of the inverse width in
  the mean metric, as a limit along a family of layers. Its proof is not formalized.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter NeuralNetwork Renormalization
open scoped ENNReal NNReal Topology

namespace RGFlow

universe uA

variable {A : Type uA} [Fintype A] [DecidableEq A]

/-- **The kernel.** The width-independent ("infinite-width") recursion for the mean metric,
obtained from `meanMetric_sub_gaussianExpectation_isBigO` by dropping its `O(1/n)` remainder:
`K 0` is the first layer's exact (fixed-dataset) metric, and each subsequent layer's kernel is the
Gaussian expectation of the activation product under the previous layer's kernel.

The factor is the weight variance `C_W` itself. The division by the width in `stochasticMetric` is
compensated by the sum over the neurons.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.114). -/
def kernel (K0 : Matrix A A ℝ) (p : ℕ → InitHyperparams) (σ : ℝ → ℝ) : ℕ → Matrix A A ℝ
  | 0 => K0
  | ℓ + 1 => fun a₁ a₂ =>
      (p (ℓ + 1)).biasVariance +
        (p (ℓ + 1)).weightVariance *
          ∫ z, σ (z.ofLp a₁) * σ (z.ofLp a₂) ∂multivariateGaussian 0 (kernel K0 p σ ℓ)

@[simp] theorem kernel_zero (K0 : Matrix A A ℝ) (p : ℕ → InitHyperparams) (σ : ℝ → ℝ) :
    kernel K0 p σ 0 = K0 := rfl

theorem kernel_succ (K0 : Matrix A A ℝ) (p : ℕ → InitHyperparams) (σ : ℝ → ℝ) (ℓ : ℕ) (a₁ a₂ : A) :
    kernel K0 p σ (ℓ + 1) a₁ a₂ =
      (p (ℓ + 1)).biasVariance +
        (p (ℓ + 1)).weightVariance *
          ∫ z, σ (z.ofLp a₁) * σ (z.ofLp a₂) ∂multivariateGaussian 0 (kernel K0 p σ ℓ) := rfl

/-- The expectation under the centered Gaussian law with covariance `K`. -/
local notation "⟪" f "⟫[" K "]" => ∫ z, f z ∂multivariateGaussian 0 K

/-- **Recursion of the next-to-leading-order metric.** Let the mean metric of a family of layers be
`K + Σ / n + o(1 / n)` with the kernel `K` of layer `ℓ`, and let the vertex converge to `V`. Then
the mean metric of the next layer is `K' + Σ' / n + o(1 / n)` with the next kernel `K'`, and `Σ'` is
`C_W` times an expression that is linear in `Σ` and in `V`. Here `n t` is the width of the layer
below. The source divides by the width `m t` of the middle layer instead, so its coefficient is
`Σ'` times `m t / n t`.

The hypothesis `hmom` says that the moments of order at least three of the fluctuation of the
stochastic metric are `o(1 / n)`. For averages of `n` independent variables they have the order
`n ^ (-3 / 2)`. With `u = K⁻¹ z` the brackets are the ones of the source with the indices raised by
the inverse kernel.

`Σ` and `V` must be the coefficients of the expansion: for arbitrary matrices the recursion is
false, see `exists_nloMetric_succ_ne`.

Informal proof: the next mean metric is `C_b + C_W E[f(Ĝ)]` with `f(S) = ⟨σ_a σ_b⟩_S`. Expand `f` at
`K` to second order. The first derivative gives the term with `Σ`, the second derivative gives the
two terms with `V`. The proof is not formalized.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.115). -/
theorem tendsto_nloMetric_succ {τ : Type*} {l : Filter τ} {n m : τ → ℕ}
    {ν : ∀ t, Measure (A → Fin (n t) → ℝ)} [∀ t, IsProbabilityMeasure (ν t)]
    {K0 : Matrix A A ℝ} {p : ℕ → InitHyperparams} {σ : ℝ → ℝ} {ℓ : ℕ} {nlo : Matrix A A ℝ}
    {V : A → A → A → A → ℝ} (hσ : Measurable σ)
    (hgrow : ∃ (C : ℝ) (k : ℕ), ∀ x, |σ x| ≤ C * (1 + |x|) ^ k)
    (hn : Tendsto n l atTop) (hm : ∀ t, m t ≠ 0) (hK : (kernel K0 p σ ℓ).PosDef)
    (hnlo : ∀ a b, Tendsto (fun t => (n t : ℝ) * (meanMetric (ν t) (p ℓ) σ a b -
      kernel K0 p σ ℓ a b)) l (𝓝 (nlo a b)))
    (hV : ∀ a b c d, Tendsto (fun t => fourPointVertex (ν t) (n t) (p ℓ) σ a b c d) l
      (𝓝 (V a b c d)))
    (hint : ∀ a b, ∀ q : ℕ, ∀ t,
      Integrable (fun z => |stochasticMetric (p ℓ) σ z a b| ^ q) (ν t))
    (hmom : ∀ a b, ∀ q : ℕ, 3 ≤ q →
      (fun t => ∫ z, |stochasticMetric (p ℓ) σ z a b - meanMetric (ν t) (p ℓ) σ a b| ^ q ∂ν t)
        =o[l] fun t => (n t : ℝ)⁻¹)
    (a₁ a₂ : A) :
    Tendsto (fun t => (n t : ℝ) * (meanMetric ((nextLayerLaw (ν t) (p ℓ) σ (Fin (m t))).map
        fun w a j => (w j).ofLp a) (p (ℓ + 1)) σ a₁ a₂ - kernel K0 p σ (ℓ + 1) a₁ a₂)) l
      (𝓝 ((p (ℓ + 1)).weightVariance *
        (1 / 2 * ∑ b₁, ∑ b₂, nlo b₁ b₂ *
          ⟪fun z => σ (z a₁) * σ (z a₂) *
            (((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₁) * ((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₂) -
              (kernel K0 p σ ℓ)⁻¹ b₁ b₂)⟫[kernel K0 p σ ℓ] +
        ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
          (1 / 8 * V b₁ b₂ b₃ b₄ *
            ⟪fun z => σ (z a₁) * σ (z a₂) *
              ((((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₁) * ((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₂) -
                (kernel K0 p σ ℓ)⁻¹ b₁ b₂) *
              (((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₃) * ((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₄) -
                (kernel K0 p σ ℓ)⁻¹ b₃ b₄))⟫[kernel K0 p σ ℓ] +
          1 / 4 * V b₁ b₃ b₂ b₄ * (kernel K0 p σ ℓ)⁻¹ b₃ b₄ *
            ⟪fun z => σ (z a₁) * σ (z a₂) *
              (-2 * (((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₁) *
                ((kernel K0 p σ ℓ)⁻¹.mulVec z.ofLp b₂)) +
                (kernel K0 p σ ℓ)⁻¹ b₁ b₂)⟫[kernel K0 p σ ℓ])))) := by
  sorry

/-- **The next-to-leading-order recursion is false for arbitrary matrices.** An earlier version of
the statement asserted it for every sequence `nlo` of matrices and every `V`, without the condition
that they are the coefficients of an expansion in the inverse width. With `V = 0` and `nlo ℓ = 0`
the right side is `0`, whereas `nlo (ℓ + 1)` is arbitrary. -/
theorem exists_nloMetric_succ_ne :
    ∃ (K : Matrix Unit Unit ℝ) (nlo nlo' : Matrix Unit Unit ℝ) (V : Unit → Unit → Unit → Unit → ℝ),
      ∀ (C : ℝ) (σ : ℝ → ℝ) (a₁ a₂ : Unit), nlo' a₁ a₂ ≠ C *
        (1 / 2 * ∑ b₁, ∑ b₂, nlo b₁ b₂ *
          ⟪fun z => σ (z a₁) * σ (z a₂) * ((K⁻¹.mulVec z.ofLp b₁) * (K⁻¹.mulVec z.ofLp b₂) -
            K⁻¹ b₁ b₂)⟫[K] +
        ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
          (1 / 8 * V b₁ b₂ b₃ b₄ *
            ⟪fun z => σ (z a₁) * σ (z a₂) *
              (((K⁻¹.mulVec z.ofLp b₁) * (K⁻¹.mulVec z.ofLp b₂) - K⁻¹ b₁ b₂) *
              ((K⁻¹.mulVec z.ofLp b₃) * (K⁻¹.mulVec z.ofLp b₄) - K⁻¹ b₃ b₄))⟫[K] +
          1 / 4 * V b₁ b₃ b₂ b₄ * K⁻¹ b₃ b₄ *
            ⟪fun z => σ (z a₁) * σ (z a₂) * (-2 * ((K⁻¹.mulVec z.ofLp b₁) *
              (K⁻¹.mulVec z.ofLp b₂)) + K⁻¹ b₁ b₂)⟫[K])) :=
  ⟨1, 0, fun _ _ => 1, fun _ _ _ _ => 0, by simp⟩

end RGFlow

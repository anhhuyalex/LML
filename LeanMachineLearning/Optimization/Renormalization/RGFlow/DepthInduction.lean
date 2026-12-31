/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.RGFlow.FourPointVertex
public import LeanMachineLearning.Optimization.Renormalization.NearlyGaussian

/-!
# Depth induction: the kernel and vertex recursions

This file states the recursions of the mean metric and of the four-point vertex from one layer to
the next, Roberts--Yaida, arXiv 2106.10165v2, (4.86) and (4.90), as bounds along a family of layers
whose width tends to infinity.

The family is given by the law `ν t` of the batch of preactivations of the layer below, of width
`n t`, along an arbitrary filter. The layer in the middle has width `m t`, the stochastic metric
`stochasticMetric p σ` of the batch as conditional covariance, and hence the mean metric
`meanMetric (ν t) p σ`. The hypotheses bound the moments of the fluctuation of the stochastic metric
by powers of `1 / n t`. They hold for the averages over the neurons of a wide network, and for the
layers above by the induction of the source.

`OrderOneLayer` is a condition on one layer of fixed width: the mean metric is positive definite and
the entries of the stochastic metric are square integrable. The quartic potential is then
nonnegative, because it is a variance, and
`Renormalization.EvenAction.connectedCorrelatorHierarchy` applies. The condition does not say that
quantities are bounded for large width.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter NeuralNetwork Renormalization
open scoped ENNReal NNReal Topology

namespace RGFlow

universe uA uI

variable {A : Type uA} {ι : Type uI} [Fintype ι] [Fintype A]

/-- **Regularity of one layer.** The mean metric is positive definite and the entries of the
stochastic metric are square integrable. The second condition gives the vertex, a covariance of two
entries, its meaning. The potential of the quartic coupling is then nonnegative, because it is a
variance, see `potential_quarticCouplingOfLayer_nonneg`.

The second condition is ours. Roberts--Yaida, arXiv 2106.10165v2, Section 4.3, define the vertex in
(4.76) and do not state a moment condition.

Positive definiteness alone is not enough. Informal argument, not formalized: take one sample and
an entry `Ĝ` of the stochastic metric that is integrable but not square integrable. In Lean the
integral of `Ĝ ^ 2` is then zero by convention, so the potential is
`-(1 / 8) * (∫ Ĝ) ^ 2 * z ^ 4`, which is negative for `z ≠ 0`. -/
def OrderOneLayer (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ) : Prop :=
  (meanMetric ν p σ).PosDef ∧ ∀ a b, MemLp (fun z => stochasticMetric p σ z a b) 2 ν

omit [Fintype A] in
/-- The defining formula of `OrderOneLayer`, for rewriting. -/
theorem orderOneLayer_def (ν : Measure (A → ι → ℝ)) (p : InitHyperparams) (σ : ℝ → ℝ) :
    OrderOneLayer ν p σ ↔ (meanMetric ν p σ).PosDef ∧
      ∀ a b, MemLp (fun z => stochasticMetric p σ z a b) 2 ν := Iff.rfl

/-- The even action with the inverse of the mean metric as precision matrix and with the coupling
`QuarticCouplingOfLayer` is hierarchically nearly Gaussian. This is a case of
`Renormalization.EvenAction.connectedCorrelatorHierarchy`, whose proof is not complete.

The precision matrix of a Gaussian law is the inverse of its covariance, so the mean metric itself
would be wrong here. As in `fourthCumulant_ofLayer_isBigO`, the law of this action is not the law of
the layer, because the quartic term has the opposite sign. -/
theorem hierarchicallyNearlyGaussian_of_orderOneLayer [DecidableEq A]
    (ν : Measure (A → ι → ℝ)) [IsProbabilityMeasure ν] (n : ℕ) (p : InitHyperparams) (σ : ℝ → ℝ)
    (h : OrderOneLayer ν p σ) :
    HierarchicallyNearlyGaussian
      (EvenAction.ofQuartic (meanMetric ν p σ)⁻¹ (QuarticCouplingOfLayer ν n p σ)).measure
      (fun a z => z.ofLp a)
      (nhdsWithin 0 (Set.Ici 0)) := by
  refine EvenAction.connectedCorrelatorHierarchy _ h.1.inv fun m hm z => ?_
  obtain rfl : m = 2 := by simpa [EvenAction.ofQuartic] using hm
  exact potential_quarticCouplingOfLayer_nonneg n h.2 z

section Recursion

variable [DecidableEq A]

/-- The expectation under the centered Gaussian law with covariance `K`. -/
local notation "⟪" f "⟫[" K "]" => ∫ z, f z ∂multivariateGaussian 0 K

variable {τ : Type*} {l : Filter τ} {n m : τ → ℕ} {ν : ∀ t, Measure (A → Fin (n t) → ℝ)}
  {p p' : InitHyperparams} {σ : ℝ → ℝ} {K : Matrix A A ℝ}

/-- **Recursion of the mean metric.** Let the mean metrics `G t` of a family of layers converge to a
positive definite matrix, and let all moments of order at least two of the fluctuation of the
stochastic metric be of order `1 / n t`. Then the mean metric of the next layer is
`C_b + C_W ⟨σ_a σ_b⟩_{G t}` up to an error of order `1 / n t`.

Informal proof: the next mean metric is `C_b + C_W E[f(Ĝ)]` with `f(S) = ⟨σ_a σ_b⟩_S`. The function
`f` is smooth near a positive definite matrix and grows at most polynomially. In the expansion of
`f` at `G t` the linear term has expectation zero, and the rest is of the order of the second moment
of the fluctuation. The proof is not formalized.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.86). -/
theorem meanMetric_sub_gaussianExpectation_isBigO
    [∀ t, IsProbabilityMeasure (ν t)] (hσ : Measurable σ)
    (hgrow : ∃ (C : ℝ) (k : ℕ), ∀ x, |σ x| ≤ C * (1 + |x|) ^ k)
    (hn : Tendsto n l atTop) (hm : ∀ t, m t ≠ 0) (hK : K.PosDef)
    (hG : ∀ a b, Tendsto (fun t => meanMetric (ν t) p σ a b) l (𝓝 (K a b)))
    (hint : ∀ a b, ∀ q : ℕ, ∀ t, Integrable (fun z => |stochasticMetric p σ z a b| ^ q) (ν t))
    (hmom : ∀ a b, ∀ q : ℕ, 2 ≤ q →
      (fun t => ∫ z, |stochasticMetric p σ z a b - meanMetric (ν t) p σ a b| ^ q ∂ν t) =O[l]
        fun t => (n t : ℝ)⁻¹)
    (a b : A) :
    (fun t => meanMetric ((nextLayerLaw (ν t) p σ (Fin (m t))).map fun w a j => (w j).ofLp a)
        p' σ a b -
      (p'.biasVariance + p'.weightVariance *
        ⟪fun z => σ (z a) * σ (z b)⟫[meanMetric (ν t) p σ])) =O[l] fun t => (n t : ℝ)⁻¹ := by
  sorry

/-- **Recursion of the four-point vertex.** Under the hypotheses of the source on the width, the
vertex of the next layer has two leading terms. The first comes from one neuron, and the second,
with the factor `m t / n t`, from pairs of different neurons.

The hypotheses are bounds for the fluctuation of the stochastic metric: the moments of order at
least four are of order `(n t)⁻²`, and so are the mixed third moments. For averages of `n`
independent variables they hold, since a centered moment of order `q` has the order `n ^ (-q / 2)`
and a mixed third moment has the order `n ^ (-2)`. The widths are comparable, as in (4.84).

With `u = G⁻¹ z`, the factor `u_{b₁} u_{b₂} - (G⁻¹)_{b₁ b₂}` is the one of the source with the
indices raised by the inverse metric.

Informal proof: the preactivations of different neurons are independent given `Ĝ`. Hence the vertex
is `C_W² (E[f₁₂₃₄(Ĝ)] - E[f₁₂(Ĝ)] E[f₃₄(Ĝ)] + (m - 1) Cov(f₁₂(Ĝ), f₃₄(Ĝ)))` with the Gaussian
expectations `f` as functions of the covariance. Expand them at `G t` as in
`meanMetric_sub_gaussianExpectation_isBigO`. The proof is not formalized.

Source: Roberts--Yaida, arXiv 2106.10165v2, (4.90), multiplied by the width of the layer. -/
theorem fourPointVertex_sub_gaussianExpectation_isBigO
    [∀ t, IsProbabilityMeasure (ν t)] (hσ : Measurable σ)
    (hgrow : ∃ (C : ℝ) (k : ℕ), ∀ x, |σ x| ≤ C * (1 + |x|) ^ k)
    (hn : Tendsto n l atTop) (hm : ∀ t, m t ≠ 0)
    (hmn : (fun t => (m t : ℝ)) =O[l] fun t => (n t : ℝ)) (hK : K.PosDef)
    (hG : ∀ a b, Tendsto (fun t => meanMetric (ν t) p σ a b) l (𝓝 (K a b)))
    (hint : ∀ a b, ∀ q : ℕ, ∀ t, Integrable (fun z => |stochasticMetric p σ z a b| ^ q) (ν t))
    (hmom : ∀ a b, ∀ q : ℕ, 4 ≤ q →
      (fun t => ∫ z, |stochasticMetric p σ z a b - meanMetric (ν t) p σ a b| ^ q ∂ν t) =O[l]
        fun t => (n t : ℝ)⁻¹ ^ 2)
    (hthird : ∀ a b : Fin 3 → A,
      (fun t => ∫ z, ∏ r, (stochasticMetric p σ z (a r) (b r) - meanMetric (ν t) p σ (a r) (b r))
        ∂ν t) =O[l] fun t => (n t : ℝ)⁻¹ ^ 2)
    (a₁ a₂ a₃ a₄ : A) :
    (fun t => fourPointVertex ((nextLayerLaw (ν t) p σ (Fin (m t))).map fun w a j => (w j).ofLp a)
        (m t) p' σ a₁ a₂ a₃ a₄ -
      (p'.weightVariance : ℝ) ^ 2 *
        (⟪fun z => σ (z a₁) * σ (z a₂) * (σ (z a₃) * σ (z a₄))⟫[meanMetric (ν t) p σ] -
          ⟪fun z => σ (z a₁) * σ (z a₂)⟫[meanMetric (ν t) p σ] *
            ⟪fun z => σ (z a₃) * σ (z a₄)⟫[meanMetric (ν t) p σ] +
          (m t : ℝ) / (4 * n t) * ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
            fourPointVertex (ν t) (n t) p σ b₁ b₂ b₃ b₄ *
            ⟪fun z => σ (z a₁) * σ (z a₂) *
              (((meanMetric (ν t) p σ)⁻¹.mulVec z.ofLp b₁) *
                ((meanMetric (ν t) p σ)⁻¹.mulVec z.ofLp b₂) -
                (meanMetric (ν t) p σ)⁻¹ b₁ b₂)⟫[meanMetric (ν t) p σ] *
            ⟪fun z => σ (z a₃) * σ (z a₄) *
              (((meanMetric (ν t) p σ)⁻¹.mulVec z.ofLp b₃) *
                ((meanMetric (ν t) p σ)⁻¹.mulVec z.ofLp b₄) -
                (meanMetric (ν t) p σ)⁻¹ b₃ b₄)⟫[meanMetric (ν t) p σ])) =O[l]
      fun t => (n t : ℝ)⁻¹ := by
  sorry

end Recursion

omit [Fintype A] in
/-- **Order-one statistics propagate to every finite depth.**

Given a sequence of layers in which `OrderOneLayer` passes from each layer to the next, the
hypothesis `hstep`, and whose first layer satisfies it, every layer satisfies it. In the first layer
the metric is the covariance of the fixed dataset. It is not random, so its entries are square
integrable, but it has to be positive definite. The proof is ordinary `Nat` induction
with the same inductive step `hstep` at every depth.

Source: the inductive proof described in the paragraph following `eq:wide-regime` and concluded at
`eq:V-recursion-tree-redux`. -/
theorem orderOneLayer_of_le
    (ν : ℕ → Measure (A → ι → ℝ)) (p : ℕ → InitHyperparams) (σ : ℝ → ℝ)
    (h0 : OrderOneLayer (ν 0) (p 0) σ)
    (hstep : ∀ ℓ, OrderOneLayer (ν ℓ) (p ℓ) σ → OrderOneLayer (ν (ℓ + 1)) (p (ℓ + 1)) σ) :
    ∀ ℓ, OrderOneLayer (ν ℓ) (p ℓ) σ := by
  intro ℓ
  induction ℓ with
  | zero => exact h0
  | succ ℓ ih => exact hstep ℓ ih

end RGFlow

/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.InverseGramTrace
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FeatureBottleneckLimits
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DoubleDescentLimits

/-!
# Ridgeless regression on an arbitrary random target and feature distribution

Least squares on the features `X S`, with `X` Gaussian of `m` samples and `S` an independent
`n₀ × n` matrix of full column rank with **any** law. With `n → ∞`, `n / m → δ < 1`, and the squared
distance from the teacher `θ` to the column space of `S` converging in probability to `a`, the risk
converges in probability to `a / (1 - δ) + σ² δ / (1 - δ)`: the unexplained part of the teacher acts
as extra noise. Only that geometric quantity depends on the features.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_risk_deviation_of_residual`
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

/-- The squared distance from `θ` to the column space of `S`. -/
local notation "resid[" θ ", " S "]" =>
  ((1 - gramProjector (Matrix.of S)) *ᵥ θ) ⬝ᵥ ((1 - gramProjector (Matrix.of S)) *ᵥ θ)

/-- The bias of least squares on the features `X S`. -/
local notation "bias[" θ ", " X ", " S "]" =>
  ((Matrix.of S * (((Matrix.of X * Matrix.of S)ᵀ * (Matrix.of X * Matrix.of S))⁻¹ *
      (Matrix.of X * Matrix.of S)ᵀ)) * Matrix.of X - 1) *ᵥ θ ⬝ᵥ
    ((Matrix.of S * (((Matrix.of X * Matrix.of S)ᵀ * (Matrix.of X * Matrix.of S))⁻¹ *
      (Matrix.of X * Matrix.of S)ᵀ)) * Matrix.of X - 1) *ᵥ θ

/-- **Ridgeless regression on random features of any law.** Let the target `θ` and the features `S`
have any joint law, independent of the Gaussian data. With `n → ∞`, `n / m → δ < 1` and the squared
distance from `θ` to the column space of `S` converging in probability to `a`, the risk converges in
probability to `a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_risk_deviation_of_residual {mm nn n0 : ℕ → ℕ} {δ a : ℝ} (σ_sq : ℝ)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (hδ1 : δ < 1) (hn : ∀ k, 0 < nn k) (hnm : ∀ k, nn k ≤ mm k) (hnn0 : ∀ k, nn k ≤ n0 k)
    (hnn : Tendsto nn atTop atTop)
    (hδ : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (θ : ∀ k, Ω k → Fin (n0 k) → ℝ) (S : ∀ k, Ω k → Fin (n0 k) → Fin (nn k) → ℝ)
    (hθ : ∀ k, Measurable (θ k)) (hSm : ∀ k, Measurable (S k))
    (hS : ∀ k, ∀ᵐ ω ∂μ k, IsUnit ((Matrix.of (S k ω))ᵀ * Matrix.of (S k ω)).det)
    (hres : ∀ ε, 0 < ε → Tendsto (fun k => μ k {ω | ε ≤ |resid[θ k ω, S k ω] - a|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n0 k].prod (μ k))
      {x | ε ≤ |conditionalRisk σ_sq (θ k x.2) (Matrix.of x.1) (Matrix.of (S k x.2)) -
        (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have hmm : Tendsto mm atTop atTop := tendsto_atTop_mono hnm hnn
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) × Ω k → ℝ,
      ∀ k x, Rb k x = bias[θ k x.2, x.1, S k x.2] :=
    ⟨fun k x => _, fun _ _ => rfl⟩
  have hbias : ∀ ε, 0 < ε → Tendsto (fun k => (γ[mm k, n0 k].prod (μ k))
      {x | ε ≤ ‖Rb k x - a / (1 - δ)‖}) atTop (𝓝 0) := fun ε hε => by
    simp only [hRb, Real.norm_eq_abs]
    exact tendsto_measure_bias_deviation_of_residual hδ1 hn hnm hnn hδ μ θ S hθ hSm hS hres hε
  simp only [← Real.norm_eq_abs, ← smul_eq_mul σ_sq]
  refine tendsto_measure_add_smul_deviation (fun k => γ[mm k, n0 k].prod (μ k))
    (fun k x => conditionalRisk σ_sq (θ k x.2) (Matrix.of x.1) (Matrix.of (S k x.2)))
    Rb
    (fun k x => (((Matrix.of x.1 * Matrix.of (S k x.2))ᵀ *
      (Matrix.of x.1 * Matrix.of (S k x.2)))⁻¹ *
        ((Matrix.of (S k x.2))ᵀ * Matrix.of (S k x.2))).trace) σ_sq (a / (1 - δ)) (δ / (1 - δ))
    (fun k x => by
      rw [hRb]
      exact conditionalRisk_of_feature σ_sq (θ k x.2) _ _ (le_min (hnm k) (hnn0 k)))
    hbias
    (fun ε hε => ?_) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_trace_inv_gram_deviation hδ1 hn hnm hmm hδ hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  exact measure_variance_trace_le (μ k) (hSm k) (hS k) (B := {y | ε ≤ |y - δ / (1 - δ)|})
    (measurableSet_le measurable_const (by fun_prop))

end LinearRegression.DoubleDescent

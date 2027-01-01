/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianSamplesStatistics
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.UniformSequence

/-!
# Ridge regression on random linear features at a positive ridge

Let the features of a sample be `z = M g`, where `g` is a standard Gaussian input and `M` is a
random matrix independent of the samples, for instance the transposed product of the weight matrices
of a deep linear random-feature network of any depth, with any structure and law of the weights. If
`‖M Mᵀ‖` is bounded with probability tending to one, then in the proportional regime the bias and
the
variance of ridge regression with penalty `λ > 0` are close, on average over `M`, to their
deterministic equivalents, which are functions of `S = M Mᵀ` alone:
`bias ≈ ν² tr (A G S G) / d / (1 - Υ)` and `variance ≈ Υ / (1 - Υ)`, where
`G = (S + ν)⁻¹`,
`Υ = tr (S G S G) / n` and `ν - λ = ν tr (S G) / n`. The signal covariance `A` may depend on `M`.

What remains for an explicit learning curve is the limit of the spectral statistics of `S`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_bias_randomFeatures`
* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_variance_randomFeatures`

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Proposition 12.3.1: the learning curve at a positive ridge,
  derived there with replicas. The statements here are the rigorous part conditional on the
  features; they are not in the thesis in this form.
* F. Bach, *High-dimensional analysis of double descent for linear regression with random
  projections*, SIAM Journal on Mathematics of Data Science 6 (2024), Propositions 1 and 3: the
  deterministic equivalents for fixed features.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)]
  {d e ι : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
  [∀ k, Fintype (e k)] [∀ k, Fintype (ι k)]
  [∀ k, Nonempty (d k)] [∀ k, Nonempty (ι k)]
  {M : ∀ k, Ω k → Matrix (d k) (e k) ℝ} {A : ∀ k, Ω k → Matrix (d k) (d k) ℝ} {s a α lam : ℝ}

local notation "π[" k ", " N "]" => Measure.pi fun _ : ι k =>
  Measure.map (fun g => N *ᵥ g) (Measure.pi fun _ : e k => gaussianReal 0 1)
local notation "𝐒[" k ", " z "]" =>
  ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))
local notation "𝐑[" k ", " z "]" => (𝐒[k, z] + lam • (1 : Matrix (d k) (d k) ℝ))⁻¹

local notation "𝐏[" k ", " ω "]" => (M k ω * (M k ω)ᵀ)
local notation "𝐓[" k ", " ω ", " ν "]" => (𝐏[k, ω] + ν • (1 : Matrix (d k) (d k) ℝ))⁻¹

omit [∀ k, MeasurableSpace (Ω k)] [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
  [∀ k, Nonempty (d k)] [∀ k, Nonempty (ι k)] in
/-- The law of the samples `N g` of a standard Gaussian `g` gives every set mass at most one. -/
theorem pi_map_mulVec_gaussian_apply_le_one (k : ℕ) (N : Matrix (d k) (e k) ℝ) (B : Set (ι k → d k
  → ℝ)) :
    π[k, N] B ≤ 1 := by
  have hN : Measurable fun g : e k → ℝ => N *ᵥ g :=
    Measurable.of_eval fun i => by simp only [mulVec, dotProduct]; fun_prop
  have : IsProbabilityMeasure (Measure.map (fun g => N *ᵥ g)
      (Measure.pi fun _ : e k => gaussianReal 0 1)) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  exact prob_le_one

/-- **Bias of ridge regression on random linear features** at a positive ridge. -/
theorem tendsto_lintegral_ridge_bias_randomFeatures
    (hbad : Tendsto (fun k => μ k {ω | ‖𝐏[k, ω]‖ ≤ s ∧ ‖A k ω‖ ≤ a}ᶜ) atTop (𝓝 0))
    (hlam : 0 < lam) (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ ω, π[k, M k ω] {z | ∃ ν : ℝ, 0 < ν ∧
      ν - lam = ν * (𝐏[k, ω] * 𝐓[k, ω, ν]).trace /
        Fintype.card (ι k) ∧
      ε ≤ |lam ^ 2 * ((A k ω * 𝐑[k, z] * 𝐏[k, ω] * 𝐑[k, z]).trace /
          Fintype.card (d k)) -
        ν ^ 2 * ((A k ω * 𝐓[k, ω, ν] * 𝐏[k, ω] *
            𝐓[k, ω, ν]).trace / Fintype.card (d k)) /
          (1 - (𝐏[k, ω] * 𝐓[k, ω, ν] * 𝐏[k, ω] *
            𝐓[k, ω, ν]).trace / Fintype.card (ι k))|} ∂μ k)
      atTop (𝓝 0) := by
  classical
  refine tendsto_lintegral_of_forall_seq ENNReal.one_ne_top (fun k ω =>
    pi_map_mulVec_gaussian_apply_le_one k _ _)
    hbad fun x hx => ?_
  set good : ℕ → Prop := fun k => ‖M k (x k) * (M k (x k))ᵀ‖ ≤ s ∧ ‖A k (x k)‖ ≤ a
  set N : ∀ k, Matrix (d k) (e k) ℝ := fun k => if good k then M k (x k) else 0 with hN
  set B : ∀ k, Matrix (d k) (d k) ℝ := fun k => if good k then A k (x k) else 0 with hB
  have hNs (k : ℕ) : ‖N k * (N k)ᵀ‖ ≤ max s 0 := by
    by_cases h : good k
    · simpa only [hN, ite_eq_left h] using h.1.trans (le_max_left _ _)
    · simp [hN, h]
  have hBa (k : ℕ) : ‖B k‖ ≤ max a 0 := by
    by_cases h : good k
    · simpa only [hB, ite_eq_left h] using h.2.trans (le_max_left _ _)
    · simp [hB, h]
  have hS (k : ℕ) : (N k * (N k)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (N k)
  have hex (k : ℕ) := (hS k).existsUnique_ridge_selfConsistent
    (n := (Fintype.card (ι k) : ℝ)) (Nat.cast_pos.2 Fintype.card_pos) hlam
  choose ν hν huniq using fun k => hex k
  have h := tendsto_measure_gaussianSamples_ridge_bias (ι := ι) (M := N) (A := B) (ν := ν) hBa hNs
    hlam (fun k => (hν k).1) (fun k => (hν k).2) hα hn hratio he hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) (hx.mono fun k hk => ?_)
  have hN' : N k = M k (x k) := ite_eq_left hk
  have hB' : B k = A k (x k) := ite_eq_left hk
  rw [← hN']
  refine measure_mono fun z ⟨ν', h0, heq, hfar⟩ => ?_
  rw [huniq k ν' ⟨h0, heq⟩, ← hB'] at hfar
  exact hfar

/-- **Variance of ridge regression on random linear features** at a positive ridge. -/
theorem tendsto_lintegral_ridge_variance_randomFeatures
    (hbad : Tendsto (fun k => μ k {ω | ‖𝐏[k, ω]‖ ≤ s}ᶜ) atTop (𝓝 0))
    (hlam : 0 < lam) (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ ω, π[k, M k ω] {z | ∃ ν : ℝ, 0 < ν ∧
      ν - lam = ν * (𝐏[k, ω] * 𝐓[k, ω, ν]).trace /
        Fintype.card (ι k) ∧
      ε ≤ |(𝐏[k, ω] * 𝐑[k, z] * 𝐒[k, z] * 𝐑[k, z]).trace / Fintype.card (ι k) -
        (𝐏[k, ω] * 𝐓[k, ω, ν] * 𝐏[k, ω] *
            𝐓[k, ω, ν]).trace / Fintype.card (ι k) /
          (1 - (𝐏[k, ω] * 𝐓[k, ω, ν] * 𝐏[k, ω] *
            𝐓[k, ω, ν]).trace / Fintype.card (ι k))|} ∂μ k)
      atTop (𝓝 0) := by
  classical
  refine tendsto_lintegral_of_forall_seq ENNReal.one_ne_top (fun k ω =>
    pi_map_mulVec_gaussian_apply_le_one k _ _)
    hbad fun x hx => ?_
  set good : ℕ → Prop := fun k => ‖M k (x k) * (M k (x k))ᵀ‖ ≤ s
  set N : ∀ k, Matrix (d k) (e k) ℝ := fun k => if good k then M k (x k) else 0 with hN
  have hNs (k : ℕ) : ‖N k * (N k)ᵀ‖ ≤ max s 0 := by
    by_cases h : good k
    · simpa only [hN, ite_eq_left h] using h.trans (le_max_left _ _)
    · simp [hN, h]
  have hS (k : ℕ) : (N k * (N k)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (N k)
  have hex (k : ℕ) := (hS k).existsUnique_ridge_selfConsistent
    (n := (Fintype.card (ι k) : ℝ)) (Nat.cast_pos.2 Fintype.card_pos) hlam
  choose ν hν huniq using fun k => hex k
  have h := tendsto_measure_gaussianSamples_ridge_variance (ι := ι) (M := N) (ν := ν) hNs
    hlam (fun k => (hν k).1) (fun k => (hν k).2) hα hn hratio he hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) (hx.mono fun k hk => ?_)
  have hN' : N k = M k (x k) := ite_eq_left hk
  rw [← hN']
  refine measure_mono fun z ⟨ν', h0, heq, hfar⟩ => ?_
  rw [huniq k ν' ⟨h0, heq⟩] at hfar
  exact hfar

end LinearRegression.DoubleDescent

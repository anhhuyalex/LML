/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStateEvolution
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPParameters

/-!
# Approximate message passing on linear combinations of the past iterates

Let the denoiser at time `τ` read `d τ` fixed linear combinations `Q τ *ᵥ (h 1, …, h τ)` of the
past iterates, for a matrix `Q τ` of size `d τ × τ`. By the chain rule the Onsager term is then
`∑ b, B τ b • ∑ j, Q τ b j • m j`, with `B τ b` the average derivative of the denoiser in its
argument `b`: the same linear combinations of the past denoised iterates. State evolution for
these iterations follows from state evolution with memory.

Choosing `Q τ` covers matrix-valued approximate message passing (`AMPMatrix.lean`), where the
denoiser reads the previous block, and iterations that read any finite set or average of earlier
iterates.

## Main results

* `ProbabilityTheory.ampMemField_succ_mulVec`: one step of the iteration.
* `ProbabilityTheory.IsAmpMemParameters.of_mulVec`: the hypotheses of state evolution with memory
  hold for these denoisers.

## References

* C. Gerbelot and R. Berthier, *Graph-based approximate message passing iterations*, Information
  and Inference 12 (2023).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

variable {d : ℕ → ℕ} (Q : ∀ τ, Matrix (Fin (d τ)) (Fin τ) ℝ)

/-- **One step of approximate message passing on linear combinations of the past**: the Onsager
term applies the same linear combinations to the past denoised iterates. -/
theorem ampMemField_succ_mulVec {ι : Type*} [Fintype ι] {lam : ℝ}
    {G : ∀ τ, ι → (Fin (d τ) → ℝ) → ℝ} {G' : ∀ τ, ι → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ}
    {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} (τ : ℕ) :
    let f := fun τ i (x : Fin τ → ℝ) => G τ i (Q τ *ᵥ x)
    let f' := fun τ i (x : Fin τ → ℝ) => G' τ i (Q τ *ᵥ x) ᵥ* Q τ
    let h := ampMemField lam f f' A v
    let m := fun j => ampMemDrive f h j
    h (τ + 1) = A τ (ampMemHistory lam f f' A v τ) +
      (√lam / Fintype.card ι * ⟪v, m τ⟫) • v -
      ∑ b : Fin (d τ), ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i, G' τ i (Q τ *ᵥ fun j : Fin τ => h ((j : ℕ) + 1) i) b) •
        ∑ j : Fin τ, Q τ b j • m j := by
  intro f f' h m
  refine (ampMemField_succ τ).trans (congrArg _ ?_)
  have hj (j : Fin τ) : (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, (G' τ i (Q τ *ᵥ fun l : Fin τ => h ((l : ℕ) + 1) i) ᵥ* Q τ) j =
      ∑ b : Fin (d τ), ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i, G' τ i (Q τ *ᵥ fun l : Fin τ => h ((l : ℕ) + 1) i) b) * Q τ b j := by
    simp only [Matrix.vecMul, dotProduct, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  refine (sum_congr rfl fun (j : Fin τ) _ => congrArg (· • m (j : ℕ)) (hj j)).trans ?_
  simp only [sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [smul_sum, smul_smul]

/-- **The hypotheses of state evolution for denoisers of linear combinations of the past**: they
follow from the same hypotheses on the denoisers `g n τ` of `d τ` variables. -/
theorem IsAmpMemParameters.of_mulVec {S : Type*} [MeasurableSpace S] {lam : ℝ} {lamSeq : ℕ → ℝ}
    {f : ∀ τ, S → (Fin (d τ) → ℝ) → ℝ} {f' : ∀ τ, S → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ}
    {g : ℕ → ∀ τ, S → (Fin (d τ) → ℝ) → ℝ}
    {g' : ℕ → ∀ τ, S → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ} {B L M : ℕ → ℝ≥0}
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    (hg : ∀ τ, TendstoUniformly (fun n (p : (Fin (d τ) → ℝ) × S) => g n τ p.2 p.1)
      (fun p => f τ p.2 p.1) atTop)
    (hg' : ∀ τ b, TendstoUniformly (fun n (p : (Fin (d τ) → ℝ) × S) => g' n τ p.2 p.1 b)
      (fun p => f' τ p.2 p.1 b) atTop)
    (hm : ∀ n τ, Measurable fun p : (Fin (d τ) → ℝ) × S => g n τ p.2 p.1)
    (hB : ∀ n τ s x, |g n τ s x| ≤ B τ)
    (hd : ∀ n τ s x, HasFDerivAt (g n τ s)
      (∑ b, g' n τ s x b •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d τ) => ℝ) b) x)
    (hL : ∀ n τ s x b, |g' n τ s x b| ≤ L τ)
    (hM : ∀ n τ s, LipschitzWith (M τ) (g' n τ s)) :
    ∃ L' M' : ℕ → ℝ≥0, IsAmpMemParameters lam lamSeq
      (fun τ s x => f τ s (Q τ *ᵥ x)) (fun τ s x => f' τ s (Q τ *ᵥ x) ᵥ* Q τ)
      (fun n τ s x => g n τ s (Q τ *ᵥ x)) (fun n τ s x => g' n τ s (Q τ *ᵥ x) ᵥ* Q τ)
      B L' M' := by
  let P (τ : ℕ) := (Matrix.mulVecLin (Q τ)).toContinuousLinearMap
  let V (τ : ℕ) := (Matrix.vecMulLinear (Q τ)).toContinuousLinearMap
  refine ⟨fun τ => L τ * ∑ b, ∑ j, ‖Q τ b j‖₊, fun τ => ‖V τ‖₊ * (M τ * ‖P τ‖₊),
    { lam_tendsto := hlam
      denoiser_tendsto := fun τ => (hg τ).comp
        fun p : (Fin τ → ℝ) × S => (Q τ *ᵥ p.1, p.2)
      denoiser'_tendsto := fun τ j => ?_
      measurable := fun n τ => (hm n τ).comp
        (((P τ).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
      abs_le := fun n τ s x => hB n τ s _
      hasFDerivAt := fun n τ s x => ?_
      abs_deriv_le := fun n τ s x j => ?_
      lipschitzWith_deriv := fun n τ s =>
        (V τ).lipschitzWith.comp ((hM n τ s).comp (P τ).lipschitzWith) }⟩
  · have hv : TendstoUniformly (fun n (p : (Fin τ → ℝ) × S) => g' n τ p.2 (Q τ *ᵥ p.1))
        (fun p => f' τ p.2 (Q τ *ᵥ p.1)) atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      filter_upwards [eventually_all.2 fun b => Metric.tendstoUniformly_iff.1 (hg' τ b) ε hε]
        with n hn p
      exact (dist_pi_lt_iff hε).2 fun b => hn b (Q τ *ᵥ p.1, p.2)
    exact (Pi.uniformContinuous_proj (fun _ : Fin τ => ℝ) j).comp_tendstoUniformly
      ((V τ).uniformContinuous.comp_tendstoUniformly hv)
  · refine ((hd n τ s _).comp x (P τ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun y => ?_)
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply]
    exact dotProduct_mulVec (g' n τ s (Q τ *ᵥ x)) (Q τ) y
  · simp only [Matrix.vecMul, dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hL n τ s _ b)
      (single_le_sum (fun j _ => norm_nonneg (Q τ b j)) (mem_univ j)) (abs_nonneg _)
      (L τ).coe_nonneg

end ProbabilityTheory

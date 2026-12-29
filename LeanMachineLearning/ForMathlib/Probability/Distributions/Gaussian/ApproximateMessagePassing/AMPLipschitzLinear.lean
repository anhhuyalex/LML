/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPLipschitzStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPTruncation
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lipschitz denoisers of linear combinations of the past

The matrix-valued and block iterations are message passing with memory whose denoiser at time `τ`
reads linear combinations `Q τ *ᵥ x` of the past iterates. State evolution for Lipschitz denoisers,
which may be random and converge in probability, therefore holds for them: the denoisers need not
be bounded.

## Main results

* `ProbabilityTheory.exists_isAmpLipschitzDenoisers_mulVec`: composing Lipschitz denoisers with
  linear readings of the past gives Lipschitz denoisers, with constants which only depend on the
  constants of the denoisers.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_of_random_mulVec`: state evolution
  for random Lipschitz denoisers of linear combinations of the past.

## References

* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
* C. Gerbelot and R. Berthier, *Graph-based approximate message passing iterations*, Information
  and Inference 12 (2023).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S] {d : ℕ → ℕ} (Q : ∀ τ, Matrix (Fin (d τ)) (Fin τ) ℝ)

/-- The derivative of a composition with a linear reading has entries bounded by the entries of
the derivative times those of the reading. -/
private theorem abs_vecMul_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {y : m → ℝ} {c : ℝ} (hc : 0 ≤ c) (hy : ∀ b, |y b| ≤ c) (j : n) :
    |(y ᵥ* A) j| ≤ c * ∑ b, ∑ j, |A b j| := by
  simp only [Matrix.vecMul, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hy b) (single_le_sum (f := fun j => |A b j|) (fun _ _ => abs_nonneg _)
    (mem_univ j)) (abs_nonneg _) hc

/-- **Lipschitz denoisers of linear combinations of the past** are Lipschitz denoisers of the
history. The new constants do not depend on the denoisers. -/
theorem exists_isAmpLipschitzDenoisers_mulVec (C L M : ℕ → ℝ≥0) :
    ∃ L' M' : ℕ → ℝ≥0, ∀ (f : ∀ τ, S → (Fin (d τ) → ℝ) → ℝ)
      (f' : ∀ τ, S → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ),
      (∀ τ, Measurable fun p : (Fin (d τ) → ℝ) × S => f τ p.2 p.1) →
      (∀ τ s, |f τ s 0| ≤ C τ) →
      (∀ τ s x, HasFDerivAt (f τ s) (∑ b, f' τ s x b •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d τ) => ℝ) b) x) →
      (∀ τ s x b, |f' τ s x b| ≤ L τ) → (∀ τ s, LipschitzWith (M τ) (f' τ s)) →
      IsAmpLipschitzDenoisers (fun τ s x => f τ s (Q τ *ᵥ x))
        (fun τ s x => f' τ s (Q τ *ᵥ x) ᵥ* Q τ) C L' M' := by
  let P (τ : ℕ) := (Matrix.mulVecLin (Q τ)).toContinuousLinearMap
  let V (τ : ℕ) := (Matrix.vecMulLinear (Q τ)).toContinuousLinearMap
  refine ⟨fun τ => L τ * ∑ b, ∑ j, ‖Q τ b j‖₊, fun τ => ‖V τ‖₊ * (M τ * ‖P τ‖₊),
    fun f f' hm h0 hd hL hM => ?_⟩
  refine
    { measurable := fun τ => (hm τ).comp
        (((P τ).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
      abs_zero_le := fun τ s => by simpa only [mulVec_zero] using h0 τ s
      hasFDerivAt := fun τ s x => ?_
      abs_deriv_le := fun τ s x j => ?_
      lipschitzWith_deriv := fun τ s =>
        (V τ).lipschitzWith.comp ((hM τ s).comp (P τ).lipschitzWith) }
  · refine ((hd τ s _).comp x (P τ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun y => ?_)
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply]
    exact dotProduct_mulVec (f' τ s (Q τ *ᵥ x)) (Q τ) y
  · refine (abs_vecMul_le (Q τ) (L τ).coe_nonneg (hL τ s _) j).trans_eq ?_
    simp [Real.norm_eq_abs]

/-- A perturbation of denoisers, composed with a linear reading of the past, is a perturbation of
the composed denoisers. -/
private theorem abs_comp_mulVec_sub_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {f g : (m → ℝ) → ℝ} {f' g' : (m → ℝ) → m → ℝ} {e : ℝ}
    (hfg : ∀ x, |g x - f x| ≤ e * (1 + ‖x‖)) (hfg' : ∀ x b, |g' x b - f' x b| ≤ e)
    (he : 0 ≤ e) (x : n → ℝ) :
    let K := 1 + ‖(Matrix.mulVecLin A).toContinuousLinearMap‖ + ∑ b, ∑ j, |A b j|
    |g (A *ᵥ x) - f (A *ᵥ x)| ≤ K * e * (1 + ‖x‖) ∧
      ∀ j, |(g' (A *ᵥ x) ᵥ* A) j - (f' (A *ᵥ x) ᵥ* A) j| ≤ K * e := by
  intro K
  set P := (Matrix.mulVecLin A).toContinuousLinearMap with hP
  have hs : 0 ≤ ∑ b, ∑ j, |A b j| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hx : 1 + ‖A *ᵥ x‖ ≤ K * (1 + ‖x‖) := by
    have h : ‖A *ᵥ x‖ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
    have hK : K = 1 + ‖P‖ + ∑ b, ∑ j, |A b j| := rfl
    rw [hK]
    nlinarith [norm_nonneg P, norm_nonneg x, mul_nonneg hs (norm_nonneg x)]
  refine ⟨?_, fun j => ?_⟩
  · refine (hfg _).trans ((mul_le_mul_of_nonneg_left hx he).trans_eq (by ring))
  · rw [← Pi.sub_apply, ← sub_vecMul]
    refine (abs_vecMul_le A he (fun b => hfg' _ b) j).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he

section Evolution

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {ν : J → Measure S}
  [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {b : ∀ n, ι n → J} {c : J → ℝ≥0} {lam : ℝ} {lamSeq : ℕ → ℝ}

/-- **State evolution for random Lipschitz denoisers of linear combinations of the past.** The
denoisers `g n p τ` may depend on the side information and the noise `p`, and are within
`E n p τ (1 + ‖x‖)` of `f τ` with `E n p τ → 0` in probability. The matrix-valued and block
iterations are the case where `Q τ` selects the previous block of iterates. -/
theorem tendsto_measureReal_ampMemField_goeAction_of_random_mulVec (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    {f : ∀ τ, S → (Fin (d τ) → ℝ) → ℝ} {f' : ∀ τ, S → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ}
    {g : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) → ∀ τ, S → (Fin (d τ) → ℝ) → ℝ}
    {g' : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) →
      ∀ τ, S → (Fin (d τ) → ℝ) → Fin (d τ) → ℝ}
    {C L M : ℕ → ℝ≥0}
    (hfm : ∀ τ, Measurable fun p : (Fin (d τ) → ℝ) × S => f τ p.2 p.1)
    (hf0 : ∀ τ s, |f τ s 0| ≤ C τ)
    (hfd : ∀ τ s x, HasFDerivAt (f τ s) (∑ a, f' τ s x a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d τ) => ℝ) a) x)
    (hfL : ∀ τ s x a, |f' τ s x a| ≤ L τ) (hfM : ∀ τ s, LipschitzWith (M τ) (f' τ s))
    (hgm : ∀ n p τ, Measurable fun q : (Fin (d τ) → ℝ) × S => g n p τ q.2 q.1)
    (hg0 : ∀ n p τ s, |g n p τ s 0| ≤ C τ)
    (hgd : ∀ n p τ s x, HasFDerivAt (g n p τ s) (∑ a, g' n p τ s x a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d τ) => ℝ) a) x)
    (hgL : ∀ n p τ s x a, |g' n p τ s x a| ≤ L τ)
    (hgM : ∀ n p τ s, LipschitzWith (M τ) (g' n p τ s))
    {E : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) → ℕ → ℝ}
    (hE : ∀ τ, TauCeti.TendstoInProbability (fun n => (Measure.pi fun i => ν (b n i)).prod
      (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))) (fun n p => E n p τ) atTop 0)
    (hE0 : ∀ n p τ, 0 ≤ E n p τ)
    (hfg : ∀ n p τ s x, |g n p τ s x - f τ s x| ≤ E n p τ * (1 + ‖x‖))
    (hfg' : ∀ n p τ s x a, |g' n p τ s x a - f' τ s x a| ≤ E n p τ) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    let ν' := ∑ j, c j • ν j
    let F := fun τ s (x : Fin τ → ℝ) => f τ s (Q τ *ᵥ x)
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun τ i x => g n p τ (p.1 i) (Q τ *ᵥ x))
                (fun τ i x => g' n p τ (p.1 i) (Q τ *ᵥ x) ᵥ* Q τ)
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean ν' σ lam F a * σ q.1 + q.2 a, q.1)
              ∂ν'.prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov ν' σ lam F a a'))|}) atTop (𝓝 0) := by
  intro ν' F
  obtain ⟨L', M', h⟩ := exists_isAmpLipschitzDenoisers_mulVec (S := S) Q C L M
  let κ (τ : ℕ) := 1 + ‖(Matrix.mulVecLin (Q τ)).toContinuousLinearMap‖ + ∑ a, ∑ j, |Q τ a j|
  refine tendsto_measureReal_ampMemField_goeAction_of_tendsto_random_lipschitz (ν := ν) (b := b)
    (c := c) hσ hR hcard hc (h f f' hfm hf0 hfd hfL hfM) hlam
    (g := fun n p τ s x => g n p τ s (Q τ *ᵥ x))
    (g' := fun n p τ s x => g' n p τ s (Q τ *ᵥ x) ᵥ* Q τ)
    (fun n p => h (g n p) (g' n p) (hgm n p) (hg0 n p) (hgd n p) (hgL n p) (hgM n p))
    (E := fun n p τ => κ τ * E n p τ) (fun τ => ?_)
    (fun n p τ s x => (abs_comp_mulVec_sub_le (Q τ) (hfg n p τ s) (hfg' n p τ s)
      (hE0 n p τ) x).1)
    (fun n p τ s x a => (abs_comp_mulVec_sub_le (Q τ) (hfg n p τ s) (hfg' n p τ s)
      (hE0 n p τ) x).2 a) hψm hC hψC hψL hε
  have := (hE τ).continuousAt_comp (g := fun e => κ τ * e) (continuous_const_mul _).continuousAt
  rwa [mul_zero] at this

end Evolution

end ProbabilityTheory

/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearImageQuadForm
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalentDeriv
public import LeanMachineLearning.Optimization.LinearRegression.RidgeAnisotropic
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence

/-!
# Resolvent statistics of Gaussian samples with a general covariance

Let the samples be `M_k g`, with `g` standard Gaussian and `M_k` rectangular, so the population
covariance is `S = M Mᵀ`. Suppose `‖S‖ ≤ s` and the number of Gaussian coordinates is `o(d²)`.
Then the
hypotheses of the deterministic equivalents for the ridge resolvent hold. This file records the
convergence in probability of the resolvent traces and of the bias and variance of ridge regression.

These statements are consequences of the general deterministic equivalents; they are in no source in
this form.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_gaussianSamples_trace_resolvent`
* `LinearRegression.DoubleDescent.tendsto_measure_gaussianSamples_trace_cov_resolvent_sq`
* `LinearRegression.DoubleDescent.tendsto_measure_gaussianSamples_ridge_bias`
* `LinearRegression.DoubleDescent.tendsto_measure_gaussianSamples_ridge_variance`
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

variable {d e ι : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
  [∀ k, Fintype (e k)] [∀ k, Fintype (ι k)]
  [∀ k, Nonempty (d k)] [∀ k, Nonempty (ι k)]
  {M : ∀ k, Matrix (d k) (e k) ℝ} {s α : ℝ} {ν : ℕ → ℝ} {lam : ℝ}

local notation "ρ[" k "]" =>
  (Measure.map (fun g => M k *ᵥ g) (Measure.pi fun _ : e k => gaussianReal 0 1))
local notation "π[" k "]" => Measure.pi fun _ : ι k => ρ[k]
local notation "S[" k "]" => (M k * (M k)ᵀ)
local notation "𝐒[" k ", " z "]" =>
  ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))
local notation "𝐑[" k ", " z "]" => (𝐒[k, z] + lam • (1 : Matrix (d k) (d k) ℝ))⁻¹
local notation "𝐓[" k "]" => (S[k] + ν k • (1 : Matrix (d k) (d k) ℝ))⁻¹

omit [∀ k, Nonempty (d k)] in
/-- The three moment hypotheses of the deterministic equivalents for the samples `M g`. -/
private lemma moments_gaussianSamples (hs : ∀ k, ‖S[k]‖ ≤ s) (k : ℕ) :
    IsProbabilityMeasure ρ[k] ∧ MemLp (fun w : d k → ℝ => w ⬝ᵥ w) 2 ρ[k] ∧
      (∀ C : Matrix (d k) (d k) ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ[k] = (C * S[k]).trace) ∧
      ∀ C : Matrix (d k) (d k) ℝ, ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S[k]).trace) ^ 2 ∂ρ[k] ≤
        2 * Fintype.card (e k) * s ^ 2 * ‖C‖ ^ 2 := by
  classical
  refine ⟨(Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Continuous fun g : e k → ℝ => M k *ᵥ g).aemeasurable).2 inferInstance,
    memLp_dotProduct_self_map_mulVec (M k), integral_quadForm_map_mulVec (M k), fun C => ?_⟩
  have hM : ‖M k‖ ^ 2 = ‖S[k]‖ := by
    have h := l2_opNorm_conjTranspose_mul_self (M k)ᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
    rw [sq, ← h, conjTranspose_eq_transpose_of_trivial]
  refine (integral_sq_quadForm_sub_trace_map_mulVec_le (M k) C).trans ?_
  rw [show ‖M k‖ ^ 4 = (‖M k‖ ^ 2) ^ 2 by ring, hM]
  gcongr
  exact hs k

omit [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)] in
/-- The variance constants of `moments_gaussianSamples` are `o(d²)`. -/
private lemma tendsto_variance_const_div (s : ℝ)
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => 2 * Fintype.card (e k) * s ^ 2 / (Fintype.card (d k) : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h := he.const_mul (2 * s ^ 2)
  rw [mul_zero] at h
  exact h.congr fun k => by ring

omit [∀ k, Nonempty (ι k)] in
/-- **The normalised trace of the resolvent** of Gaussian samples with covariance `M Mᵀ`
converges in
probability to its deterministic equivalent. -/
theorem tendsto_measure_gaussianSamples_trace_resolvent
    (hs : ∀ k, ‖S[k]‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam = ν k * (S[k] * 𝐓[k]).trace / Fintype.card (ι k))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => π[k] {z | ε ≤ |(𝐑[k, z]).trace / Fintype.card (d k) -
      ν k / lam * (𝐓[k]).trace / Fintype.card (d k)|}) atTop (𝓝 0) := by
  have hmom := moments_gaussianSamples hs
  have (k : ℕ) : IsProbabilityMeasure ρ[k] := (hmom k).1
  set v : ℕ → ℝ := fun k => 2 * Fintype.card (e k) * s ^ 2 with hv
  have hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_variance_const_div s he
  have h1le (k : ℕ) : ‖(1 : Matrix (d k) (d k) ℝ)‖ ≤ 1 := norm_one.le
  have h := tendsto_integral_sq_trace_resolvent_sub (ρ := fun k _ => ρ[k])
    (S := fun k => S[k]) (A := fun _ => 1) (v := v) (ν := ν) (fun k _ => (hmom k).2.1)
    (fun k _ => (hmom k).2.2.1) (fun k _ => (hmom k).2.2.2) hs hlam hν hνeq h1le hα hn
    hratio hvd
  simp only [Matrix.one_mul] at h
  have hint (k : ℕ) (Φ : Matrix (d k) (d k) ℝ → ℝ) (hΦ : Continuous Φ) :=
    integrable_comp_resolvent (ρ := fun _ : ι k => ρ[k]) hlam hΦ
  have hD (k : ℕ) := (memLp_two_iff_integrable_sq
    (hint k (fun G => G.trace / Fintype.card (d k) -
      ν k / lam * (𝐓[k]).trace / Fintype.card (d k)) (by fun_prop)).aestronglyMeasurable).2
    (hint k (fun G => (G.trace / Fintype.card (d k) -
      ν k / lam * (𝐓[k]).trace / Fintype.card (d k)) ^ 2) (by fun_prop))
  simpa only [sub_zero] using tendsto_measure_le_abs_sub_of_tendsto_integral_sq (b := 0)
    (a := 0) hD (by simpa only [Pi.zero_apply, sub_zero] using h) tendsto_const_nhds hε

/-- **The normalised trace of `Ŝ R²`** of Gaussian samples with covariance `M Mᵀ` converges in
probability to its deterministic equivalent. -/
theorem tendsto_measure_gaussianSamples_trace_cov_resolvent_sq
    (hs : ∀ k, ‖S[k]‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam = ν k * (S[k] * 𝐓[k]).trace / Fintype.card (ι k))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => π[k] {z | ε ≤ |(𝐒[k, z] * 𝐑[k, z] ^ 2).trace / Fintype.card (d k) -
      (S[k] * 𝐓[k] ^ 2).trace / Fintype.card (d k) *
        (1 - (S[k] * S[k] * 𝐓[k] ^ 2).trace / (Fintype.card (ι k) : ℝ))⁻¹|}) atTop (𝓝 0) := by
  have hmom := moments_gaussianSamples hs
  have (k : ℕ) : IsProbabilityMeasure ρ[k] := (hmom k).1
  set v : ℕ → ℝ := fun k => 2 * Fintype.card (e k) * s ^ 2 with hv
  have hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_variance_const_div s he
  have h1le (k : ℕ) : ‖(1 : Matrix (d k) (d k) ℝ)‖ ≤ 1 := norm_one.le
  have hS (k : ℕ) : S[k].PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (M k)
  have hex (k : ℕ) (l : ℝ) (hl : 0 < l) : ∃ x : ℝ, 0 < x ∧
      x - l = x * (S[k] * (S[k] + x • 1)⁻¹).trace / Fintype.card (ι k) :=
    ((hS k).existsUnique_ridge_selfConsistent (Nat.cast_pos.2 Fintype.card_pos) hl).exists
  choose! x hx hxeq using hex
  set ν' : ℕ → ℝ → ℝ := fun k l => if l = lam then ν k else x k l with hν'
  have hν'0 (k : ℕ) (l : ℝ) (hl : 0 < l) : 0 < ν' k l := by
    simp only [hν']; split_ifs; exacts [hν k, hx k l hl]
  have hν'eq (k : ℕ) (l : ℝ) (hl : 0 < l) : ν' k l - l =
      ν' k l * (S[k] * (S[k] + ν' k l • 1)⁻¹).trace / Fintype.card (ι k) := by
    simp only [hν']; split_ifs with h; exacts [h ▸ hνeq k, hxeq k l hl]
  have h := tendsto_integral_sq_trace_cov_resolvent_sq_sub (ρ := fun k _ => ρ[k])
    (S := fun k => S[k]) (A := fun _ => 1) (v := v) (ν := ν') (fun k _ => (hmom k).2.1)
    (fun k _ => (hmom k).2.2.1) (fun k _ => (hmom k).2.2.2) hs hlam hν'0 hν'eq h1le hα hn
    hratio hvd
  simp only [Matrix.one_mul, hν', ite_true] at h
  have hint (k : ℕ) (Φ : Matrix (d k) (d k) ℝ → ℝ) (hΦ : Continuous Φ) :=
    integrable_comp_resolvent (ρ := fun _ : ι k => ρ[k]) hlam hΦ
  set c : ℕ → ℝ := fun k => (S[k] * 𝐓[k] ^ 2).trace / Fintype.card (d k) *
    (1 - (S[k] * S[k] * 𝐓[k] ^ 2).trace / (Fintype.card (ι k) : ℝ))⁻¹ with hc
  have hD (k : ℕ) : MemLp (fun z => (𝐒[k, z] * 𝐑[k, z] ^ 2).trace / Fintype.card (d k) - c k)
      2 π[k] := by
    simp only [sampleCovariance_mul_resolvent_sq _ hlam]
    exact (memLp_two_iff_integrable_sq (hint k (fun G => (G - lam • G ^ 2).trace /
        Fintype.card (d k) - c k) (by fun_prop)).aestronglyMeasurable).2
      (hint k (fun G => ((G - lam • G ^ 2).trace / Fintype.card (d k) - c k) ^ 2)
        (by fun_prop))
  simpa only [sub_zero] using tendsto_measure_le_abs_sub_of_tendsto_integral_sq (b := 0)
    (a := 0) hD (by simpa only [Pi.zero_apply, sub_zero] using h) tendsto_const_nhds hε

/-- **The bias of ridge regression** on Gaussian samples with covariance `S = M Mᵀ`: for bounded
signal covariances `A`, the normalised trace of `A R S R` converges in probability to its
deterministic equivalent. -/
theorem tendsto_measure_gaussianSamples_ridge_bias {A : ∀ k, Matrix (d k) (d k) ℝ} {a : ℝ}
    (ha : ∀ k, ‖A k‖ ≤ a) (hs : ∀ k, ‖S[k]‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam = ν k * (S[k] * 𝐓[k]).trace / Fintype.card (ι k))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => π[k] {z | ε ≤
      |lam ^ 2 * ((A k * 𝐑[k, z] * S[k] * 𝐑[k, z]).trace / Fintype.card (d k)) -
        ν k ^ 2 * ((A k * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (d k)) /
          (1 - (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k))|}) atTop (𝓝 0) := by
  have hmom := moments_gaussianSamples hs
  have (k : ℕ) : IsProbabilityMeasure ρ[k] := (hmom k).1
  set v : ℕ → ℝ := fun k => 2 * Fintype.card (e k) * s ^ 2 with hv
  have hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_variance_const_div s he
  have h := LinearRegression.tendsto_integral_abs_ridge_bias_sub (ρ := fun k _ => ρ[k])
    (S := fun k => S[k]) (A := A) (v := v) (ν := ν) (fun k _ => (hmom k).2.1)
    (fun k _ => (hmom k).2.2.1) (fun k _ => (hmom k).2.2.2) hs hlam ha hν
    (fun k => by rw [mul_sub, mul_one, ← mul_div_assoc]; linarith [hνeq k]) hα hn hratio hvd
  have h' := ENNReal.tendsto_ofReal (tendsto_measureReal_le_abs_of_tendsto_integral_abs
    (.of_forall fun k => integrable_comp_resolvent (ρ := fun _ : ι k => ρ[k]) hlam
      (Φ := fun G => lam ^ 2 * ((A k * G * S[k] * G).trace / Fintype.card (d k)) -
        ν k ^ 2 * ((A k * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (d k)) /
          (1 - (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k))) (by fun_prop)) h hε)
  rw [ENNReal.ofReal_zero] at h'
  exact h'.congr fun k => ofReal_measureReal

/-- **The variance of ridge regression** on Gaussian samples with covariance `S = M Mᵀ`: the
normalised trace of `S R Ŝ R` converges in probability to `Υ / (1 - Υ)`. -/
theorem tendsto_measure_gaussianSamples_ridge_variance
    (hs : ∀ k, ‖S[k]‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam = ν k * (S[k] * 𝐓[k]).trace / Fintype.card (ι k))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (he : Tendsto (fun k => (Fintype.card (e k) : ℝ) / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => π[k] {z | ε ≤
      |(S[k] * 𝐑[k, z] * 𝐒[k, z] * 𝐑[k, z]).trace / Fintype.card (ι k) -
        (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k) /
          (1 - (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k))|}) atTop (𝓝 0) := by
  have hmom := moments_gaussianSamples hs
  have (k : ℕ) : IsProbabilityMeasure ρ[k] := (hmom k).1
  set v : ℕ → ℝ := fun k => 2 * Fintype.card (e k) * s ^ 2 with hv
  have hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_variance_const_div s he
  have h := LinearRegression.tendsto_integral_abs_ridge_variance_sub (ρ := fun k _ => ρ[k])
    (S := fun k => S[k]) (v := v) (ν := ν) (fun k _ => (hmom k).2.1)
    (fun k _ => (hmom k).2.2.1) (fun k _ => (hmom k).2.2.2) hs hlam hν
    (fun k => by rw [mul_sub, mul_one, ← mul_div_assoc]; linarith [hνeq k]) hα hn hratio hvd 1
  simp only [one_pow, one_mul] at h
  have hint (k : ℕ) : Integrable (fun z : ι k → d k → ℝ =>
      (S[k] * 𝐑[k, z] * 𝐒[k, z] * 𝐑[k, z]).trace / Fintype.card (ι k) -
        (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k) /
          (1 - (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k))) π[k] := by
    refine (integrable_comp_resolvent (ρ := fun _ : ι k => ρ[k]) hlam
      (Φ := fun G => (S[k] * G * (1 - lam • G)).trace / Fintype.card (ι k) -
        (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k) /
          (1 - (S[k] * 𝐓[k] * S[k] * 𝐓[k]).trace / Fintype.card (ι k)))
      (by fun_prop)).congr (.of_forall fun z => ?_)
    have e := sampleCovariance_mul_resolvent z hlam
    simp only [Matrix.mul_assoc] at e ⊢
    rw [e]
  have h' := ENNReal.tendsto_ofReal
    (tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall hint) h hε)
  rw [ENNReal.ofReal_zero] at h'
  exact h'.congr fun k => ofReal_measureReal

end LinearRegression.DoubleDescent

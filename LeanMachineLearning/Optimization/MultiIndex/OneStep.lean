/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.HermiteCorrelation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
public import TauCeti.Probability.Moments.Sample.Mean
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm

/-!
# The first gradient step for a multi-index target

For a Gaussian input `x`, a target `y = g (W x)` and a neuron with weight `w` and activation
derivative `s`, the gradient of the square loss at a network with zero output is proportional to the
empirical average of `y s ⟪w, x⟫ x`. This file computes its expectation, bounds the part of it which
carries information about the target, and bounds its fluctuations.

## Main results

* `MultiIndex.integral_target_smul_eq`:
  `E [g (W x) s ⟪w, x⟫ x] = Wᵀ E [s ⟪w, x⟫ ∇g (W x)] + E [g (W x) s' ⟪w, x⟫] w`.
* `MultiIndex.inner_integral_target_smul_eq_zero`: there is no component orthogonal to the target
  directions and to the weight.
* `MultiIndex.integral_sq_average_inner_sub_le`: along a direction `v`, the empirical average of `n`
  samples is within `B² ‖v‖² / n` of its expectation in mean square.

The order of the correlation with the target is given by
`ProbabilityTheory.abs_integral_mul_inner_stdGaussian_le_of_forall_lt`.

## References

* The setting and the role of the information exponent are Section 3.2 of B. Loureiro,
  habilitation thesis, after G. Ben Arous, R. Gheissari and A. Jagannath, *Online stochastic
  gradient descent on non-convex losses from high-dimensional inference*, and Y. Dandi,
  F. Krzakala, B. Loureiro, L. Pesce and L. Stephan, *How two-layer neural networks learn,
  one (giant) step at a time*. The statements below are proved here by Gaussian integration by
  parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Gradient

namespace MultiIndex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- **The population gradient of a neuron** for the target `g (W x)`: it splits into a combination
of the target directions and a multiple of the weight. -/
theorem integral_target_smul_eq (W : E →L[ℝ] F) (w : E) {g : F → ℝ} {s : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hs : Differentiable ℝ s)
    (hint : Integrable (fun x => (g (W x) * s ⟪w, x⟫) • x) (stdGaussian E))
    (h₁ : Integrable (fun x => s ⟪w, x⟫ • ∇ g (W x)) (stdGaussian E))
    (h₂ : Integrable (fun x => g (W x) * deriv s ⟪w, x⟫) (stdGaussian E)) :
    ∫ x, (g (W x) * s ⟪w, x⟫) • x ∂stdGaussian E =
      W.adjoint (∫ x, s ⟪w, x⟫ • ∇ g (W x) ∂stdGaussian E) +
        (∫ x, g (W x) * deriv s ⟪w, x⟫ ∂stdGaussian E) • w := by
  refine ext_inner_left ℝ fun v => ?_
  have hG : Differentiable ℝ fun x => g (W x) * s ⟪w, x⟫ :=
    (hg.comp W.differentiable).mul (hs.comp (innerSL ℝ w).differentiable)
  have hD (x : E) : fderiv ℝ (fun x => g (W x) * s ⟪w, x⟫) x v =
      ⟪W v, s ⟪w, x⟫ • ∇ g (W x)⟫ + ⟪v, w⟫ * (g (W x) * deriv s ⟪w, x⟫) := by
    have hgW := (hg (W x)).hasFDerivAt.comp x W.hasFDerivAt
    have hsw := (hs ⟪w, x⟫).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ w).hasFDerivAt
    have h' : HasFDerivAt (fun x => g (W x) * s ⟪w, x⟫) _ x := hgW.mul hsw
    rw [h'.fderiv, real_inner_smul_right, real_inner_comm (∇ g (W x)), inner_gradient_left,
      real_inner_comm w v]
    change g (W x) * (deriv s ⟪w, x⟫ * ⟪w, v⟫) + s ⟪w, x⟫ * fderiv ℝ g (W x) (W v) = _
    ring
  have hL : Integrable (fun x => ⟪v, x⟫ • (g (W x) * s ⟪w, x⟫)) (stdGaussian E) := by
    refine (hint.const_inner v).congr (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, smul_eq_mul, mul_comm]
  have hR : Integrable (fun x => fderiv ℝ (fun x => g (W x) * s ⟪w, x⟫) x v) (stdGaussian E) := by
    simp only [hD]
    exact (h₁.const_inner _).add (h₂.const_mul _)
  have key := TauCeti.Probability.integral_inner_smul_stdGaussian v hG hL hR
  simp only [hD] at key
  rw [integral_add (h₁.const_inner _) (h₂.const_mul _), integral_inner h₁,
    integral_const_mul] at key
  rw [← integral_inner hint, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_smul_right, mul_comm (∫ x, _ ∂_) ⟪v, w⟫, ← key]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [real_inner_smul_right, smul_eq_mul, mul_comm]

/-- The population gradient has no component along a direction which is orthogonal to the weight
and which the target ignores. -/
theorem inner_integral_target_smul_eq_zero (W : E →L[ℝ] F) {w v : E} {g : F → ℝ} {s : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hs : Differentiable ℝ s)
    (hint : Integrable (fun x => (g (W x) * s ⟪w, x⟫) • x) (stdGaussian E))
    (h₁ : Integrable (fun x => s ⟪w, x⟫ • ∇ g (W x)) (stdGaussian E))
    (h₂ : Integrable (fun x => g (W x) * deriv s ⟪w, x⟫) (stdGaussian E))
    (hWv : W v = 0) (hvw : ⟪v, w⟫ = 0) :
    ⟪v, ∫ x, (g (W x) * s ⟪w, x⟫) • x ∂stdGaussian E⟫ = 0 := by
  rw [integral_target_smul_eq W w hg hs hint h₁ h₂, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, hWv, inner_zero_left, real_inner_smul_right, hvw,
    mul_zero, add_zero]

/-- **Concentration of the empirical gradient along a direction:** for a label weight `h` bounded
by `B`, the average of `h (x i) ⟪v, x i⟫` over `n` independent Gaussian inputs is within
`B² ‖v‖² / n` of its expectation in mean square. -/
theorem integral_sq_average_inner_sub_le {n : ℕ} [NeZero n] {h : E → ℝ} (hh : Measurable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) (v : E) :
    ∫ X, ((n : ℝ)⁻¹ * ∑ i : Fin n, h (X i) * ⟪v, X i⟫ -
          ∫ x, h x * ⟪v, x⟫ ∂stdGaussian E) ^ 2 ∂Measure.pi (fun _ => stdGaussian E) ≤
      B ^ 2 * ‖v‖ ^ 2 / n := by
  set f := fun x => h x * ⟪v, x⟫ with hf
  have hv : MemLp (fun x => ⟪v, x⟫) 2 (stdGaussian E) :=
    IsGaussian.memLp_two_id.const_inner v
  have hfm : MemLp f 2 (stdGaussian E) := by
    refine (hv.const_mul B).mono (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hB x).trans (le_abs_self B)) (abs_nonneg _)
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n => stdGaussian E) i
  have hsq : ∫ x, f x ^ 2 ∂stdGaussian E ≤ B ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner_mul_inner_stdGaussian v v,
      ← integral_const_mul]
    simp only [← sq]
    refine integral_mono hfm.integrable_sq (hv.integrable_sq.const_mul _) fun x => ?_
    simp only [hf, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hB x)).1 (abs_le.1 (hB x)).2)
      (sq_nonneg _)
  have hindep : Pairwise fun i j : Fin n =>
      (fun X : Fin n → E => f (X i)) ⟂ᵢ[Measure.pi fun _ => stdGaussian E] fun X => f (X j) :=
    fun i j hij => (iIndepFun_pi (μ := fun _ : Fin n => stdGaussian E)
      (X := fun _ => f) fun _ => hfm.aestronglyMeasurable.aemeasurable).indepFun hij
  have hmap (i : Fin n) (φ : E → ℝ) (hφ : AEStronglyMeasurable φ (stdGaussian E)) :
      ∫ X, φ (X i) ∂Measure.pi (fun _ : Fin n => stdGaussian E) = ∫ x, φ x ∂stdGaussian E := by
    have h := integral_map (μ := Measure.pi fun _ : Fin n => stdGaussian E)
      (hmp i).aemeasurable (f := φ) ((hmp i).map_eq.symm ▸ hφ)
    rwa [(hmp i).map_eq, eq_comm] at h
  have hvar : ∫ x, (f x - ∫ y, f y ∂stdGaussian E) ^ 2 ∂stdGaussian E ≤
      ∫ x, f x ^ 2 ∂stdGaussian E := by
    have := variance_le_expectation_sq (μ := stdGaussian E) hfm.aestronglyMeasurable
    rwa [variance_eq_integral hfm.aestronglyMeasurable.aemeasurable] at this
  have key := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
    (μ := Measure.pi fun _ : Fin n => stdGaussian E)
    (X := fun (i : Fin n) (X : Fin n → E) => f (X i)) (m := ∫ x, f x ∂stdGaussian E)
    (γ := B ^ 2 * ‖v‖ ^ 2) (fun i => hfm.comp_measurePreserving (hmp i))
    (fun i => hmap i f hfm.aestronglyMeasurable) hindep fun i => by
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hmap i (fun x => (f x - ∫ y, f y ∂stdGaussian E) ^ 2)
        ((hfm.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)]
      exact hvar.trans hsq
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, Real.norm_eq_abs, sq_abs,
    smul_eq_mul, hf] using key

end MultiIndex

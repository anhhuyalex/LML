/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPrice
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The derivative of a mean entropy along a Gaussian path

Let `Z (τ, y)` be a positive function of a parameter `τ` and a vector `y`, for example the density
of the observations of an inference problem given a Gaussian design `y`. This file computes the
derivative of `E[Z log Z]` at `(τ s, A s ξ)`, where `ξ` is a standard Gaussian vector and `A s` is a
family of matrices. With `Q = A' Aᵀ` it is
`E[∑ Q l k ∂_l Z ∂_k Z / Z + (log Z + 1) (∑ Q l k ∂_k ∂_l Z + ∂_τ Z τ')]`.
The second bracket vanishes if `Z` solves the heat equation along the path. The first one is a mean
of two replicas.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_mul_log_comp_prodMk_mulVec_pi_gaussianReal`
* `ProbabilityTheory.abs_entropy_terms_le`: bounds of the terms of the derivatives of `Z log Z`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, arXiv:1708.03395, Appendix A.5, for
  the partition function of a generalized linear model.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped Topology

namespace ProbabilityTheory

/-- The derivative of `Z log Z`. -/
private theorem fderiv_mul_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : E → ℝ}
    {x : E} (hZ : DifferentiableAt ℝ Z x) (h0 : Z x ≠ 0) (w : E) :
    fderiv ℝ (fun x => Z x * log (Z x)) x w = (log (Z x) + 1) * fderiv ℝ Z x w := by
  have h := ((Real.hasDerivAt_mul_log h0).comp_hasFDerivAt x hZ.hasFDerivAt).fderiv
  rw [show (fun x => Z x * log (Z x)) = (fun u => u * log u) ∘ Z from rfl, h]
  simp

/-- The second derivative of `Z log Z`. -/
private theorem fderiv_fderiv_mul_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℝ} (hZ : ContDiff ℝ 2 Z) (hpos : ∀ x, 0 < Z x) (x v w : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun x => Z x * log (Z x)) x v) x w =
      fderiv ℝ Z x v * fderiv ℝ Z x w / Z x +
        (log (Z x) + 1) * fderiv ℝ (fun x => fderiv ℝ Z x v) x w := by
  have hd : Differentiable ℝ Z := hZ.differentiable two_ne_zero
  have hd2 : Differentiable ℝ fun x => fderiv ℝ Z x v :=
    ((hZ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).clm_apply
      (differentiable_const v)
  simp only [fun x => fderiv_mul_log (hd x) (hpos x).ne' v]
  have h := ((((hd x).hasFDerivAt.log (hpos x).ne').add_const 1).mul (hd2 x).hasFDerivAt).fderiv
  rw [show (fun x => (log (Z x) + 1) * fderiv ℝ Z x v) =
    (fun x => log (Z x) + 1) * fun x => fderiv ℝ Z x v from rfl, h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Bounds for `z log z` and for the terms of its derivatives, if all factors are bounded by
`a`. -/
theorem abs_entropy_terms_le {z a : ℝ} (hz : 0 < z) (h1 : z ≤ a) (h2 : z⁻¹ ≤ a) :
    |z * log z| ≤ 3 * a ^ 3 ∧ (∀ u, |u| ≤ a → |(log z + 1) * u| ≤ 2 * a ^ 3) ∧
      ∀ u v, |u| ≤ a → |v| ≤ a → |u * v / z| ≤ a ^ 3 := by
  have ha : 1 ≤ a := by
    by_contra! h
    linarith [(one_lt_inv₀ hz).2 (h1.trans_lt h)]
  have hlog : |log z| ≤ a := by
    refine abs_le.2 ⟨?_, (log_le_self hz.le).trans h1⟩
    have := (log_le_self (inv_pos.2 hz).le).trans h2
    rw [log_inv] at this
    linarith
  have hsq : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  refine ⟨?_, fun u hu => ?_, fun u v hu hv => ?_⟩
  · rw [abs_mul, abs_of_pos hz]
    linarith [mul_le_mul h1 hlog (abs_nonneg _) (by linarith), sq_nonneg a]
  · rw [abs_mul]
    have h : |log z + 1| ≤ 2 * a := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    linarith [mul_le_mul h hu (abs_nonneg _) (by linarith)]
  · rw [abs_div, abs_mul, abs_of_pos hz, pow_three']
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by linarith)) h2 (inv_pos.2 hz).le
      (by positivity)

variable {ι κ T : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup T] [NormedSpace ℝ T]

local notation "γⁿ" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- **The derivative of the mean of `Z log Z` along a Gaussian path.** `Z` is a positive function of
a parameter and a Gaussian vector `A s *ᵥ ξ`. The function `Z`, its inverse and its derivatives
grow at most exponentially. -/
theorem hasDerivAt_integral_mul_log_comp_prodMk_mulVec_pi_gaussianReal [DecidableEq κ]
    {Z : T × (κ → ℝ) → ℝ} (hZ : ContDiff ℝ 1 Z) (hpos : ∀ p, 0 < Z p) {τ τ' : ℝ → T} {t C c : ℝ}
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt τ (τ' s) s ∧
      (∀ y, Z (τ s, y) ≤ C * exp (c * ∑ l, |y l|)) ∧
      (∀ y, (Z (τ s, y))⁻¹ ≤ C * exp (c * ∑ l, |y l|)) ∧
      (∀ l y, |fderiv ℝ Z (τ s, y) (0, Pi.single l 1)| ≤ C * exp (c * ∑ l, |y l|)) ∧
      ∀ y, |fderiv ℝ Z (τ s, y) (τ' s, 0)| ≤ C * exp (c * ∑ l, |y l|))
    (hZt : ContDiff ℝ 2 fun y => Z (τ t, y))
    (hZ2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ C * exp (c * ∑ l, |y l|))
    {A A' : ℝ → Matrix κ ι ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s)
    (hA' : ∀ l i, ContinuousAt (fun s => A' s l i) t) :
    HasDerivAt (fun s => ∫ ξ, Z (τ s, A s *ᵥ ξ) * log (Z (τ s, A s *ᵥ ξ)) ∂γⁿ)
      ((∑ l, ∑ k, (∑ i, A' t l i * A t k i) *
        ∫ ξ, (fderiv ℝ (fun y => Z (τ t, y)) (A t *ᵥ ξ) (Pi.single l 1) *
          fderiv ℝ (fun y => Z (τ t, y)) (A t *ᵥ ξ) (Pi.single k 1) / Z (τ t, A t *ᵥ ξ) +
          (log (Z (τ t, A t *ᵥ ξ)) + 1) *
            fderiv ℝ (fun y => fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1))
              (A t *ᵥ ξ) (Pi.single k 1)) ∂γⁿ) +
        ∫ ξ, (log (Z (τ t, A t *ᵥ ξ)) + 1) * fderiv ℝ Z (τ t, A t *ᵥ ξ) (τ' t, 0) ∂γⁿ) t := by
  have hd : Differentiable ℝ Z := hZ.differentiable one_ne_zero
  have hF (p w : T × (κ → ℝ)) := fderiv_mul_log (hd p) (hpos p).ne' w
  obtain ⟨-, ha, hb, hl, -⟩ := h.self_of_nhds
  have hK (y : κ → ℝ) : 3 * C ^ 3 * exp (3 * c * ∑ l, |y l|) =
      3 * (C * exp (c * ∑ l, |y l|)) ^ 3 := by
    rw [mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  have hle {a : ℝ} (ha : 0 ≤ a) : 2 * a ^ 3 ≤ 3 * a ^ 3 := by gcongr; norm_num
  refine (hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal
    (F := fun p => Z p * log (Z p)) (τ' := τ') (C := 3 * C ^ 3) (c := 3 * c)
    (hZ.mul (hZ.log fun p => (hpos p).ne')) ?_ (hZt.mul (hZt.log fun y => (hpos _).ne'))
    (fun k l y => ?_) hA hA').congr_deriv ?_
  · filter_upwards [h] with s hs
    have hb (y : κ → ℝ) := abs_entropy_terms_le (hpos (τ s, y)) (hs.2.1 y) (hs.2.2.1 y)
    have h0 (y : κ → ℝ) := hle ((hpos (τ s, y)).le.trans (hs.2.1 y))
    simp only [hF, hK]
    exact ⟨hs.1, fun y => (hb y).1, fun l y => ((hb y).2.1 _ (hs.2.2.2.1 l y)).trans (h0 y),
      fun y => ((hb y).2.1 _ (hs.2.2.2.2 y)).trans (h0 y)⟩
  · rw [fderiv_fderiv_mul_log hZt fun y => hpos _, hK]
    have hsec (j : κ) : |fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single j 1)| ≤
        C * exp (c * ∑ l, |y l|) := by
      rw [fderiv_section_apply hd]
      exact hl j y
    have hb' := abs_entropy_terms_le (hpos (τ t, y)) (ha y) (hb y)
    linarith [abs_add_le (fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1) *
      fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single k 1) / Z (τ t, y)) ((log (Z (τ t, y)) + 1) *
        fderiv ℝ (fun y => fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1)) y (Pi.single k 1)),
      hb'.2.1 _ (hZ2 k l y), hb'.2.2 _ _ (hsec l) (hsec k)]
  · simp only [fun y v w => fderiv_fderiv_mul_log hZt (fun y => hpos _) y v w, hF]

end ProbabilityTheory

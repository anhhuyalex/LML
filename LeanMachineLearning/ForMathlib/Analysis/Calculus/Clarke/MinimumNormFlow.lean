/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.PathDifferentiable
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Gradient flows of path differentiable functions

Let `f` be a path differentiable function on a Hilbert space and let `w` be an absolutely
continuous curve with `w'(t) ∈ -∂f(w(t))` for almost every `t`, where `∂f` is Clarke's generalized
gradient. The chain rule holds for every element of `∂f(w(t))` at the same time. This has the
following consequences.

* `PathDifferentiable.ae_norm_le_and_hasDerivAt_of_flow`: the flow always chooses the element of
  `∂f(w(t))` of minimal norm, and `f ∘ w` has the derivative `-‖w'‖²`.
* `PathDifferentiable.add_integral_norm_deriv_sq_eq_of_flow`: the energy identity
  `f (w b) + ∫ ‖w'‖² = f (w a)`.
* `PathDifferentiable.antitoneOn_of_flow`: `f` does not increase along the flow.
* `PathDifferentiable.mul_sub_le_sub_of_flow`: the flow passes near a stationary point, because
  `f (w a) - f (w b)` is at least `b - a` times a lower bound of the squared norms of the
  generalized gradients along the curve.

## References

* D. Davis, D. Drusvyatskiy, S. Kakade and J. D. Lee, *Stochastic subgradient method converges on
  tame functions*, Found. Comput. Math. 20 (2020), Lemma 5.2.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 9.
-/

public section

open MeasureTheory Set TauCeti

namespace PathDifferentiable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ}
  {w : ℝ → E} {a b : ℝ}

/-- **Gradient flow follows the generalized gradient of minimal norm.** Let `f` be path
differentiable and `w` absolutely continuous on the interval between `a` and `b`. For almost every
`t`, if `w'(t) = -ζ` for some generalized gradient `ζ` of `f` at `w t`, then `ζ` has the smallest
norm of all generalized gradients of `f` at `w t`, and `f ∘ w` has the derivative `-‖ζ‖ ^ 2` at `t`.
-/
theorem ae_norm_le_and_hasDerivAt_of_flow (hf : PathDifferentiable f)
    (hw : AbsolutelyContinuousOnInterval w a b) :
    ∀ᵐ t, t ∈ uIcc a b → ∀ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t →
        (∀ ξ ∈ clarkeSubdiff f (w t), ‖ζ‖ ≤ ‖ξ‖) ∧ HasDerivAt (fun t ↦ f (w t)) (-‖ζ‖ ^ 2) t := by
  filter_upwards [hf.ae_hasDerivAt_comp hw] with t ht hmem ζ hζ hd
  set v := (InnerProductSpace.toDual ℝ E).symm ζ with hv
  have hnorm : ‖v‖ = ‖ζ‖ := LinearIsometryEquiv.norm_map _ ζ
  have hζv : ζ v = ‖ζ‖ ^ 2 := by
    rw [← hnorm, ← real_inner_self_eq_norm_sq, hv, InnerProductSpace.toDual_symm_apply]
  have hζd := ht hmem _ hd ζ hζ
  refine ⟨fun ξ hξ ↦ ?_, by rwa [map_neg, hζv] at hζd⟩
  have h : ‖ζ‖ * ‖ζ‖ ≤ ‖ξ‖ * ‖ζ‖ :=
    calc ‖ζ‖ * ‖ζ‖ = ζ v := by rw [hζv, sq]
      _ = ξ v := by simpa using hζd.unique (ht hmem _ hd ξ hξ)
      _ ≤ ‖ξ‖ * ‖ζ‖ := hnorm ▸ (le_abs_self _).trans (ξ.le_opNorm v)
  rcases (norm_nonneg ζ).eq_or_lt with h0 | h0
  · exact h0 ▸ norm_nonneg ξ
  · exact le_of_mul_le_mul_right h h0

/-- Along a gradient flow `w` of a path differentiable function `f`, the derivative of `f ∘ w` is
`-‖w'‖ ^ 2` almost everywhere. -/
theorem ae_hasDerivAt_neg_norm_deriv_sq_of_flow (hf : PathDifferentiable f)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hflow : ∀ᵐ t, t ∈ uIcc a b → ∃ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t ↦ f (w t)) (-‖deriv w t‖ ^ 2) t := by
  filter_upwards [hflow, hf.ae_norm_le_and_hasDerivAt_of_flow hw] with t ht h hmem
  obtain ⟨ζ, hζ, hd⟩ := ht hmem
  rw [hd.deriv, norm_neg, LinearIsometryEquiv.norm_map]
  exact (h hmem ζ hζ hd).2

/-- **The energy identity of gradient flow.** Let `f` be path differentiable, let `w` be absolutely
continuous, and for almost every `t` let `w'(t) = -ζ` for some generalized gradient `ζ` of `f` at
`w t`. Then `f (w b) + ∫ t in a..b, ‖w'(t)‖ ^ 2 = f (w a)`. -/
theorem add_integral_norm_deriv_sq_eq_of_flow (hf : PathDifferentiable f)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hflow : ∀ᵐ t, t ∈ uIcc a b → ∃ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t) :
    f (w b) + ∫ t in a..b, ‖deriv w t‖ ^ 2 = f (w a) := by
  have h : ∫ t in a..b, deriv (fun t ↦ f (w t)) t = ∫ t in a..b, -‖deriv w t‖ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hf.ae_hasDerivAt_neg_norm_deriv_sq_of_flow hw hflow] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem)).deriv
  rw [(hf.locallyLipschitz.comp_absolutelyContinuousOnInterval hw).integral_deriv_eq_sub,
    intervalIntegral.integral_neg] at h
  linarith

/-- **A gradient flow passes near a stationary point.** Let `f` be path differentiable, let `w` be
absolutely continuous on `[a, b]`, and for almost every `t` let `w'(t) = -ζ` for some generalized
gradient `ζ` of `f` at `w t`. If `c ≤ ‖ζ‖ ^ 2` for all generalized gradients `ζ` at the points of
the curve, then `c * (b - a) ≤ f (w a) - f (w b)`. -/
theorem mul_sub_le_sub_of_flow (hf : PathDifferentiable f) (hab : a ≤ b)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hflow : ∀ᵐ t, t ∈ uIcc a b → ∃ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t) {c : ℝ}
    (hc : ∀ t ∈ Icc a b, ∀ ζ ∈ clarkeSubdiff f (w t), c ≤ ‖ζ‖ ^ 2) :
    c * (b - a) ≤ f (w a) - f (w b) := by
  have hlin : AbsolutelyContinuousOnInterval (fun t ↦ c * t) a b :=
    (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval
  have hmono : MonotoneOn (fun t ↦ -f (w t) - c * t) (uIcc a b) := by
    refine ((hf.locallyLipschitz.comp_absolutelyContinuousOnInterval hw).neg.sub
      hlin).monotoneOn_of_ae_nonneg ?_
    filter_upwards [hflow, hf.ae_norm_le_and_hasDerivAt_of_flow hw] with t ht h hmem
    obtain ⟨ζ, hζ, hd⟩ := ht hmem
    have hlin' : HasDerivAt (fun t ↦ c * t) (c * 1) t := (hasDerivAt_id t).const_mul c
    rw [((h hmem ζ hζ hd).2.neg.sub hlin').deriv]
    linarith [hc t (uIcc_of_le hab ▸ hmem) ζ hζ]
  have h := hmono left_mem_uIcc right_mem_uIcc hab
  simp only at h
  linarith

/-- **A path differentiable function does not increase along its gradient flow.** -/
theorem antitoneOn_of_flow (hf : PathDifferentiable f)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hflow : ∀ᵐ t, t ∈ uIcc a b → ∃ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t) :
    AntitoneOn (fun t ↦ f (w t)) (uIcc a b) := by
  have h : MonotoneOn (fun t ↦ -f (w t)) (uIcc a b) := by
    refine (hf.locallyLipschitz.comp_absolutelyContinuousOnInterval
      hw).neg.monotoneOn_of_ae_nonneg ?_
    filter_upwards [hf.ae_hasDerivAt_neg_norm_deriv_sq_of_flow hw hflow] with t ht hmem
    rw [(ht hmem).neg.deriv, neg_neg]
    positivity
  exact fun s hs t ht hst ↦ neg_le_neg_iff.1 (h hs ht hst)

end PathDifferentiable

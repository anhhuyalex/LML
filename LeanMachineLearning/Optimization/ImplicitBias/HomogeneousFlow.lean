/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.PathDifferentiable
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.EulerIdentity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.MinimumNormFlow
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
import LeanMachineLearning.Optimization.ImplicitBias.SmoothedMargin
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Clarke.Calculus

/-!
# The smoothed margin does not decrease along the gradient flow of a homogeneous model

Let the margins `m i : E → ℝ` of finitely many examples be positively homogeneous of degree `L > 0`
and path differentiable, as for a ReLU network without bias terms. Let `w` be a gradient flow of the
exponential loss `∑ i, exp (-m i w)` or of its logarithm, in the sense of Clarke's generalized
gradient. If the smoothed margin `-log (∑ i, exp (-m i w)) / ‖w‖ ^ L` is positive at some time, then
it does not decrease after this time.

* `monotoneOn_div_norm_rpow_of_flow`: the general statement. It concerns a function `F` which
  increases along its own flow and satisfies `L * F w ≤ ⟪v, w⟫` for the direction `v` of the flow.
* `mul_neg_log_sum_exp_neg_le_neg_apply`: the last inequality for the smooth minimum of homogeneous
  margins.
* `monotoneOn_smoothedMargin_of_clarke_flow_log`, `monotoneOn_smoothedMargin_of_clarke_flow`: the
  smoothed margin along the flow of the logarithm of the loss, and along the flow of the loss.

## References

* K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*,
  ICLR 2020.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 10.2 and Theorem 10.3.
-/

public section

open Finset MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L t₀ T : ℝ} {w : ℝ → E}

/-- **Monotone normalized values along a flow.** Let `w` be absolutely continuous on `[t₀, T]`. For
almost every `t` let `w'(t) = a • v` with `a ≥ 0`, where `F ∘ w` has the derivative `a * ‖v‖ ^ 2` at
`t` and `L * F (w t) ≤ ⟪v, w t⟫`, with `L > 0`. If `F` is positive only at nonzero points and
`F (w t₀) > 0`, then `F (w t) / ‖w t‖ ^ L` is nondecreasing on `[t₀, T]`. -/
theorem monotoneOn_div_norm_rpow_of_flow {F : E → ℝ} (hL : 0 < L) (hT : t₀ ≤ T)
    (hw : AbsolutelyContinuousOnInterval w t₀ T)
    (hFw : AbsolutelyContinuousOnInterval (fun t ↦ F (w t)) t₀ T)
    (hflow : ∀ᵐ t, t ∈ uIcc t₀ T → ∃ v : E, ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt w (a • v) t ∧
      HasDerivAt (fun t ↦ F (w t)) (a * ‖v‖ ^ 2) t ∧ L * F (w t) ≤ ⟪v, w t⟫)
    (h0 : ∀ x, 0 < F x → x ≠ 0) (hpos : 0 < F (w t₀)) :
    MonotoneOn (fun t ↦ F (w t) / ‖w t‖ ^ L) (Icc t₀ T) := by
  rw [← uIcc_of_le hT]
  have hmono : MonotoneOn (fun t ↦ F (w t)) (uIcc t₀ T) := by
    refine hFw.monotoneOn_of_ae_nonneg ?_
    filter_upwards [hflow] with t ht hmem
    obtain ⟨v, a, ha, -, hF, -⟩ := ht hmem
    rw [hF.deriv]
    positivity
  have hFpos (t : ℝ) (ht : t ∈ uIcc t₀ T) : 0 < F (w t) :=
    hpos.trans_le (hmono left_mem_uIcc ht (uIcc_of_le hT ▸ ht).1)
  have hwpos (t : ℝ) (ht : t ∈ uIcc t₀ T) : 0 < ‖w t‖ := norm_pos_iff.2 (h0 _ (hFpos t ht))
  have hnorm := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hw
  have hsq : AbsolutelyContinuousOnInterval (fun t ↦ ‖w t‖ ^ 2) t₀ T :=
    (funext fun t ↦ sq ‖w t‖ : (fun t ↦ ‖w t‖ ^ 2) = _) ▸ hnorm.mul hnorm
  refine (hFw.monotoneOn_div_rpow_of_ae (c := L / 2) hsq hFpos
    (fun t ht ↦ pow_pos (hwpos t ht) 2) ?_).congr fun t ht ↦ ?_
  · filter_upwards [hflow] with t ht hmem
    obtain ⟨v, a, ha, hv, hF, hL'⟩ := ht hmem
    have hFt := hFpos t hmem
    have hwt := hwpos t hmem
    refine ⟨hF.differentiableAt, hv.norm_sq.differentiableAt, ?_⟩
    have hd : deriv (fun t ↦ ‖w t‖ ^ 2) t = 2 * (a * ⟪v, w t⟫) := by
      rw [hv.norm_sq.deriv, real_inner_smul_right, real_inner_comm]
    rw [hF.deriv, hd, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hFt]
    have hin : 0 ≤ ⟪v, w t⟫ := (by positivity : 0 ≤ L * F (w t)).trans hL'
    have h : L * F (w t) * ⟪v, w t⟫ ≤ ‖v‖ ^ 2 * ‖w t‖ ^ 2 :=
      calc L * F (w t) * ⟪v, w t⟫ ≤ ⟪v, w t⟫ * ⟪v, w t⟫ := mul_le_mul_of_nonneg_right hL' hin
        _ ≤ (‖v‖ * ‖w t‖) * (‖v‖ * ‖w t‖) := mul_self_le_mul_self hin (real_inner_le_norm _ _)
        _ = ‖v‖ ^ 2 * ‖w t‖ ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left h ha]
  · simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ L two_ne_zero]

variable {ι : Type*} [Fintype ι] {m : ι → E → ℝ}

/-- The derivative of the exponential loss as a function of the margins. -/
private theorem hasStrictFDerivAt_sum_exp_neg (y : ι → ℝ) :
    HasStrictFDerivAt (fun y : ι → ℝ ↦ ∑ i, Real.exp (-y i))
      (∑ i, Real.exp (-y i) • -(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y :=
  HasStrictFDerivAt.fun_sum fun i _ ↦ (hasStrictFDerivAt_apply i y).neg.exp

/-- The mean of the margins `y i` with weights `exp (-y i)` is at least the smooth minimum. -/
private theorem neg_log_mul_le_sum (y : ι → ℝ) :
    -Real.log (∑ i, Real.exp (-y i)) * ∑ i, Real.exp (-y i) ≤ ∑ i, Real.exp (-y i) * y i := by
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (neg_log_sum_exp_neg_le y i) (Real.exp_pos _).le

omit [Fintype ι] in
/-- Positive homogeneity of the vector of the margins. -/
private theorem margins_smul (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) (c : ℝ)
    (hc : 0 < c) (v : E) : (fun i ↦ m i (c • v)) = c ^ L • fun i ↦ m i v :=
  funext fun i ↦ hm i c hc v

/-- **Approximate homogeneity of the exponential loss.** Let the margins be continuous at `w` and
positively homogeneous of degree `L ≥ 0`, and let the loss `𝓛 = ∑ i, exp (-m i)` be Lipschitz near
`w`. Every generalized gradient `ζ` of `𝓛` at `w` satisfies `-L 𝓛(w) log 𝓛(w) ≤ -ζ w`. -/
theorem mul_neg_log_mul_sum_exp_neg_le_neg_apply (hL : 0 ≤ L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) {w : E}
    (hc : ∀ i, ContinuousAt (m i) w) {K : NNReal} {U : Set E} (hU : U ∈ 𝓝 w)
    (hlip : LipschitzOnWith K (fun w ↦ ∑ i, Real.exp (-m i w)) U) {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ TauCeti.clarkeSubdiff (fun w ↦ ∑ i, Real.exp (-m i w)) w) :
    L * (-Real.log (∑ i, Real.exp (-m i w)) * ∑ i, Real.exp (-m i w)) ≤ -ζ w := by
  have hc' : ContinuousAt (fun w i ↦ m i w) w := continuousAt_pi.2 hc
  have hg := hasStrictFDerivAt_sum_exp_neg fun i ↦ m i w
  have h := TauCeti.apply_self_eq_of_mem_clarkeSubdiff_comp_of_forall_pos
    (m := fun w i ↦ m i w) hlip hU hc' hg (margins_smul hm) hζ
  rw [h, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ((neg_log_mul_le_sum _).trans_eq ?_) hL
  simp

/-- **Approximate homogeneity of the logarithm of the exponential loss.** Let the margins be
continuous at `w` and positively homogeneous of degree `L ≥ 0`, and let
`w ↦ log (∑ i, exp (-m i w))` be Lipschitz near `w`. Every generalized gradient `ζ` of this function
at `w` satisfies `-L log (∑ i, exp (-m i w)) ≤ -ζ w`. -/
theorem mul_neg_log_sum_exp_neg_le_neg_apply [Nonempty ι] (hL : 0 ≤ L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) {w : E}
    (hc : ∀ i, ContinuousAt (m i) w) {K : NNReal} {U : Set E} (hU : U ∈ 𝓝 w)
    (hlip : LipschitzOnWith K (fun w ↦ Real.log (∑ i, Real.exp (-m i w))) U) {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ TauCeti.clarkeSubdiff (fun w ↦ Real.log (∑ i, Real.exp (-m i w))) w) :
    L * -Real.log (∑ i, Real.exp (-m i w)) ≤ -ζ w := by
  have hpos : 0 < ∑ i, Real.exp (-m i w) := sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  have hc' : ContinuousAt (fun w i ↦ m i w) w := continuousAt_pi.2 hc
  have hg := (hasStrictFDerivAt_sum_exp_neg fun i ↦ m i w).log hpos.ne'
  have h := TauCeti.apply_self_eq_of_mem_clarkeSubdiff_comp_of_forall_pos
    (m := fun w i ↦ m i w) hlip hU hc' hg (margins_smul hm) hζ
  rw [h, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ hL
  have h' := (le_div_iff₀ hpos).2 (neg_log_mul_le_sum fun i ↦ m i w)
  refine h'.trans_eq ?_
  simp [div_eq_inv_mul]

/-- If the margins are positively homogeneous of positive degree, the smooth minimum of the margins
is positive only at nonzero weights. -/
private theorem ne_zero_of_neg_log_sum_exp_neg_pos [Nonempty ι] (hL : 0 < L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) {w : E}
    (h : 0 < -Real.log (∑ i, Real.exp (-m i w))) : w ≠ 0 := by
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h2 := hm i 2 two_pos 0
  rw [smul_zero] at h2
  have h1 : (1 : ℝ) < 2 ^ L := Real.one_lt_rpow one_lt_two hL
  have h0 : m i 0 = 0 := by
    have : (2 ^ L - 1) * m i 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 h1).ne'
  exact (h.trans_le (neg_log_sum_exp_neg_le (fun i ↦ m i 0) i)).ne' h0

variable [Nonempty ι] [CompleteSpace E]

/-- **The smoothed margin is nondecreasing along the flow of the logarithm of the loss.** Let the
margins be path differentiable and positively homogeneous of degree `L > 0`. Let `w` be absolutely
continuous on `[t₀, T]`, and for almost every `t` let `w'(t) = -ζ` for some generalized gradient `ζ`
of `w ↦ log (∑ i, exp (-m i w))` at `w t`. If the smoothed margin is positive at `t₀`, then it is
nondecreasing on `[t₀, T]`. -/
theorem monotoneOn_smoothedMargin_of_clarke_flow_log (hL : 0 < L) (hT : t₀ ≤ T)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v)
    (hpd : ∀ i, PathDifferentiable (m i)) (hw : AbsolutelyContinuousOnInterval w t₀ T)
    (hflow : ∀ᵐ t, t ∈ uIcc t₀ T →
      ∃ ζ ∈ TauCeti.clarkeSubdiff (fun w ↦ Real.log (∑ i, Real.exp (-m i w))) (w t),
        HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t)
    (hpos : 0 < -Real.log (∑ i, Real.exp (-m i (w t₀)))) :
    MonotoneOn (fun t ↦ -Real.log (∑ i, Real.exp (-m i (w t))) / ‖w t‖ ^ L) (Icc t₀ T) := by
  have hpdF : PathDifferentiable fun w ↦ Real.log (∑ i, Real.exp (-m i w)) := by
    refine ContDiff.comp_pathDifferentiable (n := 1)
      (g := fun y : ι → ℝ ↦ Real.log (∑ i, Real.exp (-y i))) ?_ one_ne_zero (.pi hpd)
    exact ContDiff.log (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).neg.exp)
      fun y ↦ (sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty).ne'
  refine monotoneOn_div_norm_rpow_of_flow (F := fun w ↦ -Real.log (∑ i, Real.exp (-m i w))) hL hT hw
    (hpdF.locallyLipschitz.comp_absolutelyContinuousOnInterval hw).neg ?_
    (fun _ h ↦ ne_zero_of_neg_log_sum_exp_neg_pos hL hm h) hpos
  filter_upwards [hflow, hpdF.ae_norm_le_and_hasDerivAt_of_flow hw] with t ht hchain hmem
  obtain ⟨ζ, hζ, hd⟩ := ht hmem
  obtain ⟨K, U, hU, hK⟩ := hpdF.locallyLipschitz (w t)
  refine ⟨-(InnerProductSpace.toDual ℝ E).symm ζ, 1, zero_le_one, by rwa [one_smul], ?_, ?_⟩
  · refine (hchain hmem ζ hζ hd).2.neg.congr_deriv ?_
    rw [neg_neg, one_mul, norm_neg, LinearIsometryEquiv.norm_map]
  · rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    exact mul_neg_log_sum_exp_neg_le_neg_apply hL.le hm
      (fun i ↦ (hpd i).locallyLipschitz.continuous.continuousAt) hU hK hζ

/-- **The smoothed margin is nondecreasing along the flow of the exponential loss.** Let the margins
be path differentiable and positively homogeneous of degree `L > 0`. Let `w` be absolutely
continuous on `[t₀, T]`, and for almost every `t` let `w'(t) = -ζ` for some generalized gradient `ζ`
of the loss `w ↦ ∑ i, exp (-m i w)` at `w t`. If the smoothed margin is positive at `t₀`, then it is
nondecreasing on `[t₀, T]`. -/
theorem monotoneOn_smoothedMargin_of_clarke_flow (hL : 0 < L) (hT : t₀ ≤ T)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v)
    (hpd : ∀ i, PathDifferentiable (m i)) (hw : AbsolutelyContinuousOnInterval w t₀ T)
    (hflow : ∀ᵐ t, t ∈ uIcc t₀ T →
      ∃ ζ ∈ TauCeti.clarkeSubdiff (fun w ↦ ∑ i, Real.exp (-m i w)) (w t),
        HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t)
    (hpos : 0 < -Real.log (∑ i, Real.exp (-m i (w t₀)))) :
    MonotoneOn (fun t ↦ -Real.log (∑ i, Real.exp (-m i (w t))) / ‖w t‖ ^ L) (Icc t₀ T) := by
  have hpos' (w : E) : 0 < ∑ i, Real.exp (-m i w) :=
    sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  have hpdF : PathDifferentiable fun w ↦ ∑ i, Real.exp (-m i w) :=
    ContDiff.comp_pathDifferentiable (n := 1) (g := fun y : ι → ℝ ↦ ∑ i, Real.exp (-y i))
      (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).neg.exp) one_ne_zero (.pi hpd)
  refine monotoneOn_div_norm_rpow_of_flow (F := fun w ↦ -Real.log (∑ i, Real.exp (-m i w))) hL hT hw
    ((hpdF.locallyLipschitz.comp_absolutelyContinuousOnInterval hw).log
      fun t _ ↦ (hpos' _).ne').neg ?_ (fun _ h ↦ ne_zero_of_neg_log_sum_exp_neg_pos hL hm h) hpos
  filter_upwards [hflow, hpdF.ae_norm_le_and_hasDerivAt_of_flow hw] with t ht hchain hmem
  obtain ⟨ζ, hζ, hd⟩ := ht hmem
  obtain ⟨K, U, hU, hK⟩ := hpdF.locallyLipschitz (w t)
  have h𝓛 := hpos' (w t)
  refine ⟨-((∑ i, Real.exp (-m i (w t)))⁻¹ • (InnerProductSpace.toDual ℝ E).symm ζ),
    ∑ i, Real.exp (-m i (w t)), h𝓛.le, by rwa [smul_neg, smul_inv_smul₀ h𝓛.ne'], ?_, ?_⟩
  · refine ((hchain hmem ζ hζ hd).2.log h𝓛.ne').neg.congr_deriv ?_
    simp only [norm_neg, norm_smul, LinearIsometryEquiv.norm_map, norm_inv,
      Real.norm_of_nonneg h𝓛.le]
    field_simp
  · simp only [inner_neg_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply, ← mul_neg]
    rw [le_inv_mul_iff₀ h𝓛]
    refine le_trans (le_of_eq (by ring)) (mul_neg_log_mul_sum_exp_neg_le_neg_apply hL.le hm
      (fun i ↦ (hpd i).locallyLipschitz.continuous.continuousAt) hU hK hζ)

end ImplicitBias

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivBoundOfSlope
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The second replica-symmetric equation

Let `c = 𝔼 tanh² (√r Z)`, which is the first replica-symmetric equation. The second equation is
`r = α g(c)`, where `g(c) = 𝔼 F'(√c Z)²` for `F x = log 𝔼 exp f(x + √(1 - c) ξ)`. In Lean, `g(c)` is
`oneJumpSecondMoment f 1 c c`. This file proves the second equation in two situations.

* The constant path `c` is at least as good in the variational formula as the other constant paths.
* The criterion for replica symmetry with one variable holds at `c`.

The function `f` is measurable with bounded oscillation. It need not be convex or continuous. For
`c > 0` the number `α` is arbitrary. For `c = 0`, and so `r = 0`, the comparison gives only
`α g(0) ≤ 0`, because the paths have no negative values. For `α ≥ 0` this is the equation
`α g(0) = 0`, so it holds also for functions that are not even. For `α < 0` it can fail:
`SpinGlasses.exists_forall_const_le_and_ne_mul_oneJumpSecondMoment`.

The proof compares `c` with `v = 𝔼 tanh² (√ρ Z)` for `ρ` near `r`. The entropies of the two constant
paths satisfy `S(v) - S(c) ≤ ρ (v - c) / 2`, so the slope between `c` and `v` of `-2 α V` is at most
`ρ` for `v > c` and at least `ρ` for `v < c`.

## Main results

* `SpinGlasses.hasDerivWithinAt_stepPathRecursion_const_of_oscillation`: the derivative of the
  recursion at constant paths, for functions of bounded oscillation.
* `SpinGlasses.deriv_le_and_eq_of_forall_sub_le`: the equation from an inequality for the slopes.
* `SpinGlasses.eq_mul_of_forall_mul_add_isingEntropy_const_le`: the equation for a constant
  minimizer, for any differentiable function in place of the recursion.
* `SpinGlasses.eq_mul_oneJumpSecondMoment_of_forall_const_le`: the equation for a constant path that
  is a minimizer among the constant paths.
* `SpinGlasses.eq_mul_oneJumpSecondMoment_of_forall_exists_le`: the equation from the criterion.
* `SpinGlasses.oneJumpSecondMoment_self_eq_perceptronRhat`: `g(c)` is `perceptronRhat f c` for
  differentiable `f` with a bounded derivative.
* `SpinGlasses.exists_forall_const_le_and_ne_mul_oneJumpSecondMoment`: for `α < 0` and `c = 0` the
  equation can fail.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C c r v α : ℝ}

/-! ### Derivatives at a constant path -/

/-- **The derivative of the recursion at constant paths** `c ∈ [0, 1)`, for a function of bounded
oscillation, which may be discontinuous. The derivative is one-sided at `c = 0`. -/
theorem hasDerivWithinAt_stepPathRecursion_const_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun v => stepPathRecursion f 1 1 (fun p => p) κ[v])
      (-(oneJumpSecondMoment f 1 c c) / 2) (Ici 0) c := by
  have hO := isBigO_of_oscillation hC
  obtain ⟨T, hcT, hT⟩ := exists_between hc.2
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - T)) (Real.sqrt_pos.2 (sub_pos.2 hT)).ne'
  have h := hasDerivWithinAt_stepPathRecursion_const h3 hD
    h5 hD₂ (hc.1.trans_lt hcT) ⟨hc.1, hcT.le⟩
  rw [stepPathDerivSecondMoment_const_eq_oneJumpSecondMoment,
    ← oneJumpSecondMoment_eq_of_smoothing hf hO hcT.le hcT.le hT.le] at h
  have e {v : ℝ} (hv : v ∈ Icc 0 T) := stepPathRecursion_eq_of_smoothing hf hO
    (isStepPath_const hv.1) (T := T) (by simpa using hv.2) hT.le
  refine (h.congr (fun v hv => e hv) (e ⟨hc.1, hcT.le⟩)).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcT)] with v h5 h6
  exact ⟨h5, (mem_Iio.1 h6).le⟩

/-- **The second moment is continuous on `[0, T]` for `T < 1`,** also for a discontinuous function
`f` of bounded oscillation. -/
theorem continuousOn_oneJumpSecondMoment_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {c T : ℝ} (hc : c ∈ Icc 0 T) (hT : T < 1) :
    ContinuousOn (oneJumpSecondMoment f 1 c) (Icc 0 T) := by
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - T)) (Real.sqrt_pos.2 (sub_pos.2 hT)).ne'
  exact (continuousOn_oneJumpSecondMoment h3 hD h5 hD₂
    (abs_deriv_deriv_parisiRecursion_le_add_sq h3 hD h5 hD₂) hc).congr fun s hs =>
      oneJumpSecondMoment_eq_of_smoothing hf (isBigO_of_oscillation hC) hc.2 hs.2 hT.le

/-- The integral of the second moment is differentiable at `c`. -/
private theorem hasDerivWithinAt_integral_oneJumpSecondMoment (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun v => ∫ s in c..v, oneJumpSecondMoment f 1 c s)
      (oneJumpSecondMoment f 1 c c) (Ici 0) c := by
  obtain ⟨T, hcT, hT⟩ := exists_between hc.2
  have hg := continuousOn_oneJumpSecondMoment_of_oscillation hf hC (T := T) ⟨hc.1, hcT.le⟩ hT
  have hmem : c ∈ Icc 0 T := ⟨hc.1, hcT.le⟩
  have : Fact (c ∈ Icc 0 T) := ⟨hmem⟩
  refine (intervalIntegral.integral_hasDerivWithinAt_right (by simp) (t := Icc 0 T) (s := Icc 0 T)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc c)
      (hg c hmem)).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcT)] with v h5 h6
  exact ⟨h5, (mem_Iio.1 h6).le⟩

/-! ### The equation from an inequality for the slopes -/

/-- The slopes of the entropy at constant paths: `S(v) - S(c) ≤ ρ (v - c) / 2` for
`v = 𝔼 tanh² (√ρ Z)`. The entropies are written with the fields `ρ` and `r`. -/
theorem isingFieldFunctional_const_add_sub_le (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℝ) :
    isingFieldFunctional 1 (fun p => p) κ[ρ] + ρ * v / 2 -
      (isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2) ≤ ρ * (v - c) / 2 := by
  have h := le_isingEntropy (stepPath 1 (fun p => p) κ[c]) (isStepPath_const hρ)
  rw [isingEntropy_const hr hc, EReal.coe_le_coe_iff, integral_congr_of_eqOn_Ico
    (g' := fun _ => ρ * c) (fun u hu => by rw [stepPath_const _ hu.1, stepPath_const _ hu.1])
      (left_mem_Icc.2 zero_le_one)] at h
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h
  linarith

/-- If `G(v) - G(c) ≤ ρ (v - c)` for all `ρ ≥ 0` and `v = 𝔼 tanh² (√ρ Z)`, then the derivative `d`
of `G` at `c = 𝔼 tanh² (√r Z)` is at most `r`, and equal to `r` for `r > 0`. -/
theorem deriv_le_and_eq_of_forall_sub_le {G : ℝ → ℝ} {d : ℝ} (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hG : HasDerivWithinAt G d (Ici 0) c)
    (h : ∀ ρ, 0 ≤ ρ → G (∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1) - G c ≤
      ρ * ((∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1) - c)) : d ≤ r ∧ (0 < r → d = r) := by
  subst hc
  obtain ⟨h1, h2⟩ := hG.le_and_ge_of_strictMonoOn_of_sub_le_mul
    (m := fun ρ => ∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1) strictMonoOn_integral_tanh_sq_sqrt
    (continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)).continuousWithinAt hr
    (fun ρ _ => (integral_tanh_sq_sqrt_mem_Icc ρ).1) h
  have hle := h1 (by
    rw [inter_eq_right.2 fun x hx => hr.trans (mem_Ioi.1 hx).le]; infer_instance)
  refine ⟨hle, fun hr0 => hle.antisymm (h2 ?_)⟩
  rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hr0))]
  infer_instance

/-- The conclusion for `d = α g(c)`, with the case `r = 0` for `α ≥ 0`. -/
private theorem eq_mul_of_le_and_eq {g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hα : 0 < r ∨ 0 ≤ α)
    (h : α * g ≤ r ∧ (0 < r → α * g = r)) : r = α * g := by
  rcases hr.eq_or_lt with rfl | hr0
  · exact (h.1.antisymm (mul_nonneg (hα.resolve_left (lt_irrefl _)) hg)).symm
  · exact (h.2 hr0).symm

/-! ### The second replica-symmetric equation -/

/-- **The equation for a constant minimizer, for any energy term.** Let `V` have the derivative
`-g / 2` at `c = 𝔼 tanh² (√r Z)` within `[0, ∞)`, with `g ≥ 0`. If `c` minimizes `α V(v) + S(v)`
over the constant paths `v ∈ [0, 1)`, and if `r > 0` or `α ≥ 0`, then `r = α g`. -/
theorem eq_mul_of_forall_mul_add_isingEntropy_const_le {V : ℝ → ℝ} {g : ℝ} (hr : 0 ≤ r)
    (hα : 0 < r ∨ 0 ≤ α) (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hg : 0 ≤ g)
    (hV : HasDerivWithinAt V (-g / 2) (Ici 0) c)
    (hmin : ∀ v ∈ Ico (0 : ℝ) 1,
      ((α * V c : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
        ((α * V v : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[v])) : r = α * g := by
  have hd := hV.const_mul (-2 * α)
  rw [show -2 * α * (-g / 2) = α * g by ring] at hd
  refine eq_mul_of_le_and_eq hr hg hα (deriv_le_and_eq_of_forall_sub_le hr hc hd fun ρ hρ => ?_)
  have h := hmin _ ⟨(integral_tanh_sq_sqrt_mem_Icc ρ).1, integral_tanh_sq_sqrt_lt_one hρ⟩
  rw [isingEntropy_const hr hc, isingEntropy_const hρ rfl] at h
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith [isingFieldFunctional_const_add_sub_le hr hc hρ
    (∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1)]

/-- **The second replica-symmetric equation for a constant minimizer.** Let `f` be measurable with
bounded oscillation, and let `c = 𝔼 tanh² (√r Z)`. Suppose that the variational functional at the
constant path `c` is at most its value at every constant path `v ∈ [0, 1)`. If `r > 0` or `α ≥ 0`,
then `r = α g(c)`, where `g(c) = oneJumpSecondMoment f 1 c c` is `𝔼 F'(√c Z)²` for
`F x = log 𝔼 exp f(x + √(1 - c) ξ)`, see `oneJumpSecondMoment_self`. For `r = 0` and `α ≥ 0` the
statement is `α F'(0)² = 0`. -/
theorem eq_mul_oneJumpSecondMoment_of_forall_const_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hr : 0 ≤ r) (hα : 0 < r ∨ 0 ≤ α)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hmin : ∀ v ∈ Ico (0 : ℝ) 1, ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[v] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[v])) :
    r = α * oneJumpSecondMoment f 1 c c :=
  eq_mul_of_forall_mul_add_isingEntropy_const_le hr hα hc (oneJumpSecondMoment_nonneg f 1 c c)
    (hasDerivWithinAt_stepPathRecursion_const_of_oscillation hf hC
      (hc ▸ ⟨(integral_tanh_sq_sqrt_mem_Icc r).1, integral_tanh_sq_sqrt_lt_one hr⟩)) hmin

/-- **The second replica-symmetric equation from the criterion.** Let `f` be measurable with bounded
oscillation, and let `c = 𝔼 tanh² (√r Z)`. If for each `v ∈ [0, 1)` there is `t ≥ 0` with
`α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`, and if `r > 0` or `α ≥ 0`, then
`r = α g(c)`. -/
theorem eq_mul_oneJumpSecondMoment_of_forall_exists_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hr : 0 ≤ r) (hα : 0 < r ∨ 0 ≤ α)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * v) : r = α * oneJumpSecondMoment f 1 c c := by
  have hm {ρ : ℝ} (hρ : 0 ≤ ρ) :
      ∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1 ∈ Ico (0 : ℝ) 1 :=
    ⟨(integral_tanh_sq_sqrt_mem_Icc ρ).1, integral_tanh_sq_sqrt_lt_one hρ⟩
  refine eq_mul_of_le_and_eq hr (oneJumpSecondMoment_nonneg f 1 c c) hα
    (deriv_le_and_eq_of_forall_sub_le hr hc ((hasDerivWithinAt_integral_oneJumpSecondMoment hf hC
      (hc ▸ hm hr)).const_mul α) fun ρ hρ => ?_)
  obtain ⟨t, ht, h1⟩ := h _ (hm hρ)
  have h2 := (isStepPath_const ht).isingFieldFunctional_const_sub_le hr
  have h3 := isingFieldFunctional_const_add_sub_le hρ rfl ht
    (∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1)
  have h4 := isingFieldFunctional_const_add_sub_le hr hc hρ
    (∫ z, Real.tanh (z * √ρ) ^ 2 ∂gaussianReal 0 1)
  simp only [Finset.sum_range_one, zero_add, one_ne_zero, ite_false, Nat.cast_one, Nat.cast_zero,
    sub_zero, one_mul] at h2
  rw [intervalIntegral.integral_same]
  linarith

/-- The second moment `g(c)` is Talagrand's function `perceptronRhat`, for a differentiable `f` with
a bounded derivative. -/
theorem oneJumpSecondMoment_self_eq_perceptronRhat {D : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (c : ℝ) :
    oneJumpSecondMoment f 1 c c = perceptronRhat f c := by
  rw [oneJumpSecondMoment_self, ← parisiRecursion_one_weight_one, perceptronRhat]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [(deriv_parisiRecursion hf hD 1 (fun _ => 1) fun _ => √(1 - c)).2.2]
  simp [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero,
    integral_tilted_eq_div]

/-- **For `α < 0` the second equation can fail at `c = 0`.** Let `f x = x` and `α = -1`. The
constant path `0` is a minimizer among the constant paths, but `α g(0) = -1` is not `0`. -/
theorem exists_forall_const_le_and_ne_mul_oneJumpSecondMoment :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧
      (∀ v ∈ Ico (0 : ℝ) 1, ((-1 * stepPathRecursion f 1 1 (fun p => p) κ[0] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[0]) ≤
        ((-1 * stepPathRecursion f 1 1 (fun p => p) κ[v] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[v])) ∧
      0 ≠ -1 * oneJumpSecondMoment f 1 0 0 := by
  have hL : LipschitzWith 1 fun x : ℝ => x := LipschitzWith.id
  refine ⟨fun x => x, hL, fun v hv => ?_, ?_⟩
  · have h := stepPathRecursion_const_le_const (f := fun x => x) measurable_id
      hL.isBigO_one_add_abs le_rfl hv.1 hv.2.le
    simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero] at h ⊢
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans
      (le_add_of_nonneg_right (isingEntropy_nonneg _))
  · have e (x : ℝ) : Real.log (∫ y, Real.exp (x + y) ∂gaussianReal 0 1) = x + 1 / 2 := by
      have h := integral_exp_mul_gaussianReal_zero_one 1
      simp only [one_mul, one_pow] at h
      simp only [Real.exp_add, integral_const_mul]
      rw [h, ← Real.exp_add, Real.log_exp]
    simp [oneJumpSecondMoment_self, e]

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyMassTransfer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MassTransfer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCriterion
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The criterion for replica symmetry is necessary

Let `c = 𝔼 tanh² (√r Z)`, let `g` be the second moment of the derivative along the recursion of the
constant path `c`, and let `γ = fieldSecondMoment r`. The criterion for the constant path `c` is:
for each `v ∈ [0, 1)` there is `t ≥ 0` with `α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`.
The file `ReplicaSymmetryCriterion` proves that the criterion is sufficient for a convex Lipschitz
activation function. This file proves that it is necessary.

The necessity compares the constant path only with the paths that have two values. It needs less:
the activation function is measurable and has bounded oscillation. It need not be convex or
continuous, and `α` may be negative. So for a convex Lipschitz activation function a constant path
is a minimizer among all paths if it is a minimizer among the paths with two values.

For the proof, move a small mass `e` of the constant path from `c` to `v`. The value of the
recursion changes by `-(e / 2) ∫ g over [c, v]` in the first order (`MassTransfer`), and the entropy
by at most `(e / 2) max over t ≥ 0 of (t v - r c - ∫ γ over [r, t])` (`EntropyMassTransfer`, a case
of the first variation of the entropy).

## Main results

* `SpinGlasses.exists_forall_le_of_forall_two_values_le`: the criterion is necessary.
* `SpinGlasses.forall_exists_le_of_perceptronParisiValue_eq_const`: the same statement for a
  constant path that attains the infimum in the variational formula.
* `SpinGlasses.tfae_perceptronParisiValue_eq_const`: for a convex Lipschitz activation function, the
  constant path is a minimizer, if and only if it is one among the paths with two values, if and
  only if the criterion holds.
* `SpinGlasses.perceptronParisiValue_eq_const_iff`: the equivalence with the criterion.
* `SpinGlasses.perceptronParisiValue_eq_log_integral_exp_iff`: the case `c = r = 0`, where the
  variational value is the annealed value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {C a b c r v α : ℝ} {K : ℝ≥0}

/-! ### The derivative in the mass for activation functions of bounded oscillation -/

/-- The integral of the second moment does not change if the terminal function is replaced by its
smoothing. -/
private theorem integral_oneJumpSecondMoment_eq_of_smoothing (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hab : a ≤ b) (hb : b ≤ 1) (hc : c ≤ b) :
    ∫ s in a..b, oneJumpSecondMoment f 1 c s = ∫ s in a..b, oneJumpSecondMoment
      (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - b) * ξ)) ∂gaussianReal 0 1)) b c s :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le hab] at hs
    exact oneJumpSecondMoment_eq_of_smoothing hf (isBigO_of_oscillation hC) hc hs.2 hb

/-- **The derivatives when mass is moved from a constant path, for activation functions of bounded
oscillation.** The first statement moves mass from `a` to the larger value `b`, and the second one
from `b` to the smaller value `a`. The function `f` may be discontinuous. -/
theorem tendsto_stepPathRecursion_two_values_sub_div_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    Tendsto (fun e : ℝ => (stepPathRecursion f 1 2 (twoValues (1 - e) 1) (twoValues a b) -
        stepPathRecursion f 1 1 (fun p => p) κ[a]) / e) (𝓝[>] 0)
      (𝓝 (-(∫ s in a..b, oneJumpSecondMoment f 1 a s) / 2)) ∧
    Tendsto (fun e : ℝ => (stepPathRecursion f 1 2 (twoValues e 1) (twoValues a b) -
        stepPathRecursion f 1 1 (fun p => p) κ[b]) / e) (𝓝[>] 0)
      (𝓝 ((∫ s in a..b, oneJumpSecondMoment f 1 b s) / 2)) := by
  have hO := isBigO_of_oscillation hC
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - b)) (Real.sqrt_pos.2 (sub_pos.2 hb)).ne'
  rw [integral_oneJumpSecondMoment_eq_of_smoothing hf hC hab hb.le hab,
    integral_oneJumpSecondMoment_eq_of_smoothing hf hC hab hb.le le_rfl,
    stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const ha) (T := b) (by simpa) hb.le,
    stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const (ha.trans hab)) (T := b) (by simp)
      hb.le]
  have h6 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) := stepPathRecursion_eq_of_smoothing hf hO
    (isStepPath_twoValues_weight hx ha hab) (T := b) (by simp) hb.le
  constructor
  · refine (tendsto_stepPathRecursion_two_values_sub_div_one_sub h3 hD h5 hD₂ ha
      hab le_rfl).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
    rw [h6 ⟨by linarith [he.2], by linarith [he.1]⟩]
  · refine (tendsto_stepPathRecursion_two_values_sub_div h3 hD h5 hD₂ ha hab
      le_rfl).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
    rw [h6 he]

/-! ### The criterion is necessary -/

/-- The law of a path with two values. -/
private theorem map_stepPath_two_values {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (hab : a ≤ b) : (volume.restrict (Ioo (0 : ℝ) 1)).map (stepPath 2 (twoValues x 1)
      (twoValues a b)) =
        ENNReal.ofReal x • Measure.dirac a + ENNReal.ofReal (1 - x) • Measure.dirac b := by
  rw [(isStepPath_twoValues_weight hx ha hab).map_stepPath]
  simp [Finset.sum_range_succ]

/-- A lower bound of the entropy of a path that is not better than a path with a finite value. -/
private theorem coe_add_mul_le_isingEntropy {q : ℝ → ℝ} {x y s e : ℝ} (he : e ≠ 0)
    (h : ((α * x : ℝ) : EReal) + (s : EReal) ≤ ((α * y : ℝ) : EReal) + isingEntropy q) :
    ((s + e * (-α * ((y - x) / e)) : ℝ) : EReal) ≤ isingEntropy q := by
  rw [show s + e * (-α * ((y - x) / e)) = α * x + s - α * y by field_simp; ring, EReal.coe_sub,
    EReal.coe_add]
  exact EReal.sub_le_of_le_add' h

/-- **The criterion for replica symmetry is necessary.** Let `f` be measurable with bounded
oscillation, and let `c = 𝔼 tanh² (√r Z)`. Suppose that the variational functional at the constant
path `c` is at most its value at each path with two values less than `1`. Then for each `v ∈ [0, 1)`
there is `t ≥ 0` with `α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`. The number `α` is real, and
`f` need not be convex. -/
theorem exists_forall_le_of_forall_two_values_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hmin : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ a b, 0 ≤ a → a ≤ b → b < 1 →
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
        ((α * stepPathRecursion f 1 2 (twoValues x 1) (twoValues a b) : ℝ) : EReal) +
          isingEntropy (stepPath 2 (twoValues x 1) (twoValues a b))) (hv : v ∈ Ico (0 : ℝ) 1) :
    ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * v := by
  have hc0 : 0 ≤ c := hc ▸ (integral_tanh_sq_sqrt_mem_Icc r).1
  have hc1 : c < 1 := hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)
  rw [isingEntropy_const hr hc] at hmin
  rcases le_total c v with hcv | hvc
  · have hx {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) : 1 - e ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [he.2], by linarith [he.1]⟩
    obtain ⟨t, ht, h⟩ := exists_field_of_add_le_isingEntropy_of_map_eq_dirac hr hc hv
      (Q := fun e => stepPath 2 (twoValues (1 - e) 1) (twoValues c v))
      (fun e he => (isStepPath_twoValues_weight (hx he) hc0 hcv).isMonotonePath
        (le_max_right c v))
      (fun e he => by rw [map_stepPath_two_values (hx he) hc0 hcv, sub_sub_cancel])
      ((tendsto_stepPathRecursion_two_values_sub_div_of_oscillation hf hC hc0 hcv
        hv.2).1.const_mul (-α)) (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
        exact coe_add_mul_le_isingEntropy he.1.ne' (hmin (1 - e) (hx he) c v hc0 hcv hv.2))
    exact ⟨t, ht, by linarith⟩
  · obtain ⟨t, ht, h⟩ := exists_field_of_add_le_isingEntropy_of_map_eq_dirac hr hc hv
      (Q := fun e => stepPath 2 (twoValues e 1) (twoValues v c))
      (fun e he => (isStepPath_twoValues_weight he hv.1 hvc).isMonotonePath (le_max_left c v))
      (fun e he => by rw [map_stepPath_two_values he hv.1 hvc, add_comm])
      ((tendsto_stepPathRecursion_two_values_sub_div_of_oscillation hf hC hv.1 hvc
        hc1).2.const_mul (-α)) (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
        exact coe_add_mul_le_isingEntropy he.1.ne' (hmin e he v c hv.1 hvc hc1))
    exact ⟨t, ht, by
      rw [intervalIntegral.integral_symm v c]
      linarith⟩

/-- **The criterion is necessary for replica symmetry.** Let `f` be measurable with bounded
oscillation, let `α ≥ 0`, and let `c = 𝔼 tanh² (√r Z)`. If the constant path `c` attains the infimum
in the variational formula, then the criterion holds at `c`. -/
theorem forall_exists_le_of_perceptronParisiValue_eq_const (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) :
    ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * v := fun _ hv =>
  exists_forall_le_of_forall_two_values_le hf hC hr hc (fun _ hx _ _ ha hab hb => h ▸
    perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf (isBigO_of_oscillation hC) hα
      (isStepPath_twoValues_weight hx ha hab) hb.le) hv

/-! ### The equivalence -/

/-- **The criterion characterizes replica symmetry.** Let `f` be convex and Lipschitz, let `α ≥ 0`,
and let `c = 𝔼 tanh² (√r Z)`. The following statements are equivalent: the constant path `c` attains
the infimum in the variational formula of the Ising perceptron; it is at least as good as each path
with two values less than `1`; for each `v ∈ [0, 1)` there is `t ≥ 0` with
`α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`. Convexity is used only for the implication from
the third statement to the first one. -/
theorem tfae_perceptronParisiValue_eq_const (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    List.TFAE [
      (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]),
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ a b, 0 ≤ a → a ≤ b → b < 1 →
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
            isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
          ((α * stepPathRecursion f 1 2 (twoValues x 1) (twoValues a b) : ℝ) : EReal) +
            isingEntropy (stepPath 2 (twoValues x 1) (twoValues a b)),
      ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
        (∫ s in r..t, fieldSecondMoment r s) ≤ t * v] := by
  tfae_have 1 → 2 := fun h x hx a b ha hab hb => h ▸
    perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf.continuous.measurable
      hf.isBigO_one_add_abs hα (isStepPath_twoValues_weight hx ha hab) hb.le
  tfae_have 2 → 3 := fun h v hv => exists_forall_le_of_forall_two_values_le
    hf.continuous.measurable (C := K) hf.abs_sub_le_mul_one_add_abs_sub hr hc h hv
  tfae_have 3 → 1 := perceptronParisiValue_eq_const_of_forall_exists_le hf hconv hα hr hc
  tfae_finish

/-- **Replica symmetry is equivalent to the criterion with one variable,** for a convex Lipschitz
activation function and `c = 𝔼 tanh² (√r Z)`. -/
theorem perceptronParisiValue_eq_const_iff (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    (perceptronParisiValue f α : EReal) =
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ↔
      ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
        (∫ s in r..t, fieldSecondMoment r s) ≤ t * v :=
  (tfae_perceptronParisiValue_eq_const hf hconv hα hr hc).out 1 3

/-- **The variational value is the annealed value** `α log 𝔼 exp f(G)`, if and only if for each
`v ∈ [0, 1)` there is `t ≥ 0` with `α ∫ g over [0, v] + ∫ γ over [0, t] ≤ t v`, where `g` and `γ`
belong to the constant paths `0`. The function `f` is convex and Lipschitz. -/
theorem perceptronParisiValue_eq_log_integral_exp_iff (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) ↔
      ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in 0..v, oneJumpSecondMoment f 1 0 s) +
        (∫ s in 0..t, fieldSecondMoment 0 s) ≤ t * v := by
  have h := perceptronParisiValue_eq_const_iff (c := 0) (r := 0) hf hconv hα le_rfl (by simp)
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path, mul_zero] at h
  rw [← h, EReal.coe_eq_coe_iff]

end SpinGlasses

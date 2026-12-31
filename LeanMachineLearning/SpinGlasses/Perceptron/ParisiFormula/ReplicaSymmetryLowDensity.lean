/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathTruncation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Replica symmetry at low density: a path and its mean

The variational formula for the perceptron with the function `f` minimizes `α V(q) + S(q)` over the
paths `q`. This file compares the functional at a path `q` and at the constant path `c = ∫ q`, for a
function `f ≤ 0` of bounded oscillation, which may be discontinuous. The entropy `S` gains
`∫ (q - c)² / 4`, and `V` loses at most a multiple of `∫ (q - c)²`. The part of the path with values
near `1` has no second derivative bound; it is removed with the truncation of
`SpinGlasses.inv_mul_stepPathRecursion_div_weight_le`, at a cost that is also a multiple of the
variance.

## Main results

* `SpinGlasses.stepPathRecursion_const_sub_mul_variance_le`: `V(q) ≥ V(c) - (L² + 32 E) Var q` for a
  mean `c ≤ 1 / 4`.
* `SpinGlasses.mul_stepPathRecursion_const_add_variance_le`: the gain
  `(1 / 4 - α (L² + 32 E)) Var q` of the functional.
* `SpinGlasses.sub_le_stepPathRecursion_add_isingEntropy_of_lt`: paths with a mean above `1 / 4`.
* `SpinGlasses.convexOn_toReal_isingEntropy_const_sub_sq`: `S(c) - c² / 4` is convex.
* `SpinGlasses.convexOn_stepPathRecursion_const_add_sq_of_oscillation`: `V(c)` is convex up to an
  explicit multiple of `c²`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C E L α c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **The part of a path with values above `1 / 2`.** If the mean `c` of the path is at most
`1 / 4`, there is a node `m = ζ j ≥ 1 / 2` such that the values up to `j` are at most `1 / 2`, the
mean of the first part is at most `c`, and `1 - m` is at most `16` times the variance. -/
private theorem exists_node_of_integral_le (h : IsStepPath k ζ q)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (hc1 : c ≤ 1 / 4) :
    ∃ j ≤ k, 1 / 2 ≤ ζ j ∧ q j ≤ 1 / 2 ∧
      ∫ u in (0 : ℝ)..1, stepPath j (fun p => ζ p / ζ j) q u ≤ c ∧
      1 - ζ j ≤ 16 * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 := by
  set j := Nat.findGreatest (fun p => q p ≤ 1 / 2) k
  have hjk : j ≤ k := Nat.findGreatest_le k
  have hqj : q j ≤ 1 / 2 := Nat.findGreatest_spec (P := fun p => q p ≤ 1 / 2) k.zero_le
    (by rw [h.value_zero]; norm_num)
  have hgt {p : ℕ} (hp : j ≤ p) (hpk : p < k) : 1 / 2 < q (p + 1) :=
    not_le.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_of_le hp) hpk)
  have hw : ∑ p ∈ Finset.Ico j k, (ζ (p + 1) - ζ p) = 1 - ζ j := by
    rw [Finset.sum_Ico_sub _ hjk, h.weight_last]
  have hw0 {p : ℕ} (hp : p ∈ Finset.Ico j k) := h.weight_sub_nonneg (Finset.mem_Ico.1 hp).2
  -- the split of an integral at the node `j`
  have hsplit (g : ℝ → ℝ) : ∫ u in (0 : ℝ)..1, g (stepPath k ζ q u) =
      ∑ p ∈ Finset.range j, (ζ (p + 1) - ζ p) * g (q (p + 1)) +
        ∑ p ∈ Finset.Ico j k, (ζ (p + 1) - ζ p) * g (q (p + 1)) := by
    rw [h.integral_comp_eq_sum, Finset.sum_range_add_sum_Ico _ hjk]
  have h1 : (1 - ζ j) * (1 / 2) ≤ ∑ p ∈ Finset.Ico j k, (ζ (p + 1) - ζ p) * q (p + 1) := by
    rw [← hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (hgt (Finset.mem_Ico.1 hp).1 (Finset.mem_Ico.1 hp).2).le (hw0 hp)
  have h2 : (1 - ζ j) * (1 / 16) ≤
      ∑ p ∈ Finset.Ico j k, (ζ (p + 1) - ζ p) * (q (p + 1) - c) ^ 2 := by
    rw [← hw, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw0 hp)
    have := hgt (Finset.mem_Ico.1 hp).1 (Finset.mem_Ico.1 hp).2
    calc (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hrange (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
      0 ≤ ∑ p ∈ Finset.range j, (ζ (p + 1) - ζ p) * g (q (p + 1)) :=
    Finset.sum_nonneg fun p hp => by
      have hp' := (Finset.mem_range.1 hp).trans_le hjk
      exact mul_nonneg (h.weight_sub_nonneg hp') (hg _ (h.value_nonneg hp'))
  have h3 := hsplit fun x => x
  rw [← hc] at h3
  have hm : 1 / 2 ≤ ζ j := by linarith [hrange (fun x => x) fun _ hx => hx]
  have hm0 : 0 < ζ j := by linarith
  refine ⟨j, hjk, hm, hqj, ?_, ?_⟩
  · have hj := h.div_weight hjk hm0
    have h4 : ∑ p ∈ Finset.range j, (ζ (p + 1) - ζ p) * q (p + 1) =
        ζ j * ∫ u in (0 : ℝ)..1, stepPath j (fun p => ζ p / ζ j) q u := by
      rw [hj.integral_comp_eq_sum fun x => x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_div, ← mul_assoc, mul_div_cancel₀ _ hm0.ne']
    have h5 := hj.integral_mem_Icc.2.trans hqj
    rw [h4] at h3
    linarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (h.weight_le_one hjk))]
  · have h4 := hsplit fun x => (x - c) ^ 2
    linarith [hrange (fun x => (x - c) ^ 2) fun _ _ => sq_nonneg _]

/-- **The value of the recursion at a path and at its mean,** for a path with values at most
`T < 1`. The activation `f` may be discontinuous. The number `L` bounds the second derivatives in
the recursion of the smoothing `x ↦ log 𝔼 exp f(x + √(1 - T) ξ)`. -/
theorem stepPathRecursion_const_sub_le_of_oscillation {T : ℝ} (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hT : T < 1)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - T) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (h : IsStepPath k ζ q) (hq : q k ≤ T) (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else c) -
        L ^ 2 / 4 * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤
      stepPathRecursion f 1 k ζ q := by
  have hO := isBigO_of_oscillation hC
  have hcm : c ∈ Icc 0 (q k) := hc ▸ h.integral_mem_Icc
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - T)) (Real.sqrt_pos.2 (by linarith)).ne'
  rw [stepPathRecursion_eq_of_smoothing hf hO h hq hT.le, stepPathRecursion_eq_of_smoothing hf hO
    (isStepPath_const hcm.1) (T := T) (by simpa using hcm.2.trans hq) hT.le]
  exact stepPathRecursion_integral_sub_le h3 hD h5 hD₂ (fun r ζ δ hζ _ => hL r ζ δ hζ) h hq hc

/-- The value of the recursion is nonpositive if `f ≤ 0`. -/
theorem stepPathRecursion_nonpos {T : ℝ} (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hf0 : ∀ x, f x ≤ 0) (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q ≤ 0 :=
  (stepPathRecursion_le_log_integral_exp hf hO h hT).trans (Real.log_nonpos
    (integral_nonneg fun _ => (Real.exp_pos _).le) ((integral_mono_of_nonneg
      (.of_forall fun _ => (Real.exp_pos _).le) (integrable_const (1 : ℝ))
        (.of_forall fun x => Real.exp_le_one_iff.2 (hf0 _))).trans_eq (by simp)))

/-- The arithmetic of the comparison of a path with its first part. -/
private theorem le_of_inv_mul_le {m V V' Vc W W' : ℝ} (hm : 1 / 2 ≤ m) (h1 : m⁻¹ * V' ≤ V)
    (h2 : Vc - L ^ 2 / 4 * W' ≤ V') (h3 : -E ≤ Vc) (h4 : Vc ≤ 0) (h5 : m * W' ≤ W)
    (h6 : 1 - m ≤ 16 * W) (h8 : 0 ≤ W) : Vc - (L ^ 2 + 32 * E) * W ≤ V := by
  have hm0 : 0 < m := by linarith
  have h7 : m⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num) hm
  have h9 : W' ≤ 2 * W := by
    by_contra! h9
    linarith [mul_lt_mul_of_pos_left h9 hm0, mul_le_mul_of_nonneg_right hm h8]
  have h10 : m⁻¹ * (1 - m) ≤ 32 * W := (mul_le_mul_of_nonneg_left h6 (inv_pos.2 hm0).le).trans <| by
    linarith [mul_le_mul_of_nonneg_right h7 h8]
  have h11 : m⁻¹ * (L ^ 2 / 4 * W') ≤ L ^ 2 * W :=
    calc m⁻¹ * (L ^ 2 / 4 * W') = L ^ 2 / 4 * m⁻¹ * W' := by ring
      _ ≤ L ^ 2 / 4 * m⁻¹ * (2 * W) := by gcongr
      _ ≤ L ^ 2 / 4 * 2 * (2 * W) := by gcongr
      _ = L ^ 2 * W := by ring
  have h12 : m⁻¹ * Vc = Vc + m⁻¹ * (1 - m) * Vc := by field_simp; ring
  have h13 : -(32 * W * E) ≤ m⁻¹ * (1 - m) * Vc :=
    calc -(32 * W * E) ≤ 32 * W * Vc := by linarith [mul_le_mul_of_nonneg_left h3 h8]
      _ ≤ _ := mul_le_mul_of_nonpos_right h10 h4
  linarith [mul_le_mul_of_nonneg_left h2 (inv_pos.2 hm0).le]

/-- **The value of the recursion at a path and at its mean,** for a function `f ≤ 0`. Let `L` bound
the second derivatives in the recursion of the smoothing `x ↦ log 𝔼 exp f(x + √(1/2) ξ)`, and let
`-E` be a lower bound of the value at the constant path `1 / 2`. If the mean `c` of the path `q` is
at most `1 / 4`, then `V(q) ≥ V(c) - (L² + 32 E) Var q`. -/
theorem stepPathRecursion_const_sub_mul_variance_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (hE : -E ≤ stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else 1 / 2))
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u)
    (hc1 : c ≤ 1 / 4) :
    stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else c) -
        (L ^ 2 + 32 * E) * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤
      stepPathRecursion f 1 k ζ q := by
  have hO := isBigO_of_oscillation hC
  obtain ⟨j, hjk, hm, hqj, hc', hV⟩ := exists_node_of_integral_le h hc hc1
  have hm0 : 0 < ζ j := by linarith
  have hj := h.div_weight hjk hm0
  have hc0 := hj.integral_mem_Icc.1
  have h1 := inv_mul_stepPathRecursion_div_weight_le hf hO hf0 h hq hjk hm0
  have h2 := stepPathRecursion_const_sub_le_of_oscillation hf hC (T := 1 / 2) (by norm_num) hL hj
    hqj rfl
  have h3 := stepPathRecursion_const_le_const hf hO (T := 1) hc0 hc' (by linarith)
  have h4 := stepPathRecursion_const_le_const hf hO (T := 1) (hc0.trans hc')
    (hc1.trans (by norm_num)) (b := 1 / 2) (by norm_num)
  have h5 := stepPathRecursion_nonpos hf hO hf0 (isStepPath_const (hc0.trans hc')) (T := 1)
    (by simp only [one_ne_zero, ite_false]; linarith)
  -- the variance of the first part
  have h6 : ζ j * ∫ u in (0 : ℝ)..1, (stepPath j (fun p => ζ p / ζ j) q u -
      ∫ u in (0 : ℝ)..1, stepPath j (fun p => ζ p / ζ j) q u) ^ 2 ≤
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 := by
    exact (mul_le_mul_of_nonneg_left (hj.integral_sub_sq_le rfl c) hm0.le).trans
      (h.mul_integral_div_weight_le hjk hm0 fun x => sq_nonneg (x - c))
  exact le_of_inv_mul_le hm h1 (h2.trans' (sub_le_sub_right h3 _)) (hE.trans h4) h5 h6 hV
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

/-- **The value of the variational functional at a path and at its mean.** If the mean `c` of the
path `q` is at most `1 / 4`, then `α V(q) + S(q)` exceeds `α V(c) + S(c)` by at least
`(1 / 4 - α (L² + 32 E)) Var q`. -/
theorem mul_stepPathRecursion_const_add_variance_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
      (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - 1 / 2) * ξ))
        ∂gaussianReal 0 1)) r ζ δ)) x| ≤ L)
    (hE : -E ≤ stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else 1 / 2))
    (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (hc1 : c ≤ 1 / 4) :
    ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else c) +
        (1 / 4 - α * (L ^ 2 + 32 * E)) * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) :
          EReal) + isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else c) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have h1 := mul_le_mul_of_nonneg_left
    (stepPathRecursion_const_sub_mul_variance_le hf hC hf0 hL hE h hq hc hc1) hα
  have h2 := (h.isMonotonePath hq).isingEntropy_const_add_variance_le hc
  rw [← isingEntropy_stepPath_const] at h2
  generalize ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 = W at h1 h2 ⊢
  refine le_trans ?_ (add_le_add (EReal.coe_le_coe_iff.2 h1) h2)
  rw [add_comm (isingEntropy _), ← add_assoc, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) _

/-- The value of the recursion at constant paths is continuous, for the constants below `1`. -/
theorem continuousOn_stepPathRecursion_const (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) {T : ℝ} (hT : T < 1) :
    ContinuousOn (fun c => stepPathRecursion f 1 1 (fun p => p) fun p => if p = 0 then 0 else c)
      (Icc 0 T) := by
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - T)) (Real.sqrt_pos.2 (by linarith)).ne'
  have h3 := (h1.differentiable (by norm_num)).lipschitzWith_of_abs_deriv_le fun x => (h2 x).1
  refine (continuous_stepPathRecursion_segment h3 T 1 (fun p => p) (fun _ => 0)
    fun p => if p = 0 then 0 else 1).continuousOn.congr fun c hc => ?_
  rw [stepPathRecursion_eq_of_smoothing hf (isBigO_of_oscillation hC) (isStepPath_const hc.1)
    (T := T) (by simpa using hc.2) hT.le]
  refine congrArg _ (funext fun p => ?_)
  split_ifs <;> simp

/-- The entropy of the constant path is a lower semicontinuous function of the constant. -/
theorem lowerSemicontinuous_isingEntropy_const : LowerSemicontinuous fun c : ℝ =>
    isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else c) := by
  refine lowerSemicontinuous_iSup fun k => lowerSemicontinuous_iSup fun ζ =>
    lowerSemicontinuous_iSup fun h => lowerSemicontinuous_iSup fun hh =>
        Continuous.lowerSemicontinuous ?_
  have h1 (c : ℝ) : ∫ u in (0 : ℝ)..1, stepPath k ζ h u *
      stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else c) u =
        (∫ u in (0 : ℝ)..1, stepPath k ζ h u) * c := by
    rw [← intervalIntegral.integral_mul_const]
    refine integral_congr_of_eqOn_Ico (fun u hu => ?_) (left_mem_Icc.2 zero_le_one)
    simp only [stepPath_const c hu.1]
  simp only [h1]
  exact continuous_coe_real_ereal.comp (by fun_prop)

/-- The entropy of the constant path `1 / 2` is at most `1`. -/
theorem isingEntropy_const_half_le :
    isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else 1 / 2) ≤ 1 := by
  obtain ⟨r, hr, h⟩ := exists_integral_tanh_sq_sqrt_eq (c := 1 / 2) (by norm_num)
  have hr0 : 0 ≤ r := by linarith
  rw [isingEntropy_const hr0 h.symm, isingFieldFunctional_of_one_interval (isStepPath_const hr0)]
  simp only [one_ne_zero, ite_false]
  have hi := TauCeti.integrable_pow_gaussianReal 0 1 2
  have h1 : ∫ x, Real.log (Real.cosh (√r * x)) ∂gaussianReal 0 1 ≤
      ∫ x, (r / 4 + x ^ 2) ∂gaussianReal 0 1 := by
    refine integral_mono_of_nonneg (.of_forall fun x => Real.log_nonneg (Real.one_le_cosh _))
      ((integrable_const _).add hi) (.of_forall fun x => ?_)
    refine (Real.log_cosh_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    linarith [sq_nonneg (√r / 2 - |x|), Real.sq_sqrt hr0, sq_abs x]
  rw [integral_add (integrable_const _) hi, integral_sq_gaussianReal_zero_one] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  exact_mod_cast (show _ ≤ (1 : ℝ) by linarith)

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-! ### The functional at constant paths -/

/-- The entropy of a constant path `c ∈ [0, 1)` is finite. -/
theorem coe_toReal_isingEntropy_const (hc : c ∈ Ico (0 : ℝ) 1) :
    ((isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal : EReal) =
      isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  obtain ⟨r, hr, h⟩ := exists_integral_tanh_sq_sqrt_eq hc
  rw [isingEntropy_const (hc.1.trans hr) h.symm, EReal.toReal_coe]

/-- **The entropy of the constant path is strongly convex:** `S(c) - c² / 4` is convex on
`[0, T]`, for `T < 1`. -/
theorem convexOn_toReal_isingEntropy_const_sub_sq {T : ℝ} (hT : T < 1) : ConvexOn ℝ (Icc 0 T)
    fun c => (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal - 1 / 4 * c ^ 2 := by
  refine convexOn_of_forall_exists_add_mul_sub_le (convex_Icc 0 T) fun m hm => ?_
  obtain ⟨r, hmr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hm.1, hm.2.trans_lt hT⟩
  have hS (c : ℝ) (hc : c ∈ Icc 0 T) := coe_toReal_isingEntropy_const ⟨hc.1, hc.2.trans_lt hT⟩
  rcases hm.1.eq_or_lt with rfl | hm0
  · refine ⟨0, fun c hc => ?_⟩
    have h1 := ((isStepPath_const hc.1).isMonotonePath
      le_rfl).sq_integral_div_four_le_isingEntropy rfl
    rw [integral_congr_of_eqOn_Ico (g' := fun _ => c) (fun u hu => stepPath_const c hu.1)
      (left_mem_Icc.2 zero_le_one), intervalIntegral.integral_const, ← hS c hc,
      EReal.coe_le_coe_iff] at h1
    simp only [sub_zero, one_smul] at h1
    have h2 : isingEntropy (stepPath 1 (fun p => p) κ[(0 : ℝ)]) = 0 := by
      simp only [ite_self, stepPath_const_zero, isingEntropy_zero]
    rw [h2, EReal.toReal_zero]
    linarith
  · refine ⟨(r - m) / 2, fun c hc => ?_⟩
    have hr0 := hm0.trans_le hmr
    have hx : 0 ≤ r + c - m := by linarith [hc.1]
    have h1 := sub_sq_le_isingFieldFunctional_const hr0 hr hx
    have h2 := le_isingEntropy (stepPath 1 (fun p => p) κ[c]) (isStepPath_const hx)
    rw [integral_congr_of_eqOn_Ico (g' := fun _ => (r + c - m) * c) (fun u hu => by
      rw [stepPath_const _ hu.1, stepPath_const _ hu.1]) (left_mem_Icc.2 zero_le_one),
      intervalIntegral.integral_const, ← hS c hc, EReal.coe_le_coe_iff] at h2
    simp only [sub_zero, one_smul] at h2
    rw [isingEntropy_const hr0.le hr.symm, EReal.toReal_coe]
    linarith

/-- The value of the recursion at constant paths plus a multiple of `c²` is convex. -/
theorem convexOn_stepPathRecursion_const_add_sq_of_oscillation {T : ℝ} (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hf0 : ∀ x, f x ≤ 0) (hT : T < 1)
    (hL : ∀ s x, |deriv (deriv (parisiRecursion (fun x => Real.log (∫ ξ, Real.exp
      (f (x + √(1 - T) * ξ)) ∂gaussianReal 0 1)) 1 (fun _ => 1) fun _ => s)) x| ≤ L)
    (hT0 : 0 ≤ T) (hE : -E ≤ stepPathRecursion f 1 1 (fun p => p) κ[T]) :
    ConvexOn ℝ (Icc 0 T) fun c =>
      stepPathRecursion f 1 1 (fun p => p) κ[c] + (L ^ 2 + 8 * L ^ 2 * E) / 4 * c ^ 2 := by
  have hO := isBigO_of_oscillation hC
  obtain ⟨h3, h5, -, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - T)) (Real.sqrt_pos.2 (by linarith)).ne'
  have h6 {c : ℝ} (hc : c ∈ Icc 0 T) := stepPathRecursion_eq_of_smoothing hf hO
    (isStepPath_const hc.1) (T := T) (by simpa using hc.2) hT.le
  rw [h6 (right_mem_Icc.2 hT0)] at hE
  refine (convexOn_stepPathRecursion_const_add_sq h3 hD h5 hD₂
    (fun x => ?_) hL hE).congr fun c hc => by simp only [h6 hc]
  exact Real.log_nonpos (integral_nonneg fun _ => (Real.exp_pos _).le) ((integral_mono_of_nonneg
    (.of_forall fun _ => (Real.exp_pos _).le) (integrable_const (1 : ℝ))
      (.of_forall fun x => Real.exp_le_one_iff.2 (hf0 _))).trans_eq (by simp))

/-! ### The bounds from the variational value at another density -/

/-- **The value at the constant path `1 / 2`** is at least `-(Λ + 1 / α₁)`, if the variational value
at the density `α₁` is at least `-α₁ Λ`. -/
theorem neg_add_inv_le_stepPathRecursion_const_half {α₁ Λ : ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hα₁ : 0 < α₁)
    (hΛ : -(α₁ * Λ) ≤ perceptronParisiValue f α₁) :
    -(Λ + α₁⁻¹) ≤ stepPathRecursion f 1 1 (fun p => p) κ[1 / 2] := by
  have h := (EReal.coe_le_coe_iff.2 hΛ).trans
    ((perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO hα₁.le
      (isStepPath_const (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by norm_num)).trans
        (add_le_add_right isingEntropy_const_half_le _))
  have h1 : -(α₁ * Λ) ≤ α₁ * stepPathRecursion f 1 1 (fun p => p) κ[1 / 2] + 1 := by
    exact_mod_cast h
  refine le_of_mul_le_mul_left ?_ hα₁
  have h2 := mul_inv_cancel₀ hα₁.ne'
  linarith

/-- **A path with a mean above `1 / 4`** has a value of at least `(1 - α / α₁) / 64 - α Λ`. -/
theorem sub_le_stepPathRecursion_add_isingEntropy_of_lt {α₁ Λ : ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α) (hα₁ : 0 < α₁) (hαα₁ : α ≤ α₁)
    (hΛ : -(α₁ * Λ) ≤ perceptronParisiValue f α₁) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : 1 / 4 < ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    (((1 - α * α₁⁻¹) / 64 - α * Λ : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have h1 := (EReal.coe_le_coe_iff.2 hΛ).trans
    (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hf hO hα₁.le h hq)
  have h2 := (h.isMonotonePath le_rfl).sq_integral_div_four_le_isingEntropy rfl
  rcases eq_top_or_lt_top (isingEntropy (stepPath k ζ q)) with ht | ht
  · rw [ht, EReal.coe_add_top]
    exact le_top
  lift isingEntropy (stepPath k ζ q) to ℝ using
    ⟨ht.ne, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩ with s hs
  generalize stepPathRecursion f 1 k ζ q = V at h1 ⊢
  have h3 : -(α₁ * Λ) ≤ α₁ * V + s := by exact_mod_cast h1
  have h4 := EReal.coe_le_coe_iff.1 h2
  refine (EReal.coe_le_coe_iff.2 ?_).trans_eq (EReal.coe_add _ _)
  have h5 : 1 / 64 ≤ s := by
    linarith [pow_le_pow_left₀ (by norm_num) hc.le 2]
  have h6 : α * α₁⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hα₁]
  have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h6)
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ α * α₁⁻¹ by positivity)
  have h9 : α * α₁⁻¹ * α₁ = α := inv_mul_cancel_right₀ hα₁.ne' α
  have h10 : α * α₁⁻¹ * (α₁ * V + s) = α * V + α * α₁⁻¹ * s := by linear_combination V * h9
  have h11 : α * α₁⁻¹ * -(α₁ * Λ) = -(α * Λ) := by linear_combination -Λ * h9
  linarith

end SpinGlasses

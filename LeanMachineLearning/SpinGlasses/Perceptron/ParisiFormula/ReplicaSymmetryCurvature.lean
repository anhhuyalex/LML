/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.IntegrableExpMul
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Topology.Semicontinuity.ERealAdd
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

/-!
# Replica symmetry from a bound of the curvature

Let `L` bound the second derivatives of all functions in the recursions with a total variance of at
most `1` that start from the activation `f` of the Ising perceptron. A path `q` with the mean `c`
loses at most `L² / 4` times its variance in the pattern term, and it gains `1 / 4` of its variance
in the entropy. So for `α L² ≤ 1` the constant path `c` is at least as good as `q`, and a constant
path attains the infimum in the variational formula. The function `f` does not have to be convex,
bounded or nonpositive.

For a variable `X` with values in `[A, B]` the function `f x = log 𝔼 exp ((β x + b) X)` satisfies
`0 ≤ f''` and `f'' + (f' - β m)² ≤ (β (B - A) / 2)²`, where `m` is the midpoint of the interval. The
recursion preserves both inequalities, so `L = (β (B - A) / 2)²`. This covers restricted Boltzmann
machines with bounded hidden units: the sum over the hidden units gives such an activation.

For an even `f` the minimizer is the constant path `0`. For `f x = log cosh (β x)` the bound is
`L = β²`, and the condition `α β⁴ ≤ 1` is necessary and sufficient: beyond it no constant path is a
minimizer, by `SpinGlasses.perceptronParisiValue_lt_const_log_cosh`.

## Main results

* `SpinGlasses.stepPathRecursion_const_add_variance_le_of_curvature`: a path and its mean.
* `SpinGlasses.exists_const_minimizer_of_curvature`: a constant minimizer exists if `α L² ≤ 1`.
* `SpinGlasses.IsMonotonePath.mul_log_add_integral_sq_le_of_even_of_curvature`: for an even
  activation the functional exceeds the annealed value by a multiple of `∫ q²`.
* `SpinGlasses.perceptronParisiValue_eq_of_even_of_curvature`: the value for even activations.
* `SpinGlasses.IsMonotonePath.coe_add_variance_le_of_curvature`: the growth of the functional.
* `SpinGlasses.IsMonotonePath.ae_eq_const_of_curvature`,
  `SpinGlasses.IsMonotonePath.ae_eq_zero_of_even_of_curvature`: for `α L² < 1` all minimizers are
  constant, and for an even activation the minimizer is unique.
* `SpinGlasses.exists_const_minimizer_cgf_mul_add`,
  `SpinGlasses.IsMonotonePath.ae_eq_const_cgf_mul_add`: the activations `log 𝔼 exp ((β x + b) X)`
  for a variable `X` with values in an interval.
* `SpinGlasses.exists_const_minimizer_log_cosh_add`: the activations `log cosh (β x + b)`.
* `SpinGlasses.exists_const_minimizer_log_cosh_iff`: the sharp condition `α β⁴ ≤ 1` for `b = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L α β b c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **The variational functional at a path and at its mean.** Let `L` bound the second derivatives
in the recursions that start from `f` and have a total variance of at most `1`. If the mean `c` of
the path `q` is less than `1`, then `α V(q) + S(q)` exceeds `α V(c) + S(c)` by at least `(1 - α L²)
/ 4` times the variance of `q`. -/
theorem stepPathRecursion_const_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (hc1 : c < 1) :
    ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have h1 := mul_le_mul_of_nonneg_left
    (stepPathRecursion_integral_sub_le hf hD hf' hD₂ hL h hq hc) hα
  have h2 := isingEntropy_const_add_variance_le h hc hc1
  generalize ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 = W at h1 h2 ⊢
  refine le_trans ?_ (add_le_add (EReal.coe_le_coe_iff.2 h1) h2)
  rw [add_comm (isingEntropy _), ← add_assoc, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) _

/-- The variational functional has a minimum over the constant paths `c ∈ [0, 1]`, for a Lipschitz
activation. -/
theorem exists_isMinOn_const_of_lipschitzWith {K : NNReal} (hf : LipschitzWith K f) (α : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, IsMinOn (fun c : ℝ =>
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) (Icc 0 1) c := by
  have e (c : ℝ) : (fun p : ℕ => κ[(0 : ℝ)] p + c * (κ[(1 : ℝ)] p - κ[(0 : ℝ)] p)) = κ[c] :=
    funext fun p => by by_cases hp : p = 0 <;> simp [hp]
  have h := continuous_stepPathRecursion_segment hf 1 1 (fun p => p) κ[0] κ[1]
  simp only [e] at h
  exact LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc
    ((lowerSemicontinuous_isingEntropy_const.lowerSemicontinuousOn _).coe_real_add
      (h.const_mul α).continuousOn)

/-- **Replica symmetry from a bound of the curvature.** Let `L` bound the second derivatives of all
functions in the recursions that start from `f` and have a total variance of at most `1`. If `α L² ≤
1`, then a constant path attains the infimum in the variational formula of the Ising perceptron. -/
theorem exists_const_minimizer_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hlip := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hf.continuous.measurable
  have hO := hlip.isBigO_one_add_abs
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const_of_lipschitzWith hlip α
  refine ⟨c, hc, le_antisymm (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα
    (isStepPath_const hc.1) (by simpa using hc.2)) ?_⟩
  rw [coe_perceptronParisiValue hm hO hα, ← iInf_isStepPath_lt_one_eq hm hO]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_
  have hm' := h.integral_mem_Icc
  refine (hmin ⟨hm'.1, hm'.2.trans hq.le⟩).trans (le_trans (add_le_add_left
    (EReal.coe_le_coe_iff.2 ?_) _) (stepPathRecursion_const_add_variance_le_of_curvature hf hD hf'
      hD₂ hL hα h hq.le rfl (hm'.2.trans_lt hq)))
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))

/-! ### Even activations -/

/-- For an even activation, the constant path `c` loses at most `L² c² / 4` against the path `0`:
the derivative of the recursion at the constant path `t` is `-ρ(t) / 2` with `0 ≤ ρ(t) ≤ L² t`,
because the derivative of an even function vanishes at `0`. -/
private theorem stepPathRecursion_zero_sub_le_const_of_even (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : f.Even) (hc : c ∈ Icc (0 : ℝ) 1) :
    stepPathRecursion f 1 1 (fun p => p) κ[0] - L ^ 2 / 4 * c ^ 2 ≤
      stepPathRecursion f 1 1 (fun p => p) κ[c] := by
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hasDerivWithinAt_stepPathRecursion_const hf hD hf' hD₂ one_pos ht).fun_add
      (((hasDerivWithinAt_id t _).fun_pow 2).const_mul (L ^ 2 / 4))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).mono interior_subset) (fun t ht => ?_)
      (left_mem_Icc.2 zero_le_one) hc hc.1
  · simp only [id] at hm
    linarith
  · have ht' := interior_subset ht
    have h1 := stepPathDerivSecondMoment_succ_sub_le hf hD hf' hD₂ hL (isStepPath_const ht'.1)
      (by simpa using ht'.2) (Nat.zero_lt_one)
    have h2 : stepPathDerivSecondMoment f 1 1 (fun p => p) κ[t] 0 = 0 := by
      rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_zero,
        (parisiRecursion_neg heven _ _ _).deriv.map_zero]
      simp
    simp only [h2, zero_add, one_ne_zero, ite_false, ite_true, sub_zero] at h1
    simp only [id]
    linarith

/-- **Growth of the variational functional for an even activation, at step paths.** Let `L` bound
the second derivatives of all functions in the recursions that start from the even function `f` and
have a total variance of at most `1`. Then the functional at the path `q` exceeds the annealed value
`α log 𝔼 exp f(G)` by at least `(1 - α L²) / 4 · ∫ q²`. This holds for every `α ≥ 0`. -/
theorem IsStepPath.mul_log_add_integral_sq_le_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : f.Even) (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hm := h.integral_mem_Icc
  have h1 := stepPathRecursion_integral_sub_le hf hD hf' hD₂ hL h hq rfl
  have h2 := stepPathRecursion_zero_sub_le_const_of_even hf hD hf' hD₂ hL heven
    ⟨hm.1, hm.2.trans hq⟩
  rw [h.integral_sub_sq rfl] at h1
  simp only [ite_self, stepPathRecursion_zero_path] at h2
  refine le_trans ?_ (add_le_add_right (integral_sq_div_four_le_isingEntropy h) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (sub_le_iff_le_add.1 h1)) hα
  linarith

/-- **Growth of the variational functional for an even activation, at monotone paths:** the
functional at `q` exceeds the annealed value by at least `(1 - α L²) / 4 · ∫ q²`. -/
theorem IsMonotonePath.mul_log_add_integral_sq_le_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : f.Even) (hα : 0 ≤ α) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, q u ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  have hi := integrable_and_integrable_exp_of_isBigO hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  simpa only [sub_zero] using hq.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath
    hf.continuous.measurable hi.1 hi.2 (F := fun _ => 0) continuous_const fun k ζ p hp hp1 => by
      simpa only [sub_zero] using
        hp.mul_log_add_integral_sq_le_of_even_of_curvature hf hD hf' hD₂ hL heven hα hp1

/-- If the functional at every step path is at least the annealed value, then the variational value
is the annealed value. The functions `f(G)` and `exp f(G)` have to be integrable. -/
theorem perceptronParisiValue_eq_of_forall_isStepPath (hf : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (h : ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) : ℝ) : EReal) ≤
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  refine le_antisymm (perceptronParisiValue_mem_Icc_of_integrable hf hfi hfe hα).2 ?_
  rw [← EReal.coe_le_coe_iff, coe_perceptronParisiValue_of_integrable hf hfi hfe hα]
  exact le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 => h k ζ q hq hq1

/-- **Even activations:** if `f` is even and `α L² ≤ 1`, then the constant path `0` attains the
infimum, and the variational value is the annealed value `α log 𝔼 exp f(G)`. -/
theorem perceptronParisiValue_eq_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  have hi := integrable_and_integrable_exp_of_isBigO hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  refine perceptronParisiValue_eq_of_forall_isStepPath hf.continuous.measurable hi.1 hi.2 hα
    fun k ζ q hq hq1 => (EReal.coe_le_coe_iff.2 ?_).trans
      (hq.mul_log_add_integral_sq_le_of_even_of_curvature hf hD hf' hD₂ hL heven hα hq1)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))

/-! ### Uniqueness -/

/-- The variational functional at any step path exceeds the variational value by at least
`(1 - α L²) / 4` times the variance of the path. -/
private theorem coe_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ((perceptronParisiValue f α + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hcm : c ∈ Icc 0 (q k) := hc ▸ h.integral_mem_Icc
  rcases (hcm.2.trans hq).lt_or_eq with hc1 | hc1
  · refine le_trans ?_
      (stepPathRecursion_const_add_variance_le_of_curvature hf hD hf' hD₂ hL hα h hq hc hc1)
    rw [EReal.coe_add, EReal.coe_add, add_right_comm]
    exact add_le_add_left (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα
      (isStepPath_const hcm.1) (by simpa using hc1.le)) _
  · -- a path with the mean `1` has no variance
    have h1 : ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤ 0 := by
      have h2 : c ^ 2 = ∫ u in (0 : ℝ)..1, stepPath k ζ q u := by rw [← hc, hc1, one_pow]
      rw [h.integral_sub_sq hc, sub_nonpos, h2]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((h.intervalIntegrable_mul h.monotone_stepPath.intervalIntegrable).congr
          fun u _ => (sq _).symm) h.monotone_stepPath.intervalIntegrable fun u _ => ?_
      exact pow_le_of_le_one (h.stepPath_nonneg u) ((h.stepPath_le u).trans hq) two_ne_zero
    refine le_trans (EReal.coe_le_coe_iff.2 ?_)
      (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα h hq)
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 - α * L ^ 2) / 4 by linarith) h1]

/-- **Growth of the variational functional.** Let `L` bound the second derivatives in the recursions
that start from `f` and have a total variance of at most `1`, and let `α L² ≤ 1`. The variational
functional at a monotone path `q` exceeds the variational value by at least `(1 - α L²) / 4` times
the variance of `q`. -/
theorem IsMonotonePath.coe_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    ((perceptronParisiValue f α + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (q u - ∫ v in (0 : ℝ)..1, q v) ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  have hi := integrable_and_integrable_exp_of_isBigO hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  exact hq.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath hf.continuous.measurable hi.1 hi.2
    (F := fun c => c) continuous_id fun k ζ p hp hp1 =>
      SpinGlasses.coe_add_variance_le_of_curvature hf hD hf' hD₂ hL hα hαL hp hp1 rfl

/-- **All minimizers are constant if `α L² < 1`:** a monotone path that attains the infimum in the
variational formula is almost everywhere equal to its mean. -/
theorem IsMonotonePath.ae_eq_const_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 < 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q =
      perceptronParisiValue f α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = ∫ v in (0 : ℝ)..1, q v :=
  hq.ae_eq_const_of_add_mul_integral_sq_sub_le (by linarith)
    (hq.coe_add_variance_le_of_curvature hf hD hf' hD₂ hL hα hαL.le) hqP

/-- **Uniqueness for even activations:** if `f` is even and `α L² < 1`, then the constant path `0`
is the only minimizer of the variational formula. -/
theorem IsMonotonePath.ae_eq_zero_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α) (hαL : α * L ^ 2 < 1) {q : ℝ → ℝ}
    (hq : IsMonotonePath 1 q) (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue f α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  refine hq.ae_eq_const_of_add_mul_integral_sq_sub_le (κ := (1 - α * L ^ 2) / 4) (by linarith)
    ?_ hqP
  rw [perceptronParisiValue_eq_of_even_of_curvature hf hD hf' hD₂ hL heven hα hαL.le]
  simpa only [sub_zero] using
    hq.mul_log_add_integral_sq_le_of_even_of_curvature hf hD hf' hD₂ hL heven hα

/-! ### Cumulant generating functions of bounded variables -/

section BoundedUnit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ] {X : Ω → ℝ}
  {A B : ℝ}

/-- **The curvature for a bounded unit.** Let `X` have values in `[A, B]`, and let
`f x = log 𝔼 exp ((β x + b) X)`. The function `f` is twice differentiable, `f'` is bounded, and all
functions in the recursion that starts from `f`, with weights in `[0, 1]`, have a second derivative
of absolute value at most `(β (B - A) / 2)²`. The second derivative of `f` has the same bound. -/
theorem curvature_cgf_mul_add (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) (β b : ℝ) :
    Differentiable ℝ (fun x => cgf X μ (β * x + b)) ∧
      (∀ x, |deriv (fun x => cgf X μ (β * x + b)) x| ≤ |β| * max |A| |B|) ∧
      Differentiable ℝ (deriv fun x => cgf X μ (β * x + b)) ∧
      (∀ x, |deriv (deriv fun x => cgf X μ (β * x + b)) x| ≤ (β * (B - A) / 2) ^ 2) ∧
      ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
        (parisiRecursion (fun x => cgf X μ (β * x + b)) r ζ δ)) x| ≤ (β * (B - A) / 2) ^ 2 := by
  have hset : integrableExpSet X μ = univ :=
    TauCeti.integrableExpSet_eq_univ_of_mem_Icc hX hb
  have han (t : ℝ) : AnalyticAt ℝ (cgf X μ) t := analyticAt_cgf (by simp [hset])
  have h (x : ℝ) : HasDerivAt (fun x => β * x + b) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).add_const b
  have h1 (x : ℝ) : HasDerivAt (fun x => cgf X μ (β * x + b)) (deriv (cgf X μ) (β * x + b) * β) x :=
    (han _).differentiableAt.hasDerivAt.comp x (h x)
  have e1 : (deriv fun x => cgf X μ (β * x + b)) = fun x => deriv (cgf X μ) (β * x + b) * β :=
    funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun x => deriv (cgf X μ) (β * x + b) * β)
      (deriv (deriv (cgf X μ)) (β * x + b) * β * β) x :=
    ((han _).deriv.differentiableAt.hasDerivAt.comp x (h x)).mul_const β
  have hd1 : Differentiable ℝ fun x => cgf X μ (β * x + b) := fun x => (h1 x).differentiableAt
  have hD (x : ℝ) : |deriv (fun x => cgf X μ (β * x + b)) x| ≤ |β| * max |A| |B| := by
    have hm := deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb (β * x + b)
    rw [e1, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hm.1 hm.2) (abs_nonneg β)
  have hd2 : Differentiable ℝ (deriv fun x => cgf X μ (β * x + b)) :=
    e1 ▸ fun x => (h2 x).differentiableAt
  have e2 (x : ℝ) : deriv (deriv fun x => cgf X μ (β * x + b)) x =
      β ^ 2 * deriv (deriv (cgf X μ)) (β * x + b) := by
    rw [e1, (h2 x).deriv]; ring
  have h0 (x : ℝ) : 0 ≤ deriv (deriv fun x => cgf X μ (β * x + b)) x := by
    rw [e2]
    exact mul_nonneg (sq_nonneg β) (deriv_deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb _).1
  -- the variance is at most `((B - A) / 2)²` minus the square of the distance to the midpoint
  have hK (x : ℝ) : deriv (deriv fun x => cgf X μ (β * x + b)) x +
      (deriv (fun x => cgf X μ (β * x + b)) x - β * (A + B) / 2) ^ 2 ≤ (β * (B - A) / 2) ^ 2 := by
    rw [e2, e1]
    linarith [mul_le_mul_of_nonneg_left
      (deriv_deriv_cgf_mem_Icc_of_ae_mem_Icc hX hb (β * x + b)).2 (sq_nonneg β)]
  have hD₂ (x : ℝ) : |deriv (deriv fun x => cgf X μ (β * x + b)) x| ≤ (β * (B - A) / 2) ^ 2 := by
    rw [abs_of_nonneg (h0 x)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hK x)
  exact ⟨hd1, hD, hd2, hD₂, fun r ζ δ hζ x => abs_deriv_deriv_parisiRecursion_le_of_sq_sub hd1 hD
    hd2 hD₂ (fun x => (neg_nonpos.2 (sq_nonneg _)).trans (h0 x)) hK δ hζ x⟩

/-- **Replica symmetry for a bounded unit.** Let `X` have values in `[A, B]`. If
`α (β (B - A) / 2)⁴ ≤ 1`, then a constant path attains the infimum in the variational formula of the
Ising perceptron with the activation `x ↦ log 𝔼 exp ((β x + b) X)`. This is the activation of a
restricted Boltzmann machine with hidden units that are independent copies of `X`, in a field `b`.
-/
theorem exists_const_minimizer_cgf_mul_add (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B)
    (hα : 0 ≤ α) (hαβ : α * (β * (B - A) / 2) ^ 4 ≤ 1) (b : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue (fun x => cgf X μ (β * x + b)) α : EReal) =
      ((α * stepPathRecursion (fun x => cgf X μ (β * x + b)) 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curvature_cgf_mul_add hX hb β b
  exact exists_const_minimizer_of_curvature h1 h2 h3 h4 (fun r ζ δ hζ _ => h5 r ζ δ hζ) hα
    (by rwa [← pow_mul])

/-- **All minimizers are constant for a bounded unit:** let `X` have values in `[A, B]`, and let
`α (β (B - A) / 2)⁴ < 1`. A monotone path that attains the infimum in the variational formula for
the activation `x ↦ log 𝔼 exp ((β x + b) X)` is almost everywhere equal to its mean. -/
theorem IsMonotonePath.ae_eq_const_cgf_mul_add (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) (hα : 0 ≤ α) (hαβ : α * (β * (B - A) / 2) ^ 4 < 1) {q : ℝ → ℝ}
    (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion (fun x => cgf X μ (β * x + b)) 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue (fun x => cgf X μ (β * x + b)) α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = ∫ v in (0 : ℝ)..1, q v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curvature_cgf_mul_add hX hb β b
  exact hq.ae_eq_const_of_curvature h1 h2 h3 h4 (fun r ζ δ hζ _ => h5 r ζ δ hζ) hα
    (by rwa [← pow_mul]) hqP

end BoundedUnit

/-! ### The activation `log cosh (β x + b)` -/

/-- The function `log cosh` is the cumulant generating function of a random sign, which has values
in `[-1, 1]`. -/
private theorem log_cosh_mul_add_eq_cgf (β b : ℝ) :
    (fun x => Real.log (Real.cosh (β * x + b))) =
      fun x => cgf id TauCeti.Probability.rademacherMeasure (β * x + b) :=
  funext fun _ => (TauCeti.Probability.cgf_id_rademacherMeasure _).symm

/-- A random sign has values in `[-1, 1]`. -/
theorem ae_rademacherMeasure_mem_Icc :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Icc (-1 : ℝ) 1 :=
  (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
    fun _ hx => by rcases hx with rfl | rfl <;> norm_num

/-- **Replica symmetry for `log cosh (β x + b)`:** if `α β⁴ ≤ 1`, then a constant path attains the
infimum in the variational formula of the Ising perceptron. -/
theorem exists_const_minimizer_log_cosh_add (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) (b : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x + b))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x + b))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  rw [log_cosh_mul_add_eq_cgf]
  exact exists_const_minimizer_cgf_mul_add (A := -1) (B := 1) aemeasurable_id
    ae_rademacherMeasure_mem_Icc hα (by norm_num; exact hαβ) b

/-- **The annealed value for `log cosh (β x)`:** if `α β⁴ ≤ 1`, then the variational value of the
Ising perceptron is `α β² / 2`. -/
theorem perceptronParisiValue_log_cosh (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α = α * (β ^ 2 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curvature_cgf_mul_add (A := -1) (B := 1)
    (μ := TauCeti.Probability.rademacherMeasure) aemeasurable_id ae_rademacherMeasure_mem_Icc β 0
  rw [← log_cosh_mul_add_eq_cgf] at h1 h2 h3 h4 h5
  simp only [add_zero] at h1 h2 h3 h4 h5
  rw [perceptronParisiValue_eq_of_even_of_curvature h1 h2 h3 h4 (fun r ζ δ hζ _ => h5 r ζ δ hζ)
    (fun x => by rw [mul_neg, Real.cosh_neg]) hα (by rw [← pow_mul]; norm_num; exact hαβ)]
  have h := logMeanExp_log_cosh_gaussianReal 0 β
  simp only [logMeanExp_one, zero_add, Real.cosh_zero, Real.log_one] at h
  rw [h]

/-- **The sharp condition for `log cosh (β x)`:** a constant path attains the infimum in the
variational formula of the Ising perceptron if and only if `α β⁴ ≤ 1`. -/
theorem exists_const_minimizer_log_cosh_iff (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔ α * β ^ 4 ≤ 1 := by
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ?_⟩
  · by_contra! h1
    exact (perceptronParisiValue_lt_const_log_cosh h1 hc).ne h
  · simpa only [add_zero] using exists_const_minimizer_log_cosh_add hα h 0

/-- **The annealed value is exact only for `α β⁴ ≤ 1`:** for `α ≥ 0`, the variational value of the
Ising perceptron with the activation `log cosh (β x)` is `α β² / 2` if and only if `α β⁴ ≤ 1`. -/
theorem perceptronParisiValue_log_cosh_eq_iff (hα : 0 ≤ α) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α = α * (β ^ 2 / 2) ↔
      α * β ^ 4 ≤ 1 := by
  refine ⟨fun h => ?_, perceptronParisiValue_log_cosh hα⟩
  refine (exists_const_minimizer_log_cosh_iff hα).1 ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  have h1 := logMeanExp_log_cosh_gaussianReal 0 β
  simp only [logMeanExp_one, zero_add, Real.cosh_zero, Real.log_one] at h1
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path]
  rw [h, h1]

end SpinGlasses

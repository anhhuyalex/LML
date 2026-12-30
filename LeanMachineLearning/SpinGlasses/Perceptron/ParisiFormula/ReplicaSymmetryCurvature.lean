/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshFourthMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath
public import Mathlib.Algebra.Group.EvenFunction
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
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
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyVarianceStrict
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

* `SpinGlasses.HasCurvatureBound`: the hypothesis on `f`. It is stated with approximations by smooth
  Lipschitz functions, so that it allows quadratic growth.
* `SpinGlasses.HasCurvatureBound.const_add_variance_le`: a path and its mean.
* `SpinGlasses.HasCurvatureBound.exists_const_minimizer`: a constant minimizer exists if
  `α L² ≤ 1`.
* `SpinGlasses.HasCurvatureBound.coe_add_variance_le`: the growth of the functional.
* `SpinGlasses.HasCurvatureBound.ae_eq_const`: for `α L² ≤ 1` all minimizers are constant.
* `SpinGlasses.HasCurvatureBound.mul_log_add_integral_sq_add_le`: for an even activation the
  functional exceeds the annealed value by a multiple of `∫ q²` plus a positive gap for `q ≠ 0`.
* `SpinGlasses.HasCurvatureBound.perceptronParisiValue_eq`,
  `SpinGlasses.HasCurvatureBound.ae_eq_zero`: the value for even activations, and uniqueness, both
  for `α L² ≤ 1`.
* `SpinGlasses.exists_const_minimizer_cgf_mul_add`,
  `SpinGlasses.IsMonotonePath.ae_eq_const_cgf_mul_add`: the activations `log 𝔼 exp ((β x + b) X)`
  for a variable `X` with values in an interval.
* `SpinGlasses.exists_const_minimizer_log_cosh_add`: the activations `log cosh (β x + b)`.
* `SpinGlasses.exists_const_minimizer_log_cosh_iff`: the sharp condition `α β⁴ ≤ 1` for `b = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D L α β b c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-! ### Curvature bounds -/

/-- **A bound `L` of the curvature.** The function `f` is the limit of smooth Lipschitz functions
`g n` for which `L` bounds the second derivatives of all functions in the recursions with weights in
`[0, 1]` and a total variance of at most `1`. The limit is meant for the values `V(q)` of the
recursion at every step path `q` with values in `[0, 1]`. The functions `g n` are even if `f` is
even, and `f(G)` and `exp f(G)` are integrable for a standard Gaussian variable `G`.

A smooth Lipschitz function can be its own approximation, by `HasCurvatureBound.of_abs_deriv_le`.
The approximations allow functions `f` of quadratic growth. -/
structure HasCurvatureBound (f : ℝ → ℝ) (L : ℝ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The function is integrable for the Gaussian law. -/
  integrable : Integrable f (gaussianReal 0 1)
  /-- The exponential of the function is integrable for the Gaussian law. -/
  integrable_exp : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)
  /-- The smooth Lipschitz approximations. -/
  exists_approximation : ∃ g : ℕ → ℝ → ℝ, (∀ n, (f.Even → (g n).Even) ∧ Differentiable ℝ (g n) ∧
      (∃ D, ∀ x, |deriv (g n) x| ≤ D) ∧ Differentiable ℝ (deriv (g n)) ∧
      ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
        ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x,
          |deriv (deriv (parisiRecursion (g n) r ζ δ)) x| ≤ L) ∧
    ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      Tendsto (fun n => stepPathRecursion (g n) 1 k ζ q) atTop (𝓝 (stepPathRecursion f 1 k ζ q))

/-- A smooth Lipschitz function has the curvature bound `L` if `L` bounds the second derivatives of
all functions in its recursions. -/
theorem HasCurvatureBound.of_abs_deriv_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) :
    HasCurvatureBound f L :=
  have hi := integrable_and_integrable_exp_of_isBigO hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  ⟨hf.continuous.measurable, hi.1, hi.2, fun _ => f, fun _ => ⟨id, hf, ⟨D, hD⟩, hf', hL⟩,
    fun _ _ _ _ _ => tendsto_const_nhds⟩

/-- The bound of the recursions with no level is a bound of `f''`. -/
private theorem abs_deriv_deriv_le_of_forall_recursion
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (x : ℝ) : |deriv (deriv f) x| ≤ L := by
  simpa only [parisiRecursion_zero] using hL 0 0 0 (by simp) (by simp) x

/-- **The recursion at a path and at its mean:** the value `V(q)` is at least the value at the
constant path with the same mean, minus `L² / 4` times the variance of the path. -/
theorem HasCurvatureBound.stepPathRecursion_const_sub_le (hf : HasCurvatureBound f L)
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    stepPathRecursion f 1 1 (fun p => p) κ[c] -
      L ^ 2 / 4 * ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤ stepPathRecursion f 1 k ζ q := by
  obtain ⟨g, hg, hlim⟩ := hf.exists_approximation
  have hm : c ∈ Icc 0 (q k) := hc ▸ h.integral_mem_Icc
  refine le_of_tendsto_of_tendsto' ((hlim _ _ _ (isStepPath_const hm.1)
    (by simpa using hm.2.trans hq)).sub_const _) (hlim k ζ q h hq) fun n => ?_
  obtain ⟨-, h1, ⟨D, h2⟩, h3, h4⟩ := hg n
  exact stepPathRecursion_integral_sub_le h1 h2 h3 (abs_deriv_deriv_le_of_forall_recursion h4) h4 h
    hq hc

/-- For an even activation, the constant path `c` loses at most `L² c² / 4` against the path `0`:
the derivative of the recursion at the constant path `t` is `-ρ(t) / 2` with `0 ≤ ρ(t) ≤ L² t`,
because the derivative of an even function vanishes at `0`. -/
private theorem stepPathRecursion_zero_sub_le_const_of_even (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : f.Even) (hc : c ∈ Icc (0 : ℝ) 1) :
    stepPathRecursion f 1 1 (fun p => p) κ[0] - L ^ 2 / 4 * c ^ 2 ≤
      stepPathRecursion f 1 1 (fun p => p) κ[c] := by
  have hD₂ := abs_deriv_deriv_le_of_forall_recursion hL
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

/-- **The recursion at a path and at zero, for an even function:** the value `V(q)` is at least the
value at the path `0`, minus `L² / 4` times the second moment of the path. -/
theorem HasCurvatureBound.stepPathRecursion_zero_sub_le (hf : HasCurvatureBound f L)
    (heven : f.Even) (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) -
      L ^ 2 / 4 * ∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2 ≤ stepPathRecursion f 1 k ζ q := by
  have hm := h.integral_mem_Icc
  have h1 := hf.stepPathRecursion_const_sub_le h hq rfl
  rw [(h.isMonotonePath le_rfl).integral_sub_mean_sq rfl] at h1
  obtain ⟨g, hg, hlim⟩ := hf.exists_approximation
  have h2 := le_of_tendsto_of_tendsto'
    ((hlim _ _ _ (isStepPath_const le_rfl) (by simp)).sub_const _)
    (hlim _ _ _ (isStepPath_const hm.1) (by simpa using hm.2.trans hq)) fun n =>
      have ⟨h1, h2, ⟨_, h3⟩, h4, h5⟩ := hg n
      stepPathRecursion_zero_sub_le_const_of_even h2 h3 h4 h5 (h1 heven) ⟨hm.1, hm.2.trans hq⟩
  simp only [ite_self, stepPathRecursion_zero_path] at h2
  linarith

/-! ### Constant minimizers -/

/-- **The variational functional at a path and at its mean:** `α V(q) + S(q)` exceeds the value at
the constant path with the same mean by at least `(1 - α L²) / 4` times the variance of `q`. -/
theorem HasCurvatureBound.const_add_variance_le (hf : HasCurvatureBound f L)
    (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have h1 := mul_le_mul_of_nonneg_left (hf.stepPathRecursion_const_sub_le h hq hc) hα
  have h2 := (h.isMonotonePath hq).isingEntropy_const_add_variance_le hc
  rw [← isingEntropy_stepPath_const] at h2
  generalize ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 = W at h1 h2 ⊢
  refine le_trans ?_ (add_le_add (EReal.coe_le_coe_iff.2 h1) h2)
  rw [add_comm (isingEntropy _), ← add_assoc, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) _

/-- The variational functional has a minimum over the constant paths `c ∈ [0, 1]`, if `f(G)` and
`exp f(G)` are integrable. -/
theorem exists_isMinOn_const_of_integrable (hf : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (α : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, IsMinOn (fun c : ℝ =>
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) (Icc 0 1) c := by
  have h : ContinuousOn (fun c : ℝ => stepPathRecursion f 1 1 (fun p => p) κ[c]) (Icc 0 1) := by
    refine Metric.continuousOn_iff.2 fun c hc ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_abs_stepPathRecursion_sub_lt_of_integrable (T := 1) hf
      (by simpa using hfi) (by simpa using hfe) hε
    refine ⟨δ, hδ, fun a ha hac => ?_⟩
    rw [Real.dist_eq] at hac ⊢
    refine h (isStepPath_const hc.1) (isStepPath_const ha.1) (by simpa using hc.2)
      (by simpa using ha.2) ?_
    rw [integral_congr_of_eqOn_Ico (g' := fun _ => |a - c|) (fun u hu => by
      rw [stepPath_const a hu.1, stepPath_const c hu.1]) (left_mem_Icc.2 zero_le_one)]
    simpa using hac
  exact LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc
    ((lowerSemicontinuous_isingEntropy_const.lowerSemicontinuousOn _).coe_real_add
      (h.const_mul α))

/-- **Replica symmetry from a bound of the curvature.** If `α L² ≤ 1`, then a constant path attains
the infimum in the variational formula of the Ising perceptron. -/
theorem HasCurvatureBound.exists_const_minimizer (hf : HasCurvatureBound f L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hm := hf.measurable
  have hi := hf.integrable
  have he := hf.integrable_exp
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const_of_integrable hm hi he α
  have h1 := perceptronParisiValue_le_stepPathRecursion_add_isingEntropy_of_integrable hm hi he hα
    (isStepPath_const hc.1) (by simpa using hc.2)
  refine ⟨c, hc, h1.antisymm ?_⟩
  rw [coe_perceptronParisiValue_of_integrable hm hi he hα]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_
  have hm' := h.integral_mem_Icc
  refine (hmin ⟨hm'.1, hm'.2.trans hq⟩).trans (le_trans (add_le_add_left
    (EReal.coe_le_coe_iff.2 ?_) _) (hf.const_add_variance_le hα h hq rfl))
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))

/-- **Growth of the variational functional.** The functional at a monotone path `q` exceeds the
variational value by at least `(1 - α L²) / 4` times the variance of `q`. -/
theorem HasCurvatureBound.coe_add_variance_le (hf : HasCurvatureBound f L) (hα : 0 ≤ α)
    {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    ((perceptronParisiValue f α + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (q u - ∫ v in (0 : ℝ)..1, q v) ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  refine hq.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath hf.measurable hf.integrable
    hf.integrable_exp (A := fun _ => perceptronParisiValue f α) (F := fun c => c) continuous_const
    continuous_id fun k ζ p hp hp1 => ?_
  have hm := hp.integral_mem_Icc
  refine le_trans ?_ (hf.const_add_variance_le hα hp hp1 rfl)
  rw [EReal.coe_add, EReal.coe_add, add_right_comm]
  exact add_le_add_left (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy_of_integrable
    hf.measurable hf.integrable hf.integrable_exp hα (isStepPath_const hm.1)
      (by simpa using hm.2.trans hp1)) _

/-- **The value at a monotone path and at its mean:** `V(q) ≥ V(c) - L² / 4 · Var q`. -/
theorem HasCurvatureBound.monotonePathRecursion_const_sub_le (hf : HasCurvatureBound f L)
    {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) (hc : c = ∫ u in (0 : ℝ)..1, q u) :
    monotonePathRecursion f 1 (fun _ => c) - L ^ 2 / 4 * ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 ≤
      monotonePathRecursion f 1 q := by
  subst hc
  have hi : Integrable (fun y => f (√1 * y)) (gaussianReal 0 1) := by simpa using hf.integrable
  have he : Integrable (fun y => Real.exp (f (√1 * y))) (gaussianReal 0 1) := by
    simpa using hf.integrable_exp
  obtain ⟨ξ, p, -, hp, -, hlim, -⟩ := hq.exists_seq_isStepPath
  have hpm := fun n => (hp n).1.isMonotonePath (hp n).2.1
  have ha := hq.tendsto_integral hpm hlim
  have hac := (ha.sub_const (∫ v in (0 : ℝ)..1, q v)).abs
  rw [sub_self, abs_zero] at hac
  have hκ (x y : ℝ) : ∫ u in (0 : ℝ)..1,
      |stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else x) u - y| = |x - y| := by
    rw [intervalIntegral.integral_congr (g := fun _ => |x - y|) fun u hu => ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hu
      simp only [stepPath_const x hu.1]
  refine le_of_tendsto_of_tendsto'
    ((tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf.measurable hi he
      (.const hq.integral_mem_Icc)
      (fun n => isStepPath_const (hpm n).integral_mem_Icc.1)
      (fun n => by simpa using (hpm n).integral_mem_Icc.2) (by simpa only [hκ] using hac)).sub
        ((hq.tendsto_integral_sq_sub hpm ha hlim).const_mul (L ^ 2 / 4)))
    (tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf.measurable hi he hq
      (fun n => (hp n).1) (fun n => (hp n).2.1) hlim) fun n => ?_
  exact hf.stepPathRecursion_const_sub_le (hp n).1 (hp n).2.1 rfl

/-- **All minimizers are constant if `α L² ≤ 1`:** a monotone path that attains the infimum in the
variational formula is almost everywhere equal to its mean. For `α L² = 1` this follows from the
strict inequality for the entropy, `S(q) > S(c) + ¼ Var q`. -/
theorem HasCurvatureBound.ae_eq_const (hf : HasCurvatureBound f L) (hα : 0 ≤ α)
    (hαL : α * L ^ 2 ≤ 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q =
      perceptronParisiValue f α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = ∫ v in (0 : ℝ)..1, q v := by
  by_contra hne
  have h1 := hq.isingEntropy_const_add_variance_lt rfl hne
  have h2 := mul_le_mul_of_nonneg_left (hf.monotonePathRecursion_const_sub_le hq rfl) hα
  have h3 := hf.coe_add_variance_le hα (IsMonotonePath.const hq.integral_mem_Icc)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h3
  have h4 : 0 ≤ ∫ u in (0 : ℝ)..1, (q u - ∫ v in (0 : ℝ)..1, q v) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  refine (h3.trans_lt ?_).ne hqP.symm
  refine lt_of_le_of_lt ?_ (EReal.add_lt_add_left_coe h1 _)
  rw [add_comm (isingEntropy _), ← add_assoc, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (by
    linarith [mul_le_mul_of_nonneg_right hαL h4])) _

/-! ### Even activations -/

/-- **Growth of the variational functional for an even activation, at step paths.** Let `c` be the
mean of the path `q`. The functional at `q` exceeds the annealed value `α log 𝔼 exp f(G)` by at
least `(1 - α L²) / 4 · ∫ q² + (𝔼 log cosh (√c G) - (c / 2 - c² / 4))`. The last term is positive
for `c > 0`. This holds for every `α ≥ 0`. -/
theorem HasCurvatureBound.mul_log_add_integral_sq_add_le_stepPath (hf : HasCurvatureBound f L)
    (heven : f.Even) (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) +
      (∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 - (c / 2 - c ^ 2 / 4)) +
        (1 - α * L ^ 2) / 4 * ∫ u in (0 : ℝ)..1, stepPath k ζ q u ^ 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  refine le_trans ?_ (add_le_add_right
    ((h.isMonotonePath hq).integral_sq_div_four_add_le_isingEntropy hc) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left (hf.stepPathRecursion_zero_sub_le heven h hq) hα]

/-- **Growth of the variational functional for an even activation, at monotone paths.** The
functional at a path `q` with the mean `c` exceeds the annealed value by at least
`(1 - α L²) / 4 · ∫ q² + (𝔼 log cosh (√c G) - (c / 2 - c² / 4))`. -/
theorem HasCurvatureBound.mul_log_add_integral_sq_add_le (hf : HasCurvatureBound f L)
    (heven : f.Even) (hα : 0 ≤ α) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) :
    ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) +
      (∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 - (c / 2 - c ^ 2 / 4)) +
        (1 - α * L ^ 2) / 4 * ∫ u in (0 : ℝ)..1, q u ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  subst hc
  simpa only [sub_zero] using hq.coe_add_mul_integral_sq_sub_le_of_forall_isStepPath
    hf.measurable hf.integrable hf.integrable_exp
      (A := fun c => α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) +
        (∫ x, Real.log (Real.cosh (√c * x)) ∂gaussianReal 0 1 - (c / 2 - c ^ 2 / 4)))
      (F := fun _ => 0) (continuous_const.add (continuous_integral_log_cosh_sqrt.sub (by fun_prop)))
      continuous_const fun k ζ p hp hp1 => by
        simpa only [sub_zero] using
          hf.mul_log_add_integral_sq_add_le_stepPath heven hα hp hp1 rfl

/-- **Even activations:** if `f` is even and `α L² ≤ 1`, then the constant path `0` attains the
infimum, and the variational value is the annealed value `α log 𝔼 exp f(G)`. -/
theorem HasCurvatureBound.perceptronParisiValue_eq (hf : HasCurvatureBound f L) (heven : f.Even)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  refine le_antisymm (perceptronParisiValue_mem_Icc_of_integrable hf.measurable hf.integrable
    hf.integrable_exp hα).2 ?_
  rw [← EReal.coe_le_coe_iff, coe_perceptronParisiValue_of_integrable hf.measurable hf.integrable
    hf.integrable_exp hα]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 =>
    (EReal.coe_le_coe_iff.2 ?_).trans
      (hf.mul_log_add_integral_sq_add_le_stepPath heven hα hq hq1 rfl)
  rw [add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sub_nonneg.2
    (half_sub_sq_div_four_le_integral_log_cosh_sqrt hq.integral_mem_Icc.1)) <|
      mul_nonneg (by linarith)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))

/-- **Uniqueness for even activations:** if `f` is even and `α L² ≤ 1`, then the constant path `0`
is the only minimizer of the variational formula, up to null sets. For `α L² = 1` the entropy alone
separates the other paths. -/
theorem HasCurvatureBound.ae_eq_zero (hf : HasCurvatureBound f L) (heven : f.Even)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q =
      perceptronParisiValue f α) : ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  have h := hf.mul_log_add_integral_sq_add_le heven hα hq rfl
  rw [hqP, hf.perceptronParisiValue_eq heven hα hαL, EReal.coe_le_coe_iff] at h
  have h0 : 0 ≤ (1 - α * L ^ 2) / 4 * ∫ u in (0 : ℝ)..1, q u ^ 2 := mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
  -- the mean of the path is `0`
  have h1 : ∫ u in (0 : ℝ)..1, q u ≤ 0 := by
    by_contra! hc
    linarith [half_sub_sq_div_four_lt_integral_log_cosh_sqrt hc]
  refine ae_eq_of_integral_sq_sub_nonpos hq (le_trans ?_ h1)
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hq.intervalIntegrable_sq_sub 0)
    hq.intervalIntegrable fun u hu => ?_
  rw [sub_zero]
  exact pow_le_of_le_one (hq.mem_Icc u hu).1 (hq.mem_Icc u hu).2 two_ne_zero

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
  exact (HasCurvatureBound.of_abs_deriv_le h1 h2 h3 fun r ζ δ hζ _ =>
    h5 r ζ δ hζ).exists_const_minimizer hα (by rwa [← pow_mul])

/-- **All minimizers are constant for a bounded unit:** let `X` have values in `[A, B]`, and let
`α (β (B - A) / 2)⁴ ≤ 1`. A monotone path that attains the infimum in the variational formula for
the activation `x ↦ log 𝔼 exp ((β x + b) X)` is almost everywhere equal to its mean. -/
theorem IsMonotonePath.ae_eq_const_cgf_mul_add (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc A B) (hα : 0 ≤ α) (hαβ : α * (β * (B - A) / 2) ^ 4 ≤ 1) {q : ℝ → ℝ}
    (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion (fun x => cgf X μ (β * x + b)) 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue (fun x => cgf X μ (β * x + b)) α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = ∫ v in (0 : ℝ)..1, q v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curvature_cgf_mul_add hX hb β b
  exact (HasCurvatureBound.of_abs_deriv_le h1 h2 h3 fun r ζ δ hζ _ => h5 r ζ δ hζ).ae_eq_const hα
    (by rwa [← pow_mul]) hq hqP

end BoundedUnit

/-! ### The activation `log cosh (β x + b)` -/

/-- The function `log cosh` is the cumulant generating function of a random sign, which has values
in `[-1, 1]`. -/
private theorem log_cosh_mul_add_eq_cgf (β b : ℝ) :
    (fun x => Real.log (Real.cosh (β * x + b))) =
      fun x => cgf id TauCeti.Probability.rademacherMeasure (β * x + b) :=
  funext fun _ => (TauCeti.Probability.cgf_id_rademacherMeasure _).symm

/-- **Replica symmetry for `log cosh (β x + b)`:** if `α β⁴ ≤ 1`, then a constant path attains the
infimum in the variational formula of the Ising perceptron. -/
theorem exists_const_minimizer_log_cosh_add (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) (b : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x + b))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x + b))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  rw [log_cosh_mul_add_eq_cgf]
  exact exists_const_minimizer_cgf_mul_add (A := -1) (B := 1) aemeasurable_id
    TauCeti.Probability.ae_mem_Icc_rademacherMeasure hα (by norm_num; exact hαβ) b

/-- **The annealed value for `log cosh (β x)`:** if `α β⁴ ≤ 1`, then the variational value of the
Ising perceptron is `α β² / 2`. -/
theorem perceptronParisiValue_log_cosh (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α = α * (β ^ 2 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := curvature_cgf_mul_add (A := -1) (B := 1)
    (μ := TauCeti.Probability.rademacherMeasure) aemeasurable_id
      TauCeti.Probability.ae_mem_Icc_rademacherMeasure β 0
  rw [← log_cosh_mul_add_eq_cgf] at h1 h2 h3 h4 h5
  simp only [add_zero] at h1 h2 h3 h4 h5
  rw [(HasCurvatureBound.of_abs_deriv_le h1 h2 h3 fun r ζ δ hζ _ =>
    h5 r ζ δ hζ).perceptronParisiValue_eq (fun x => by rw [mul_neg, Real.cosh_neg]) hα
      (by rw [← pow_mul]; norm_num; exact hαβ)]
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

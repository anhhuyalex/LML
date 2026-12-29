/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Topology.Order.FirstTie
import LeanMachineLearning.ForMathlib.Topology.Semicontinuity.ERealAdd
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathSecondVariation
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder

/-!
# The first density at which a constant path ties with the zero path

Let `f` be an even activation and let `F x = log 𝔼 exp f(x + ξ)`. The constant path `0` satisfies
the replica-symmetric equations of the Ising perceptron at every density `α`, and its
Almeida–Thouless number is `α F''(0)²`. This file considers a density `α₀` with `α₀ F''(0)² < 1` at
which the variational value is smaller than the value of the constant path `0`. At some positive
density `α ≤ α₀` the path `0` is the best constant path, and no constant path is a minimizer of the
variational formula.

If a constant path is better than `0` at `α₀`, then `α` is the first density at which a constant
path `c ≠ 0` has the same value as `0`. By the condition on `F''(0)`, constant paths near `0` are
not better than `0`, so such a first density exists. A constant path `c > 0` is not a minimizer for
an even activation, so the infimum is smaller than the common value of `0` and `c`.

## Main results

* `SpinGlasses.eventually_sub_le_stepPathRecursion_const_of_oscillation`: the second-order lower
  bound of the recursion at small constant paths, for even activations.
* `SpinGlasses.exists_density_const_zero_le_and_lt_const_of_even`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C D D₂ α₀ ε T : ℝ}

/-! ### The recursion at small constant paths -/

/-- For an even function the second moment of the derivative at the level `0` is zero. -/
private theorem stepPathDerivSecondMoment_zero_of_even (heven : ∀ x, f (-x) = f x) (T : ℝ) (k : ℕ)
    (ζ q : ℕ → ℝ) : stepPathDerivSecondMoment f T k ζ q 0 = 0 := by
  rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_zero]
  set U := parisiRecursion f (k + 1) ζ fun p => √(Function.update q (k + 1) T (p + 1) - q p)
  have h (x : ℝ) : U (-x) = U x := by
    have h1 := parisiRecursion_comp_neg f (k + 1) ζ
      (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) x
    rw [funext heven] at h1
    exact h1.symm
  have h2 := deriv_comp_neg (f := U) (x := 0)
  rw [funext h, neg_zero] at h2
  rw [show deriv U 0 = 0 by linarith]
  norm_num

/-- **A lower bound of the recursion at small constant paths,** for an even function with bounded
derivatives: the value at the constant path `s` is at least the value at the zero path minus
`s ^ 2 (F''(0) ^ 2 / 4 + ε)`, for `F x = log 𝔼 exp f(x + √T ξ)`. -/
theorem eventually_sub_le_stepPathRecursion_const (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f)))
    (heven : ∀ x, f (-x) = f x) (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s → s ≤ T →
      stepPathRecursion f T 1 (fun p => p) κ[0] -
          s ^ 2 * (deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √T * y))
            ∂gaussianReal 0 1)) 0 ^ 2 / 4 + ε) ≤
        stepPathRecursion f T 1 (fun p => p) κ[s] := by
  have hc : Continuous fun s : ℝ => (κ[s] : ℕ → ℝ) :=
    continuous_pi fun p => by split_ifs <;> fun_prop
  have h1 := (hc.tendsto 0).eventually (eventually_nhdsWithin_iff.1
    ((stepPathDerivSecondMoment_succ_sub_isLittleO hf hD hf' hD₂ hf'' T
      (k := 1) (p := 0) zero_lt_one (fun p => p) (q₀ := κ[0]) (by simp)).def hε))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs hs0 hsT
  rw [stepPathSecondDerivSecondMoment_of_one_interval f T (isStepPath_const le_rfl) (by simp)] at h1
  set M := deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √T * y)) ∂gaussianReal 0 1)) 0 ^ 2
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hsT
  have hder := fun c (hc : c ∈ Icc 0 s) =>
    ((hasDerivWithinAt_stepPathRecursion_const hf hD hf' hD₂ hT (hsub hc)).mono hsub).add
      (((hasDerivWithinAt_id c _).pow 2).const_mul ((M + ε) / 4))
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
    (fun c hc => (hder c hc).continuousWithinAt)
    (fun c hc => (hder c (interior_subset hc)).mono interior_subset) (fun c hc => ?_)
    (left_mem_Icc.2 hs0) (right_mem_Icc.2 hs0) hs0
  · simp only [Pi.add_apply, Pi.pow_apply, id_eq] at h
    linarith [mul_nonneg (sq_nonneg s) hε.le]
  · have hc := interior_subset hc
    have hcs : c ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at hs ⊢
      rw [abs_of_nonneg hc.1]
      exact (hc.2.trans (le_abs_self s)).trans_lt hs
    have h2 := h1 c hcs (by simpa using hc.1)
    simp only [zero_add, one_ne_zero, ite_false, ite_true, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hc.1, stepPathDerivSecondMoment_zero_of_even heven] at h2
    have h3 := (abs_le.1 h2).2
    simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
    linarith

/-- **A lower bound of the recursion at small constant paths,** for an even activation of bounded
oscillation, which may be discontinuous. The upper bound is
`eventually_stepPathRecursion_const_le_of_oscillation`. -/
theorem eventually_sub_le_stepPathRecursion_const_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s →
      stepPathRecursion f 1 1 (fun p => p) κ[0] -
          s ^ 2 * (deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y))
            ∂gaussianReal 0 1)) 0 ^ 2 / 4 + ε) ≤
        stepPathRecursion f 1 1 (fun p => p) κ[s] := by
  have hO := isBigO_of_oscillation hC
  have hT : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨h3, h5, h6, D, D₂, hD, hD₂⟩ :=
    differentiable_and_bounds_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - 1 / 2)) (Real.sqrt_pos.2 (by norm_num)).ne'
  have h := eventually_sub_le_stepPathRecursion_const h3 hD h5 hD₂ h6 (fun x => by
    rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
    simp only [mul_neg, ← neg_add, heven]) (one_half_pos (α := ℝ)) hε
  -- the smoothing with the variance `1` in two steps
  have e (x : ℝ) := logMeanExp_logMeanExp_comp_gaussianReal hf (t := 1) (x := x) (a := √(1 / 2))
    (b := √(1 - 1 / 2)) (c := 1) (by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    (fun h => absurd h one_ne_zero) (integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x _)
  simp only [logMeanExp_one, one_mul] at e
  simp only [e] at h
  filter_upwards [h, eventually_lt_nhds (one_half_pos (α := ℝ))] with s hs hs1 h7
  rw [stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const h7) (by simpa using hs1.le) hT,
    stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const le_rfl) (T := 1 / 2) (by simp) hT]
  exact hs h7 hs1.le

/-! ### The first tie -/

/-- The value of the variational functional at the constant path `c`. -/
local notation "𝒫[" α ", " c "]" =>
  ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
    isingEntropy (stepPath 1 (fun p => p) κ[c])

/-- The value at the constant path `0` is the annealed value. -/
private theorem const_zero_eq (α : ℝ) : 𝒫[α, 0] =
    ((α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) : ℝ) : EReal) := by
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path]

/-- The entropy of the constant path `c` is at least `c² / 4`. -/
private theorem sq_div_four_le_isingEntropy_const {c : ℝ} (hc : 0 ≤ c) :
    ((c ^ 2 / 4 : ℝ) : EReal) ≤ isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  refine sq_integral_div_four_le_isingEntropy (isStepPath_const hc) ?_
  rw [integral_congr_of_eqOn_Ico (fun u hu => stepPath_const c hu.1) (left_mem_Icc.2 zero_le_one)]
  simp

/-- Constant paths near `1` are not better than `0`, uniformly for the densities in `[0, α₀]`. -/
private theorem exists_lt_one_forall_const_zero_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (α₀ : ℝ) :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Ioc T 1, ∀ α ∈ Icc 0 α₀, 𝒫[α, 0] ≤ 𝒫[α, c] := by
  set V := fun c : ℝ => stepPathRecursion f 1 1 (fun p => p) κ[c]
  have hanti {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : V 1 ≤ V c :=
    stepPathRecursion_le_of_forall_integral_le hf (isBigO_of_oscillation hC)
      (isStepPath_const hc.1) (isStepPath_const zero_le_one) (by simpa using hc.2) (by simp)
      fun s hs => by
        rw [integral_congr_of_eqOn_Ico (fun u hu => stepPath_const c hu.1) hs,
          integral_congr_of_eqOn_Ico (fun u hu => stepPath_const 1 hu.1) hs]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.2 hs.2)
  have h0 : 0 ≤ V 0 - V 1 := sub_nonneg.2 (hanti (by simp))
  have h := lowerSemicontinuous_isingEntropy_const 1 ((α₀ * (V 0 - V 1) : ℝ) : EReal)
    ((EReal.coe_lt_top _).trans_eq isingEntropy_const_one.symm)
  obtain ⟨T, hT, h⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' zero_lt_one).1
    (nhdsWithin_le_nhds (s := Iic 1) h)
  refine ⟨max T (1 / 2), ⟨by positivity, max_lt hT (by norm_num)⟩, fun c hc α hα => ?_⟩
  have h2 : ((α₀ * (V 0 - V 1) : ℝ) : EReal) ≤ isingEntropy (stepPath 1 (fun p => p) κ[c]) :=
    (h ⟨(le_max_left _ _).trans_lt hc.1, hc.2⟩).le
  have h3 := hanti (c := c) ⟨by linarith [hc.1, le_max_right T (1 / 2)], hc.2⟩
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero]
  refine le_trans ?_ (add_le_add_right h2 _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h4 := mul_le_mul_of_nonneg_left h3 hα.1
  have h5 := mul_le_mul_of_nonneg_right hα.2 h0
  simp only [V, ite_self] at h4 h5 ⊢
  linarith

/-- Constant paths near `0` are not better than `0`, uniformly for the densities in `[0, α₀]`, if
`α₀ F''(0)² < 1`. -/
private theorem eventually_const_zero_le (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα₀ : 0 < α₀)
    (hAT : α₀ * deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y)) ∂gaussianReal 0 1)) 0 ^ 2
      < 1) : ∀ᶠ c in 𝓝[≥] (0 : ℝ), ∀ α ∈ Icc 0 α₀, 𝒫[α, 0] ≤ 𝒫[α, c] := by
  set M := deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y)) ∂gaussianReal 0 1)) 0 ^ 2
  have hε : 0 < (1 - α₀ * M) / (4 * α₀) := by have := sub_pos.2 hAT; positivity
  filter_upwards [nhdsWithin_le_nhds
    (eventually_sub_le_stepPathRecursion_const_of_oscillation hf hC heven hε),
    self_mem_nhdsWithin] with c h1 hc α hα
  refine le_trans ?_ (add_le_add_right (sq_div_four_le_isingEntropy_const hc) _)
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero] at h1 ⊢
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h2 := mul_le_mul_of_nonneg_left (h1 hc) hα.1
  have h3 : α * (c ^ 2 * (M / 4 + (1 - α₀ * M) / (4 * α₀))) ≤ c ^ 2 / 4 := by
    rw [show M / 4 + (1 - α₀ * M) / (4 * α₀) = 1 / (4 * α₀) by field_simp; ring]
    calc _ ≤ α₀ * (c ^ 2 * (1 / (4 * α₀))) := mul_le_mul_of_nonneg_right hα.2 (by positivity)
      _ = _ := by field_simp
  linarith

/-- **The zero path can be the best constant path without a constant minimizer.** Let `f` be even
and measurable with `|f x - f y| ≤ C (1 + |x - y|)`, and let `F x = log 𝔼 exp f(x + ξ)`. At the
density `α₀ > 0` let `α₀ F''(0)² < 1`, and let the variational value be smaller than the value
`α₀ log 𝔼 exp f(ξ)` of the constant path `0`. Then there is a density `α ∈ (0, α₀]` at which `0` is
the best constant path, and no constant path is a minimizer of the variational formula. The number
`α F''(0)²` is the Almeida–Thouless number of the solution `(q, r) = (0, 0)` at the density `α`. It
is at most `α₀ F''(0)²`. -/
theorem exists_density_const_zero_le_and_lt_const_of_even (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (heven : ∀ x, f (-x) = f x) (hα₀ : 0 < α₀)
    (hAT : α₀ * deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y)) ∂gaussianReal 0 1)) 0 ^ 2
      < 1)
    (hlt : perceptronParisiValue f α₀ < α₀ * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1)) :
    ∃ α ∈ Ioc 0 α₀, ∀ c ∈ Icc (0 : ℝ) 1, 𝒫[α, 0] ≤ 𝒫[α, c] ∧
      (perceptronParisiValue f α : EReal) < 𝒫[α, c] := by
  -- it is enough that the variational value is smaller than the value at `0`
  suffices h : ∃ α ∈ Ioc 0 α₀, (∀ c ∈ Icc (0 : ℝ) 1, 𝒫[α, 0] ≤ 𝒫[α, c]) ∧
      (perceptronParisiValue f α : EReal) < 𝒫[α, 0] by
    obtain ⟨α, hα, h1, h2⟩ := h
    exact ⟨α, hα, fun c hc => ⟨h1 c hc, h2.trans_le (h1 c hc)⟩⟩
  by_cases hall : ∀ c ∈ Icc (0 : ℝ) 1, 𝒫[α₀, 0] ≤ 𝒫[α₀, c]
  · exact ⟨α₀, ⟨hα₀, le_rfl⟩, hall, by rw [const_zero_eq]; exact EReal.coe_lt_coe_iff.2 hlt⟩
  obtain ⟨T, hT, hT1⟩ := exists_lt_one_forall_const_zero_le hf hC α₀
  have hlsc : LowerSemicontinuousOn (Function.uncurry fun α c => 𝒫[α, c]) (Icc 0 α₀ ×ˢ Icc 0 T) :=
    (lowerSemicontinuous_isingEntropy_const.comp continuous_snd).lowerSemicontinuousOn _
      |>.coe_real_add (continuousOn_fst.mul ((continuousOn_stepPathRecursion_const hf hC hT.2).comp
        continuousOn_snd mapsTo_snd_prod))
  have hcont : ∀ c ∈ Icc 0 T, ContinuousOn (fun α => 𝒫[α, c]) (Icc 0 α₀) := fun _ _ =>
    (continuous_mul_const _).continuousOn.coe_real_add_const _
  have hzero : ∀ c ∈ Icc 0 T, 𝒫[0, 0] ≤ 𝒫[0, c] := by
    intro c hc
    simp only [zero_mul, EReal.coe_zero, zero_add, ite_self, stepPath_const_zero, isingEntropy_zero]
    exact isingEntropy_nonneg _
  have hbetter : ∃ c ∈ Icc 0 T, 𝒫[α₀, c] < 𝒫[α₀, 0] := by
    push Not at hall
    obtain ⟨c, hc, h⟩ := hall
    exact ⟨c, ⟨hc.1, not_lt.1 fun h1 => (hT1 c ⟨h1, hc.2⟩ α₀ (right_mem_Icc.2 hα₀.le)).not_gt h⟩, h⟩
  obtain ⟨α, hα, hmin, c, hc, hc0, htie⟩ := isCompact_Icc.exists_first_tie
    (left_mem_Icc.2 hT.1.le) hα₀.le hlsc hcont hzero hbetter
      ((eventually_const_zero_le hf hC heven hα₀ hAT).filter_mono
        (nhdsWithin_mono _ Icc_subset_Ici_self))
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans hT.2.le⟩
  have hα0 : 0 < α := hα.1.lt_of_ne fun h => by
    have h1 := sq_div_four_le_isingEntropy_const hc.1
    simp only [← h, zero_mul, EReal.coe_zero, zero_add, ite_self, stepPath_const_zero,
      isingEntropy_zero] at htie
    rw [htie, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    have : 0 < c ^ 2 := by positivity
    linarith
  refine ⟨α, ⟨hα0, hα.2⟩, fun y hy => ?_, ?_⟩
  · rcases le_or_gt y T with h | h
    · exact hmin y ⟨hy.1, h⟩
    · exact hT1 y ⟨h, hy.2⟩ α hα
  · exact (perceptronParisiValue_lt_const_of_even hf hC heven hα.1 hc01
      fun h => absurd h hc0).trans_eq htie

end SpinGlasses

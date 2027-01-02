/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SupportMinimum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.TruncatedLogConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailOverlapDerivative
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintSmallDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricEquation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMomentLower
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Topology.Semicontinuity.ERealAdd
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit

/-!
# The number of solutions of the half-space constraints on the discrete cube

Let `x a`, `a < M`, be independent standard Gaussian patterns in `ℝ^N`, with `M / N → α`. This file
proves Gardner's formula for the number of the configurations `σ ∈ {-1, 1}^N` with
`N^(-1/2) ∑ i, σ i x a i ≥ τ` for all `a`, if `2 · 10⁹ (1 + τ²) α ≤ 1`.

The variational formula gives the free energies for the concave penalties `-n (τ - x)₊`. Their
minimizers are constant paths, with a growth constant that does not depend on `n`. For `n → ∞` the
functionals converge, uniformly on compact sets of constants, to the functional of the half-space.
Hence the values and the minimizers converge.

## Main results

* `SpinGlasses.exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub`: the limit is the
  minimum over the constant paths, and the minimizer is unique.
* `SpinGlasses.exists_fixed_point_tendsto_integral_abs_log_max_ncard_halfspace_sub`: the explicit
  formula with the two fixed-point equations, in mean, with and without truncation, and in
  probability.
* `SpinGlasses.existsUnique_halfspace_fixed_point`: the two equations have exactly one solution.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Section 9.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {α τ c r : ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- The mean logarithm of the conditional probability of the half-space. -/
local macro "𝓛[" τ:term ", " c:term "]" : term =>
  `(∫ z, Real.log ((gaussianReal 0 1).real (Ici (($τ - √$c * z) / √(1 - $c)))) ∂gaussianReal 0 1)

/-- The functional of the half-space at the constant path `c`. -/
local macro "Φ[" τ:term ", " α:term ", " c:term "]" : term =>
  `($α * 𝓛[$τ, $c] + (isingEntropy (stepPath 1 (fun p => p) κ[$c])).toReal)

/-! ### Concave penalties -/

/-- The penalty `-A (τ - x)₊` is nonpositive, zero on `[τ, ∞)`, concave and of bounded
oscillation. -/
theorem neg_mul_max_sub_zero_properties {A : ℝ} (hA : 0 ≤ A) (τ : ℝ) :
    (∀ x, -(A * max (τ - x) 0) ≤ 0) ∧ (∀ x, τ ≤ x → -(A * max (τ - x) 0) = 0) ∧
      ConcaveOn ℝ univ (fun x => -(A * max (τ - x) 0)) ∧
      ∀ x y, |-(A * max (τ - x) 0) - -(A * max (τ - y) 0)| ≤ A * (1 + |x - y|) := by
  refine ⟨fun x => neg_nonpos.2 (by positivity), fun x hx => by
    rw [max_eq_right (sub_nonpos.2 hx), mul_zero, neg_zero], ?_, fun x y => ?_⟩
  · have h : ConvexOn ℝ univ fun x : ℝ => max (τ - x) 0 :=
      ((convexOn_const τ convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ)
    exact (h.smul hA).neg
  · have h : LipschitzWith ⟨A, hA⟩ fun x => -(A * max (τ - x) 0) := .of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, ← mul_sub]
      rw [abs_mul, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq
        (by rw [sub_sub_sub_cancel_left])) hA
    exact h.abs_sub_le_mul_one_add_abs_sub x y

/-- **The recursion at constant paths for steep penalties** converges to the mean logarithm of the
conditional probability of the half-space, uniformly in the constant `c ∈ [0, T]` for `T < 1`. -/
theorem eventually_stepPathRecursion_const_sub_mem_Icc (τ : ℝ) {T ε : ℝ} (hT : T < 1)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Icc 0 T,
      stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[c] - 𝓛[τ, c] ∈
        Icc 0 ε := by
  obtain ⟨δ, hδ, H⟩ := exists_integral_log_integral_exp_sub_log_gaussianTail_le
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2) τ (Real.sqrt_pos.2 (sub_pos.2 hT)) hε
  have h1 : Tendsto (fun n : ℕ => Real.exp (-(n * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  filter_upwards [h1.eventually_le_const hδ] with n hn c hc
  have hp := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  have h := H (u := fun x => -(n * max (τ - x) 0)) (by fun_prop) hp.1 hp.2.1 (fun x hx => ?_)
    (Y := fun z => √c * z) (by fun_prop) (.of_forall fun z => ?_) (c := √(1 - c))
    (Real.sqrt_le_sqrt (by linarith [hc.2]))
  · rw [stepPathRecursion_of_one_interval _ _ (isStepPath_const hc.1)]
    exact h.2.2
  · refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hn
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) n.cast_nonneg
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
    exact mul_le_of_le_one_left (abs_nonneg z) (Real.sqrt_le_one.2 (hc.2.trans hT.le))

/-- The weights `exp (-n (τ - x)₊)` converge pointwise to the indicator function of the
half-line. -/
theorem tendsto_exp_neg_mul_max_sub (τ x : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n * max (τ - x) 0))) atTop
      (𝓝 ((Ici τ).indicator 1 x)) := by
  by_cases hx : x ∈ Ici τ
  · simp only [indicator_of_mem hx, max_eq_right (sub_nonpos.2 (mem_Ici.1 hx)), mul_zero,
      neg_zero, Real.exp_zero, Pi.one_apply, tendsto_const_nhds]
  · rw [indicator_of_notMem hx]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (lt_max_of_lt_left (sub_pos.2 (not_le.1 hx))))

/-- The functional at constant paths attains its minimum on `[0, 1 / 4]`. -/
private theorem exists_isMinOn_const_halfspace (α τ : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), IsMinOn (fun c => Φ[τ, α, c]) (Icc 0 (1 / 4)) c := by
  have hV : ContinuousOn (fun c => 𝓛[τ, c]) (Icc 0 (1 / 4)) :=
    ContinuousOn.integral_log_gaussianTail_overlap (ρ := fun _ => 1) continuousOn_const
      continuousOn_id continuousOn_const fun x hx => hx.2.trans_lt (by norm_num)
  have hS {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 4)) := (coe_toReal_isingEntropy_const
    ⟨hc.1, hc.2.trans_lt (by norm_num)⟩).symm
  exact LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc
    ((hV.const_mul α).lowerSemicontinuousOn.add
      ((lowerSemicontinuous_isingEntropy_const.lowerSemicontinuousOn _).ereal_toReal
        (fun _ hc => (hS hc).trans_ne (EReal.coe_ne_top _))
        fun _ hc => (hS hc).trans_ne (EReal.coe_ne_bot _)))

/-- The growth of the functional of a penalty at constant paths, as an inequality in `ℝ`. -/
private theorem exists_const_forall_add_sq_sub_le_penalty (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) (n : ℕ) :
    ∃ m ∈ Icc (0 : ℝ) (1 / 4), perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α =
        α * stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[m] +
          (isingEntropy (stepPath 1 (fun p => p) κ[m])).toReal ∧
      ∀ c ∈ Ico (0 : ℝ) 1, perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α +
        (c - m) ^ 2 / 1000 ≤
          α * stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[c] +
          (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  obtain ⟨m, hm, he, H⟩ := exists_const_forall_add_integral_sq_sub_le_of_concaveOn
      h4 h1 h2 h3 hα hατ
  refine ⟨m, hm, ?_, fun c hc => ?_⟩
  · rw [← coe_toReal_isingEntropy_const ⟨hm.1, hm.2.trans_lt (by norm_num)⟩, ← EReal.coe_add] at he
    exact EReal.coe_injective he
  · have hp := isStepPath_const hc.1
    have h := H _ (hp.isMonotonePath (T := 1) (by simpa using hc.2.le))
    rw [monotonePathRecursion_stepPath (by fun_prop) (isBigO_of_oscillation h4) hp
      (by simpa using hc.2.le), ← coe_toReal_isingEntropy_const hc, ← EReal.coe_add,
      integral_congr_of_eqOn_Ico (g' := fun _ => (c - m) ^ 2) (fun u hu => by
        rw [stepPath_const c hu.1]) (left_mem_Icc.2 zero_le_one)] at h
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using EReal.coe_le_coe_iff.1 h

/-- The functionals of the penalties at a constant path converge to that of the half-space. -/
private theorem tendsto_penalty_functional (α τ : ℝ) {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => α * stepPathRecursion
      (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[d] +
        (isingEntropy (stepPath 1 (fun p => p) κ[d])).toReal) atTop (𝓝 Φ[τ, α, d]) := by
  refine Tendsto.add_const _ (Tendsto.const_mul α
    (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩))
  · filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ hd.2 one_pos] with n hn
    exact ha.trans_le (sub_nonneg.1 (hn d ⟨hd.1, le_rfl⟩).1)
  · filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ hd.2
      (half_pos (sub_pos.2 ha))] with n hn
    linarith [(hn d ⟨hd.1, le_rfl⟩).2]

/-- The functional of the half-space at constant paths is convex on `[0, 1 / 4]`. -/
private theorem convexOn_const_halfspace (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ConvexOn ℝ (Icc 0 (1 / 4)) fun c => Φ[τ, α, c] := by
  have hp (n : ℕ) := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  exact ConvexOn.of_tendsto (l := atTop) (convex_Icc _ _)
    (fun n => convexOn_const_of_concaveOn (hp n).2.2.2 (hp n).1 (hp n).2.1 (hp n).2.2.1 hα hατ)
    fun d hd => tendsto_penalty_functional α τ ⟨hd.1, hd.2.trans_lt (by norm_num)⟩

/-- **The variational values of the penalties** converge to the minimum over the constant paths,
and the functional of the hard constraint has quadratic growth. -/
private theorem exists_const_tendsto_perceptronParisiValue_penalty (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ m ∈ Icc (0 : ℝ) (1 / 4), Tendsto (fun n : ℕ => perceptronParisiValue
        (fun x => -(n * max (τ - x) 0)) α) atTop (𝓝 Φ[τ, α, m]) ∧
      ∀ c ∈ Ico (0 : ℝ) 1, Φ[τ, α, m] + (c - m) ^ 2 / 1000 ≤ Φ[τ, α, c] := by
  choose m hm he H using fun n => exists_const_forall_add_sq_sub_le_penalty hα hατ n
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const_halfspace α τ
  have hc1 : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  have hV (d : ℝ) (hd : d ∈ Ico (0 : ℝ) 1) := tendsto_penalty_functional α τ hd
  have hlow : ∀ᶠ n : ℕ in atTop,
      Φ[τ, α, c] ≤ perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α := by
    filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ (T := 1 / 4) (by norm_num)
      one_pos] with n hn
    refine (hmin (hm n)).trans (le_of_le_of_eq (add_le_add ?_ le_rfl) (he n).symm)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.1 (hn _ (hm n)).1) hα
  have hP : Tendsto (fun n : ℕ => perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α) atTop
      (𝓝 Φ[τ, α, c]) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV c hc1) hlow
      (.of_forall fun n => (le_add_of_nonneg_right (by positivity)).trans (H n c hc1))
  have hmc : Tendsto m atTop (𝓝 c) := by
    have h0 := (((hV c hc1).sub hP).const_mul 1000).sqrt
    rw [sub_self, mul_zero, Real.sqrt_zero] at h0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) h0)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact Real.abs_le_sqrt (by linarith [H n c hc1])
  refine ⟨c, hc, hP, fun d hd => le_of_tendsto_of_tendsto'
    (hP.add (((hmc.const_sub d).pow 2).div_const 1000)) (hV d hd) fun n => H n d hd⟩

/-- **The number of solutions of the half-space constraints on the discrete cube (Gardner's
formula).** Let `2 · 10⁹ (1 + τ²) α ≤ 1`. There is a constant `c ∈ [0, 1 / 4]`, which is the unique
minimizer of the functional

`Φ(d) = α 𝔼 log ℙ(ξ ≥ (τ - √d z) / √(1 - d)) + S(d)` on `[0, 1)`,

where `S(d)` is the entropy of the constant path `d`, with quadratic growth. For every sequence with
`M N / N → α`, the logarithm of the fraction of the configurations `σ ∈ {-1, 1}^N` that satisfy the
`M N` constraints `N^(-1/2) ∑ i, σ i x a i ≥ τ`, truncated at `-N / 112` and divided by `N`,
converges to `Φ(c)` in mean. The limit is above the level of the truncation, and it is the
variational value of the half-line. -/
theorem exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4),
      (∀ d ∈ Ico (0 : ℝ) 1, Φ[τ, α, c] + (d - c) ^ 2 / 1000 ≤ Φ[τ, α, d]) ∧
      -(1 / 112) < Φ[τ, α, c] ∧
      perceptronWeightParisiValue ((Ici τ).indicator 1) α = (Φ[τ, α, c] : ℝ) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
          (({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N)) - Φ[τ, α, c]|
            ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨c, hc, hP, H⟩ := exists_const_tendsto_perceptronParisiValue_penalty hα hατ
  have hp (n : ℕ) := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  have hατ' : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112 := by linarith [mul_nonneg hα (sq_nonneg τ)]
  have hexp (x : ℝ) : (Ici τ).indicator (1 : ℝ → ℝ) x ≤ 1 := indicator_le_self' (by simp) x
  have hV : perceptronWeightParisiValue ((Ici τ).indicator 1) α = (Φ[τ, α, c] : ℝ) := by
    refine tendsto_nhds_unique ((tendsto_perceptronWeightParisiValue (l := atTop)
      (w := fun (n : ℕ) x => Real.exp (-(n * max (τ - x) 0))) (fun n => by fun_prop)
      (fun n x => ?_) (fun n x => Real.exp_le_one_iff.2 ((hp n).1 x))
      (measurable_one.indicator measurableSet_Ici) le_rfl hexp
      (tendsto_exp_neg_mul_max_sub τ) hα).congr fun n => perceptronWeightParisiValue_exp
        (by fun_prop) (isBigO_of_oscillation (hp n).2.2.2) hα)
      ((continuous_coe_real_ereal.tendsto _).comp hP)
    by_cases hx : x ∈ Ici τ
    · simp only [indicator_of_mem hx, (hp n).2.1 x hx, Real.exp_zero, Pi.one_apply, le_refl]
    · simp only [indicator_of_notMem hx, (Real.exp_pos _).le]
  refine ⟨c, hc, H, (neg_lt_neg hατ').trans_le (ge_of_tendsto' hP fun n =>
    neg_mul_le_perceptronParisiValue_of_nonpos (by fun_prop) (isBigO_of_oscillation (hp n).2.2.2)
      (hp n).1 (hp n).2.1 hα hατ'), hV, fun M hM => ?_⟩
  have h := tendsto_integral_abs_log_max_ncard_sub_toReal (C := Ici τ) measurableSet_Ici
    Subset.rfl hατ' hM
  rw [hV, EReal.toReal_coe] at h
  simpa only [mem_Ici] using h

/-! ### The fixed-point equations -/

/-- The inverse Mills ratio of the standard Gaussian law at `(τ - √c z) / √(1 - c)`. -/
local macro "𝓐[" τ:term ", " c:term ", " z:term "]" : term =>
  `(gaussianPDFReal 0 1 (($τ - √$c * $z) / √(1 - $c)) /
    (gaussianReal 0 1).real (Ici (($τ - √$c * $z) / √(1 - $c))))

/-- **Gardner's formula for the discrete cube, with its fixed-point equations.** Let
`2 · 10⁹ (1 + τ²) α ≤ 1`. There are `c ∈ [0, 1 / 4]` and `r ≥ 0` with

`c = 𝔼 tanh² (z √r)`, `r = α / (1 - c) · 𝔼 A((τ - √c z) / √(1 - c))²`,

where `A` is the inverse Mills ratio, such that for every sequence with `M N / N → α` the logarithm
of the fraction of the solutions, truncated at `-N / 112` and divided by `N`, converges in mean to

`ℓ = α 𝔼 log ℙ(ξ ≥ (τ - √c z) / √(1 - c)) + 𝔼 log cosh (√r z) - r (1 - c) / 2`.

The logarithm of the number of the solutions, with `log 0 = 0` and without truncation, divided by
`N`, converges in mean to `log 2 + ℓ`. Moreover, for every `ε > 0` the number of the
solutions is between `2 ^ N exp (N (ℓ - ε))` and `2 ^ N exp (N (ℓ + ε))` with a probability that
tends to one. -/
theorem exists_fixed_point_tendsto_integral_abs_log_max_ncard_halfspace_sub (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), ∃ r, 0 ≤ r ∧ c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      r = α * ((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c)) ∧
      ∃ ℓ, ℓ = α * 𝓛[τ, c] + ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 -
        r * (1 - c) / 2 ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
          (({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N)) - ℓ|
            ∂patternLaw[M N, N]) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
          ({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) - (Real.log 2 + ℓ)|
            ∂patternLaw[M N, N]) atTop (𝓝 0) ∧
        ∀ ε > 0, Tendsto (fun N : ℕ => patternLaw[M N, N].real {x |
          ({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N ∉
            Icc (Real.exp (N * (ℓ - ε))) (Real.exp (N * (ℓ + ε)))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, H, hℓ, hV, hlim⟩ :=
    exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub hα hατ
  have hc1 : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq hc1
  have hr0 := hc.1.trans hcr
  have hV' : HasDerivWithinAt (fun c => 𝓛[τ, c])
      (-((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c)) / 2) (Ici 0) c :=
    (hasDerivWithinAt_integral_log_gaussianTail_overlap τ hc.1 hc1.2).congr_deriv
      (by rw [neg_div, neg_div, div_div, mul_comm (2 : ℝ)])
  have hfix := eq_mul_of_forall_mul_add_isingEntropy_const_le hr0 (.inr hα) hr.symm
    (div_nonneg (integral_nonneg fun z => sq_nonneg _) (sub_nonneg.2 hc1.2.le)) hV' <|
    eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hc1.2)) fun d hd => by
      rw [← coe_toReal_isingEntropy_const hc1, ← coe_toReal_isingEntropy_const hd]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact (le_add_of_nonneg_right (by positivity)).trans (H d hd)
  have hS : (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal =
      ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 - r * (1 - c) / 2 := by
    rw [isingEntropy_const hr0 hr.symm, EReal.toReal_coe,
      isingFieldFunctional_of_one_interval (isStepPath_const hr0)]
    simp only [one_ne_zero, ite_false]
    ring
  rw [hS, ← add_sub_assoc] at hℓ hlim hV
  have hατ' : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112 := by linarith [mul_nonneg hα (sq_nonneg τ)]
  refine ⟨c, hc, r, hr0, hr.symm, hfix, _, rfl, fun M hM => ⟨hlim M hM, ?_, fun ε hε =>
    tendsto_measureReal_notMem_Icc_exp (κ := 1 / 112)
      ((eventually_gt_atTop 0).mono fun N hN => Nat.cast_pos.2 hN) hℓ hε (.of_forall fun N =>
        integrable_log_max_ncard_patternField_mem (C := Ici τ) (neg_nonpos.2 (by positivity))
          measurableSet_Ici _) (by simpa only [one_div_mul_eq_div] using hlim M hM)⟩⟩
  have h := tendsto_integral_abs_log_ncard_sub_toReal (C := Ici τ) measurableSet_Ici Subset.rfl
    hατ' hM
  rwa [hV, EReal.toReal_coe] at h

/-! ### Uniqueness of the solution of the fixed-point equations -/

/-- A priori bound: a solution of the two equations has `c ∈ [0, 1 / 4]` if `α` is small. -/
private theorem mem_Icc_of_halfspace_fixed_point (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hr : r = α * ((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c))) :
    0 ≤ r ∧ c ∈ Icc (0 : ℝ) (1 / 4) := by
  have hc0 : 0 ≤ c := hc ▸ integral_nonneg fun z => sq_nonneg _
  have hlow := one_div_le_one_sub_integral_tanh_sq_sqrt r
  rw [← hc] at hlow
  have hu : 0 < 1 - c := lt_of_lt_of_le (by positivity) hlow
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα (div_nonneg (integral_nonneg fun z => sq_nonneg _) hu.le)
  have hA : ∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1 ≤ (2 * τ ^ 2 + 2) / (1 - c) := by
    have hi := TauCeti.integrable_pow_gaussianReal 0 1 2
    refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      (((hi.const_mul (2 * c / (1 - c))).add (integrable_const (2 * τ ^ 2 / (1 - c) + 2))))
      (.of_forall fun z => ?_)).trans_eq ?_
    · refine (sq_gaussianPDFReal_div_measureReal_Ici_le _).trans ?_
      have h1 : max ((τ - √c * z) / √(1 - c)) 0 ^ 2 ≤ (τ - √c * z) ^ 2 / (1 - c) := by
        rw [← Real.sq_sqrt hu.le, ← div_pow, Real.sq_sqrt hu.le]
        refine sq_le_sq.2 ?_
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
      have h2 : (τ - √c * z) ^ 2 ≤ 2 * τ ^ 2 + 2 * c * z ^ 2 := by
        nlinarith [sq_nonneg (τ + √c * z), Real.sq_sqrt hc0]
      refine (add_le_add (h1.trans (div_le_div_of_nonneg_right h2 hu.le)) le_rfl).trans_eq ?_
      simp only [Pi.add_apply]
      ring
    · simp only [Pi.add_apply]
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
        integral_sq_gaussianReal_zero_one]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring
  have hru : r * (1 - c) ^ 2 ≤ α * (2 * τ ^ 2 + 2) := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).1 hA) hα
    rw [hr]
    refine le_of_eq_of_le ?_ h
    field_simp
  have hsmall : √r * (1 - c) ≤ 1 / 10000 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt hr0]
    linarith
  have hgap : 1 / 10 ≤ 1 - c := by
    have h := (div_le_iff₀ (by positivity)).1 hlow
    linarith
  have hr4 : r ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hgap 2) hr0
    have : 0 ≤ α * τ ^ 2 := by positivity
    linarith
  exact ⟨hr0, hc0, hc ▸ (integral_tanh_sq_sqrt_le hr0).trans hr4⟩

/-- A solution of the two equations minimizes the functional of the constant paths. -/
private theorem isMinOn_of_halfspace_fixed_point (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) (hr0 : 0 ≤ r) (hcI : c ∈ Icc (0 : ℝ) (1 / 4))
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hr : r = α * ((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c))) :
    IsMinOn (fun d => Φ[τ, α, d]) (Icc 0 (1 / 4)) c := by
  have hc1 : c < 1 := hcI.2.trans_lt (by norm_num)
  set F := isingFieldFunctional 1 (fun p => p) κ[r] with hF
  have hS : (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal = F + r * c / 2 := by
    rw [isingEntropy_const hr0 hc, EReal.toReal_coe]
  have hV : HasDerivWithinAt (fun c => 𝓛[τ, c])
      (-((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1)) / (2 * (1 - c))) (Icc 0 (1 / 4)) c :=
    (hasDerivWithinAt_integral_log_gaussianTail_overlap τ hcI.1 hc1).mono Icc_subset_Ici_self
  refine (convexOn_const_halfspace hα hατ).isMinOn_of_hasFDerivWithinAt_zero_of_le
    (g := fun v => α * 𝓛[τ, v] + (F + r * v / 2)) hcI ?_ (fun v hv => ?_) (by rw [hS])
  · have h := (hV.const_mul α).add
      ((((hasDerivWithinAt_id c _).const_mul r).div_const 2).const_add F)
    refine (h.congr_deriv (?_ : _ = (0 : ℝ))).hasFDerivWithinAt.congr_fderiv (by ext; simp)
    rw [mul_one, hr]
    generalize ∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1 = I
    have : 1 - c ≠ 0 := (sub_pos.2 hc1).ne'
    field_simp
    ring
  · have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
    obtain ⟨ρ, hvρ, hρ⟩ := exists_integral_tanh_sq_sqrt_eq hv1
    have h := isingFieldFunctional_const_add_sub_le (hv.1.trans hvρ) hρ.symm hr0 v
    rw [sub_self, mul_zero, zero_div, ← hF] at h
    rw [isingEntropy_const (hv.1.trans hvρ) hρ.symm, EReal.toReal_coe]
    linarith

/-- **The fixed-point equations of Gardner's formula for the discrete cube have exactly one
solution** if `2 · 10⁹ (1 + τ²) α ≤ 1`: there is exactly one pair `(c, r)` of real numbers with
`c = 𝔼 tanh² (z √r)` and `r = α / (1 - c) · 𝔼 A((τ - √c z) / √(1 - c))²`, where `A` is the inverse
Mills ratio. No bound on `c` or `r` is assumed. Talagrand (Vol. II, after (9.108)) remarks that "a
bit of extra work would show that these solutions are unique" and gives no proof. Here a solution
is a minimizer of the functional of the constant paths, which has only one. -/
theorem existsUnique_halfspace_fixed_point (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃! p : ℝ × ℝ, p.1 = ∫ z, Real.tanh (z * √p.2) ^ 2 ∂gaussianReal 0 1 ∧
      p.2 = α * ((∫ z, 𝓐[τ, p.1, z] ^ 2 ∂gaussianReal 0 1) / (1 - p.1)) := by
  obtain ⟨c, -, r, -, hc, hr, -⟩ :=
    exists_fixed_point_tendsto_integral_abs_log_max_ncard_halfspace_sub hα hατ
  obtain ⟨m, hmI, -, hm⟩ := exists_const_tendsto_perceptronParisiValue_penalty hα hατ
  have key (p : ℝ × ℝ) (hc : p.1 = ∫ z, Real.tanh (z * √p.2) ^ 2 ∂gaussianReal 0 1)
      (hr : p.2 = α * ((∫ z, 𝓐[τ, p.1, z] ^ 2 ∂gaussianReal 0 1) / (1 - p.1))) : p.1 = m := by
    obtain ⟨hr0, hcI⟩ := mem_Icc_of_halfspace_fixed_point hα hατ hc hr
    have hmin := isMinOn_of_halfspace_fixed_point hα hατ hr0 hcI hc hr
    have h1 := hm p.1 ⟨hcI.1, hcI.2.trans_lt (by norm_num)⟩
    have h2 : (p.1 - m) ^ 2 = 0 :=
      le_antisymm (by linarith [show Φ[τ, α, p.1] ≤ Φ[τ, α, m] from hmin hmI]) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  refine ⟨(c, r), ⟨hc, hr⟩, fun p hp => ?_⟩
  have h1 : p.1 = c := (key p hp.1 hp.2).trans (key (c, r) hc hr).symm
  refine Prod.ext h1 ?_
  rw [hp.2, h1, ← hr]

end SpinGlasses

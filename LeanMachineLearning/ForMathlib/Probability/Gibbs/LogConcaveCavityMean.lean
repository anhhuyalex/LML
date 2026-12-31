/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAssociation
import TauCeti.Probability.Distributions.Gaussian.Projection

import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Adding a concave nondecreasing constraint to a log-concave Gibbs measure

Let `U ≤ 0` be a concave function on a Euclidean space `E`, and let `u ≤ 0` be a concave
nondecreasing function on the line. The Gibbs measure `G` with density proportional to
`exp (U x + u (⟪a, x⟫ + s))` with respect to the standard Gaussian measure is obtained from the
Gibbs measure `G₀` of `U` by one more constraint. Since `u` is nondecreasing, the constraint raises
the mean of `S x = ⟪a, x⟫ + s`. Since the density is log-concave, `S` stays close to its mean. So
the amount by which `S` falls below a level `τ` has a fourth moment that is controlled by the mean
of `S` under `G₀`, uniformly in `u`.

## Main results

* `ProbabilityTheory.integral_violation_pow_four_tilted_stdGaussian_le`: the fourth moment.
* `ProbabilityTheory.norm_sq_integral_tilted_stdGaussian_le`: a bound for the mean vector of a
  Gibbs measure by its partition function.
* `ProbabilityTheory.integral_neg_tilted_le_neg_log`: the mean energy.
-/

public section

open MeasureTheory Module Set
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An affine functional is integrable for a log-concave Gibbs measure, and its integral is its
value at the mean vector. -/
private theorem integrable_and_integral_inner_add_tilted {U : E → ℝ} (hU : ConcaveOn ℝ univ U)
    (hUm : Measurable U) (hU0 : ∀ x, U x ≤ 0) (a : E) (s : ℝ) :
    Integrable (fun x => ⟪a, x⟫ + s) ((stdGaussian E).tilted U) ∧
      ∫ x, (⟪a, x⟫ + s) ∂(stdGaussian E).tilted U =
        ⟪a, ∫ x, x ∂(stdGaussian E).tilted U⟫ + s := by
  have : IsProbabilityMeasure ((stdGaussian E).tilted U) :=
    isProbabilityMeasure_tilted_of_ae_le hUm.aemeasurable (ae_of_all _ hU0)
  have hid : Integrable (fun x : E => x) ((stdGaussian E).tilted U) :=
    (integrable_norm_iff (by fun_prop)).1
      ((hU.memLp_and_variance_tilted_stdGaussian_le lipschitzWith_one_norm).1.integrable one_le_two)
  refine ⟨(hid.const_inner a).add (integrable_const s), ?_⟩
  rw [integral_add_const_of_isProbabilityMeasure _ _ _ (hid.const_inner a), integral_inner hid]

/-- Convexity of the fourth power for three summands. -/
private theorem add_add_pow_four_le (x y z : ℝ) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  have h1 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  linarith only [h2, sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (x ^ 2 - z ^ 2)]

/-- **The fourth moment of a violated constraint, uniformly in the constraint.** Let `U ≤ 0` be
concave on `E` and `u ≤ 0` concave and nondecreasing on the line. Under the Gibbs measure with
density proportional to `exp (U x + u (⟪a, x⟫ + s))` with respect to the standard Gaussian measure,
the amount by which `⟪a, x⟫ + s` falls below `τ` has a fourth moment of at most
`27 (τ₊ ^ 4 + p ^ 4 + 4096 ‖a‖ ^ 4)`, where `p` is the mean of `⟪a, x⟫ + s` for the Gibbs measure of
`U` alone. -/
theorem integral_violation_pow_four_tilted_stdGaussian_le {U : E → ℝ} (hU : ConcaveOn ℝ univ U)
    (hUm : Measurable U) (hU0 : ∀ x, U x ≤ 0) {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u)
    (hum : Monotone u) (hu0 : ∀ x, u x ≤ 0) (a : E) (s τ : ℝ) :
    Integrable (fun x => max (τ - (⟪a, x⟫ + s)) 0 ^ 4)
        ((stdGaussian E).tilted fun x => U x + u (⟪a, x⟫ + s)) ∧
      ∫ x, max (τ - (⟪a, x⟫ + s)) 0 ^ 4 ∂(stdGaussian E).tilted (fun x => U x + u (⟪a, x⟫ + s)) ≤
        27 * (max τ 0 ^ 4 + (⟪a, ∫ x, x ∂(stdGaussian E).tilted U⟫ + s) ^ 4 +
          4096 * ‖a‖ ^ 4) := by
  set S : E → ℝ := fun x => ⟪a, x⟫ + s with hS
  set V : E → ℝ := fun x => U x + u (S x) with hV
  have hSm : Measurable S := by fun_prop
  have hVm : Measurable V := hUm.add (hum.measurable.comp hSm)
  have hV0 (x : E) : V x ≤ 0 := add_nonpos (hU0 x) (hu0 _)
  have hVc : ConcaveOn ℝ univ V := by
    refine hU.add ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
    refine (hu.2 (mem_univ (S x)) (mem_univ (S y)) hα hβ hαβ).trans_eq (congrArg u ?_)
    simp only [hS, inner_add_right, inner_smul_right, smul_eq_mul]
    linear_combination s * hαβ
  have hprob : IsProbabilityMeasure ((stdGaussian E).tilted V) :=
    isProbabilityMeasure_tilted_of_ae_le hVm.aemeasurable (ae_of_all _ hV0)
  have hlip : LipschitzWith ‖a‖₊ S := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hS]
    simp only [add_sub_add_right_eq_sub, ← inner_sub_right, dist_eq_norm, coe_nnNorm]
    exact abs_real_inner_le_norm _ _
  obtain ⟨hi4, h4⟩ := hVc.integral_sub_integral_pow_tilted_stdGaussian_le hlip 2
  -- the constraint raises the mean
  have hmean : ⟪a, ∫ x, x ∂(stdGaussian E).tilted U⟫ + s ≤ ∫ x, S x ∂(stdGaussian E).tilted V := by
    rw [← (integrable_and_integral_inner_add_tilted hU hUm hU0 a s).2]
    refine integral_tilted_le_integral_tilted
      (integrable_exp_of_ae_le hUm.aemeasurable (ae_of_all _ hU0))
      (integrable_exp_of_ae_le hVm.aemeasurable (ae_of_all _ hV0))
      (integrable_and_integral_inner_add_tilted hU hUm hU0 a s).1
      (integrable_and_integral_inner_add_tilted hVc hVm hV0 a s).1 fun x y => ?_
    rw [show V x - U x - (V y - U y) = u (S x) - u (S y) by simp only [hV]; ring]
    rcases le_total (S x) (S y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hum h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hum h))
  set p := ⟪a, ∫ x, x ∂(stdGaussian E).tilted U⟫ + s with hp
  set q := ∫ x, S x ∂(stdGaussian E).tilted V with hq
  have hpt (x : E) : max (τ - S x) 0 ^ 4 ≤ 27 * (max τ 0 ^ 4 + p ^ 4) + 27 * (S x - q) ^ 4 := by
    have h1 : max (τ - S x) 0 ≤ max τ 0 + |p| + |S x - q| := by
      refine max_le ?_ (by positivity)
      linarith only [le_max_left τ 0, neg_abs_le p, neg_abs_le (S x - q), hmean]
    refine (pow_le_pow_left₀ (le_max_right _ _) h1 4).trans
      ((add_add_pow_four_le _ _ _).trans_eq ?_)
    simp only [Even.pow_abs (by decide : Even 4)]
    ring
  norm_num at hi4 h4
  have hint : Integrable (fun x => 27 * (max τ 0 ^ 4 + p ^ 4) + 27 * (S x - q) ^ 4)
      ((stdGaussian E).tilted V) := (integrable_const _).add (hi4.const_mul 27)
  have hi : Integrable (fun x => max (τ - S x) 0 ^ 4) ((stdGaussian E).tilted V) :=
    hint.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt x)
  refine ⟨hi, (integral_mono hi hint hpt).trans ?_⟩
  rw [integral_const_add_of_isProbabilityMeasure _ _ _ (hi4.const_mul 27), integral_const_mul]
  linarith only [h4]

/-- **The mean energy is at most minus the logarithm of the partition function.** For a
probability measure `μ` and `U ≤ 0`, `⟨-U⟩ ≤ -log ∫ exp U dμ`. -/
theorem integral_neg_tilted_le_neg_log {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {U : α → ℝ} (hUm : Measurable U) (hU0 : ∀ x, U x ≤ 0) :
    Integrable (fun x => -U x) (μ.tilted U) ∧
      ∫ x, -U x ∂μ.tilted U ≤ -Real.log (∫ x, Real.exp (U x) ∂μ) := by
  have hexp := integrable_exp_of_ae_le (μ := μ) hUm.aemeasurable (ae_of_all _ hU0)
  have hi : Integrable (fun x => -U x) (μ.tilted U) := by
    refine (integrable_tilted_iff hexp _).2 (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => ?_))
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (neg_nonneg.2 (hU0 x)))]
    have h1 := Real.add_one_le_exp (-U x)
    calc Real.exp (U x) * -U x ≤ Real.exp (U x) * Real.exp (-U x) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (a := fun x => -U x) hexp
    (by simp) hi
  refine ⟨hi, h.trans_eq ?_⟩
  simp

/-- **The mean vector of a Gibbs measure** with a concave energy `U ≤ 0` over the standard Gaussian
measure of dimension `n` satisfies `‖⟨x⟩‖² ≤ 2 n - 4 log Z`, where `Z` is the partition function. -/
theorem norm_sq_integral_tilted_stdGaussian_le {U : E → ℝ} (hU : ConcaveOn ℝ univ U)
    (hUm : Measurable U) (hU0 : ∀ x, U x ≤ 0) :
    ‖∫ x, x ∂(stdGaussian E).tilted U‖ ^ 2 ≤
      2 * finrank ℝ E - 4 * Real.log (∫ x, Real.exp (U x) ∂stdGaussian E) := by
  have hexp := integrable_exp_of_ae_le (μ := stdGaussian E) hUm.aemeasurable (ae_of_all _ hU0)
  have : IsProbabilityMeasure ((stdGaussian E).tilted U) := isProbabilityMeasure_tilted hexp
  have hL2 : MemLp (fun x : E => x) 2 ((stdGaussian E).tilted U) :=
    (memLp_norm_iff (by fun_prop)).1
      (hU.memLp_and_variance_tilted_stdGaussian_le lipschitzWith_one_norm).1
  refine (sq_norm_integral_le_integral_sq_norm hL2).trans ?_
  -- the exponential moment of the squared norm of a Gaussian vector
  have hlin : ∫⁻ x : E, ENNReal.ofReal (Real.exp (1 / 4 * ‖x‖ ^ 2)) ∂stdGaussian E =
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) / 2)) := by
    have h := Submodule.lintegral_exp_mul_norm_starProjection_sq_stdGaussian (⊤ : Submodule ℝ E)
      (t := 1 / 4) (by norm_num)
    simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply, finrank_top] at h
    have e (r : ℝ) : ((1 : ℝ) - 2 * (1 / 4)) ^ (-r) = 2 ^ r := by
      rw [show (1 : ℝ) - 2 * (1 / 4) = 2⁻¹ by norm_num, Real.inv_rpow two_pos.le,
        Real.rpow_neg two_pos.le, inv_inv]
    rw [h, e]
  have hsqi : Integrable (fun x : E => Real.exp (1 / 4 * ‖x‖ ^ 2)) (stdGaussian E) :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le), hlin]
      exact ENNReal.ofReal_lt_top⟩
  have hsq : ∫ x : E, Real.exp (1 / 4 * ‖x‖ ^ 2) ∂stdGaussian E = 2 ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop),
      hlin, ENNReal.toReal_ofReal (by positivity)]
  have hea : Integrable (fun x : E => Real.exp (U x + 1 / 4 * ‖x‖ ^ 2)) (stdGaussian E) :=
    hsqi.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      linarith only [hU0 x])
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp hexp hea
    (((memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hL2).const_mul (1 / 4))
  have h2 : Real.log (∫ x : E, Real.exp (U x + 1 / 4 * ‖x‖ ^ 2) ∂stdGaussian E) ≤
      finrank ℝ E / 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos, ← hsq]
    refine Real.log_le_log (integral_exp_pos hea) (integral_mono hea hsqi fun x => ?_)
    exact Real.exp_le_exp.2 (by linarith only [hU0 x])
  have h3 : (finrank ℝ E : ℝ) / 2 * Real.log 2 ≤ finrank ℝ E / 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (by positivity)
  rw [integral_const_mul] at h1
  linarith only [h1, h2, h3]

end ProbabilityTheory

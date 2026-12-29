/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Joint continuity of the log-mean-exponential over Gaussian noise

Let `U p` be functions with the same Lipschitz constant, and `δ p` standard deviations, that depend
continuously on a parameter `p`. Then `(p, x) ↦ logMeanExp (U p (x + δ p y))` is continuous, with a
standard Gaussian `y`, and so are the means of bounded continuous functions for the tilted law. The
standard deviation may be `0`.

## Main declarations

* `ProbabilityTheory.continuous_logMeanExp_gaussianReal`
* `ProbabilityTheory.continuous_integral_tilted_gaussianReal_of_abs_le_exp`: joint continuity of the
  tilted means of functions with exponential growth in `y`.
* `ProbabilityTheory.continuous_integral_tilted_gaussianReal`: the case of bounded functions of
  `x + δ y`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] {U A : P → ℝ → ℝ} {δ : P → ℝ}
  {K : ℝ≥0} {C w : ℝ}

/-- A mean over a Gaussian variable `y` of a function of `(p, x + δ p y)` with a bound of the size
`M exp (w |y|)` near every point is continuous in `(p, x)`. -/
theorem continuous_integral_comp_gaussianReal {F : P → ℝ → ℝ}
    (hF : Continuous fun z : P × ℝ => F z.1 z.2) (hδ : Continuous δ)
    (hb : ∀ z₀ : P × ℝ, ∃ M w : ℝ, ∀ᶠ z : P × ℝ in 𝓝 z₀, ∀ y,
      |F z.1 (z.2 + δ z.1 * y)| ≤ M * Real.exp (w * |y|)) :
    Continuous fun z : P × ℝ => ∫ y, F z.1 (z.2 + δ z.1 * y) ∂gaussianReal 0 1 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨M, w, h⟩ := hb z₀
  have hc : ∀ y, Continuous fun z : P × ℝ => F z.1 (z.2 + δ z.1 * y) := fun y =>
    hF.comp (by fun_prop : Continuous fun z : P × ℝ => (z.1, z.2 + δ z.1 * y))
  refine continuousAt_of_dominated (.of_forall fun z => ?_) (h.mono fun z hz => ae_of_all _ hz)
    ((integrable_exp_mul_abs_gaussianReal w).const_mul M) (ae_of_all _ fun y => (hc y).continuousAt)
  exact (hF.comp (by fun_prop :
    Continuous fun y : ℝ => (z.1, z.2 + δ z.1 * y))).aestronglyMeasurable

omit [FirstCountableTopology P] in
/-- A continuous standard deviation is bounded near every point. -/
private theorem eventually_abs_le (hδ : Continuous δ) (p₀ : P) :
    ∀ᶠ p in 𝓝 p₀, |δ p| ≤ |δ p₀| + 1 :=
  (hδ.abs.continuousAt.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le

/-- Numerators of the tilted means are continuous. -/
private theorem continuous_integral_mul_exp_gaussianReal_of_abs_le_exp {W : P × ℝ → ℝ → ℝ}
    (hU : Continuous fun z : P × ℝ => U z.1 z.2) (hL : ∀ p, LipschitzWith K (U p))
    (hW : Continuous W.uncurry) (hC : ∀ z y, |W z y| ≤ C * Real.exp (w * |y|)) (hδ : Continuous δ)
    (t : ℝ) : Continuous fun z : P × ℝ =>
      ∫ y, W z y * Real.exp (t * U z.1 (z.2 + δ z.1 * y)) ∂gaussianReal 0 1 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hF : Continuous fun a : (P × ℝ) × ℝ =>
      W a.1 a.2 * Real.exp (t * U a.1.1 (a.1.2 + δ a.1.1 * a.2)) :=
    hW.mul (Real.continuous_exp.comp (continuous_const.mul (hU.comp
      (by fun_prop : Continuous fun a : (P × ℝ) × ℝ => (a.1.1, a.1.2 + δ a.1.1 * a.2)))))
  set c := |U z₀.1 z₀.2| + 1 + K
  set v := (K : ℝ) * (|δ z₀.1| + 1)
  refine continuousAt_of_dominated
    (bound := fun y => C * Real.exp (|t| * c) * Real.exp ((w + |t| * v) * |y|))
    (.of_forall fun z => (hF.comp (by fun_prop : Continuous fun y : ℝ => (z, y))
      ).aestronglyMeasurable) ?_ ((integrable_exp_mul_abs_gaussianReal _).const_mul _)
    (ae_of_all _ fun y => (hF.comp (by fun_prop : Continuous fun z : P × ℝ => (z, y))
      ).continuousAt)
  filter_upwards [eventually_abs_comp_add_mul_le (x₀ := z₀.2) hU.continuousAt (.of_forall hL)
    (eventually_abs_le hδ z₀.1)] with z hz
  refine ae_of_all _ fun y => ?_
  have h1 : t * U z.1 (z.2 + δ z.1 * y) ≤ |t| * (c + v * |y|) :=
    calc _ ≤ |t| * |U z.1 (z.2 + δ z.1 * y)| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ _ := by gcongr; exact (hz y).trans_eq (by ring)
  calc ‖W z y * Real.exp (t * U z.1 (z.2 + δ z.1 * y))‖
      = |W z y| * Real.exp (t * U z.1 (z.2 + δ z.1 * y)) := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ C * Real.exp (w * |y|) * Real.exp (|t| * (c + v * |y|)) :=
        mul_le_mul (hC z y) (Real.exp_le_exp.2 h1) (Real.exp_pos _).le
          ((abs_nonneg _).trans (hC z y))
    _ = _ := by rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]; ring_nf

/-- **Joint continuity of the log-mean-exponential over Gaussian noise** in a parameter of the
function and of the standard deviation, and in the starting point. -/
theorem continuous_logMeanExp_gaussianReal (hU : Continuous fun z : P × ℝ => U z.1 z.2)
    (hL : ∀ p, LipschitzWith K (U p)) (hδ : Continuous δ) (t : ℝ) :
    Continuous fun z : P × ℝ =>
      logMeanExp (fun y => U z.1 (z.2 + δ z.1 * y)) (gaussianReal 0 1) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero]
    refine continuous_integral_comp_gaussianReal hU hδ fun z₀ =>
      ⟨|U z₀.1 z₀.2| + 1 + K + K * (|δ z₀.1| + 1), 1, ?_⟩
    filter_upwards [eventually_abs_comp_add_mul_le (x₀ := z₀.2) hU.continuousAt (.of_forall hL)
      (eventually_abs_le hδ z₀.1)] with z hz y
    have h1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have h2 : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
    calc _ ≤ (|U z₀.1 z₀.2| + 1 + K) * 1 + K * (|δ z₀.1| + 1) * |y| := (hz y).trans_eq (by ring)
      _ ≤ (|U z₀.1 z₀.2| + 1 + K) * Real.exp |y| + K * (|δ z₀.1| + 1) * Real.exp |y| := by gcongr
      _ = _ := by rw [one_mul]; ring
  · have h := continuous_integral_mul_exp_gaussianReal_of_abs_le_exp (W := fun _ _ => 1) (C := 1)
      (w := 0) hU hL continuous_const (by simp) hδ t
    simp only [one_mul] at h
    simp only [logMeanExp_of_ne_zero ht]
    refine continuous_const.mul (h.log fun z => ne_of_gt ?_)
    exact integral_exp_pos ((hL z.1).integrable_exp_mul_gaussianReal t z.2 (δ z.1))

/-- **Joint continuity of the tilted means of functions of exponential growth.** The function
`W z` may depend on the parameter and on the starting point. -/
theorem continuous_integral_tilted_gaussianReal_of_abs_le_exp {W : P × ℝ → ℝ → ℝ}
    (hU : Continuous fun z : P × ℝ => U z.1 z.2) (hL : ∀ p, LipschitzWith K (U p))
    (hW : Continuous W.uncurry) (hC : ∀ z y, |W z y| ≤ C * Real.exp (w * |y|)) (hδ : Continuous δ)
    (t : ℝ) : Continuous fun z : P × ℝ =>
      ∫ y, W z y ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y) := by
  have h := continuous_integral_mul_exp_gaussianReal_of_abs_le_exp (W := fun _ _ => 1) (C := 1)
    (w := 0) hU hL continuous_const (by simp) hδ t
  simp only [one_mul] at h
  simp only [integral_tilted_eq_div]
  exact (continuous_integral_mul_exp_gaussianReal_of_abs_le_exp hU hL hW hC hδ t).div h fun z =>
    (integral_exp_pos ((hL z.1).integrable_exp_mul_gaussianReal t z.2 (δ z.1))).ne'

/-- **Joint continuity of the tilted means** of bounded continuous functions, in a parameter of both
functions and of the standard deviation, and in the starting point. -/
theorem continuous_integral_tilted_gaussianReal (hU : Continuous fun z : P × ℝ => U z.1 z.2)
    (hL : ∀ p, LipschitzWith K (U p)) (hA : Continuous fun z : P × ℝ => A z.1 z.2)
    (hC : ∀ p x, |A p x| ≤ C) (hδ : Continuous δ) (t : ℝ) : Continuous fun z : P × ℝ =>
      ∫ y, A z.1 (z.2 + δ z.1 * y)
        ∂(gaussianReal 0 1).tilted fun y => t * U z.1 (z.2 + δ z.1 * y) :=
  continuous_integral_tilted_gaussianReal_of_abs_le_exp (W := fun z y => A z.1 (z.2 + δ z.1 * y))
    (w := 0) hU hL (hA.comp (by fun_prop :
      Continuous fun a : (P × ℝ) × ℝ => (a.1.1, a.1.2 + δ a.1.1 * a.2)))
    (fun z y => by simpa using hC z.1 _) hδ t

end ProbabilityTheory

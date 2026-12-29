/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.MonotoneAlongLevelCurve
import LeanMachineLearning.ForMathlib.Analysis.Calculus.RelativeConvexity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianStepSlopeAssociation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionConvexityInSlope
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondVariation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MixedPartialDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise

/-!
# Moving variance between two levels of the Parisi recursion at a fixed slope

Let `U p` be the function at level `p` of the Parisi recursion and let `Z 0 = x, Z 1, …` be its
tilted Markov chain. The derivatives `U p'(Z p)` have the mean `U 0'(x)`, the slope. This file moves
variance from the level `r + 1` to the level `r`, where `ζ r ≤ ζ (r + 1)`, and it moves the starting
point such that the slope does not change. Then the mean of `φ (U p'(Z p))` does not increase for
all levels `p ≤ r` and all convex `φ` of class `C¹`. For `φ z = z ^ 2` these are the second moments.

The proof differentiates in the variance `-θ` of the level `r`. The functions `U p` then move in a
direction `H θ`, which is the mean of a nonnegative multiple of the square of the derivative at the
level `r + 1`. It is a convex function of the slope. For a mean `A θ` with derivative `A' θ` in `θ`,
the derivative at a fixed slope is `A' - (∂ₓ A / ∂ₓ S) ∂ₓ H`, where `S` is the slope. One step of
the recursion preserves the inequality `∂ₓ A * ∂ₓ H ≤ ∂ₓ S * A'`, by Chebyshev's association
inequality for the tilted Gaussian measure of this step.

Levels after the level `r + 1` are part of the terminal function `g`.

## Main results

* `SpinGlasses.parisiRecursionMean_comp_deriv_le_of_deriv_eq`: the mean of a convex function of the
  derivative does not increase.
* `SpinGlasses.parisiDerivSecondMoment_le_of_deriv_eq`: the case of the second moments.

## References

* D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013, Section 3.1, for the recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SpinGlasses

variable {J : Set ℝ} {f H A A' G G' : ℝ → ℝ → ℝ} {g h k : ℝ → ℝ} {D D₂ L C C' θ x : ℝ}
  {ζ δ : ℕ → ℝ}

/-- The derivative of the mean after one step in the starting point. -/
private theorem hasDerivAt_mean_one (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hh : Differentiable ℝ h) (hC : ∀ x, |h x| ≤ C) (hL : ∀ x, |deriv h x| ≤ L) (ζ δ : ℕ → ℝ)
    (x : ℝ) : HasDerivAt (parisiRecursionMean g h 1 ζ δ)
      (parisiRecursionMean g (deriv h) 1 ζ δ x +
        ζ 0 * (parisiRecursionMean g (fun z => deriv g z * h z) 1 ζ δ x -
          parisiRecursionMean g (deriv g) 1 ζ δ x * parisiRecursionMean g h 1 ζ δ x)) x := by
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  exact hasDerivAt_integral_tilted_comp_add hg hD hh hC hL
    (by fun_prop : AEMeasurable (fun y : ℝ => δ 0 * y) (gaussianReal 0 1))
    (integrable_exp_mul_comp_gaussianReal_of_isBigO hK.continuous.measurable hK.isBigO_one_add_abs
      (ζ 0) x (δ 0))

/-- Near a parameter, the density of a step is bounded by a multiple of the density at it. -/
private theorem exists_ball_exp_le (hJ : IsOpen J) (hθ : θ ∈ J) (t : ℝ)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ) (hC : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C) :
    ∃ ε > 0, Metric.ball θ ε ⊆ J ∧ ∀ η ∈ Metric.ball θ ε, ∀ x,
      Real.exp (t * f η x) ≤ Real.exp (|t| * (C * ε)) * Real.exp (t * f θ x) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJ θ hθ
  refine ⟨ε, hε, hb, fun η hη x => ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ hθ 0)
  have h1 : |f η x - f θ x| ≤ C * ε := by
    refine ((convex_ball θ ε).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun θ => H θ x)
      (fun q hq => (hd q (hb hq) x).hasDerivWithinAt) (fun q hq => hC q (hb hq) x)
      (Metric.mem_ball_self hε) hη).trans ?_
    exact mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hη).le hC0
  have h2 : t * (f η x - f θ x) ≤ |t| * (C * ε) := (le_abs_self _).trans <|
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The derivative of the mean after one step in a parameter of the two functions. -/
private theorem hasDerivAt_mean_one_param (hJ : IsOpen J) (hθ : θ ∈ J)
    (hf : ∀ θ ∈ J, Differentiable ℝ (f θ)) (hD : ∀ θ ∈ J, ∀ x, |deriv (f θ) x| ≤ D)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ)
    (hC : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C) (hG : ∀ θ ∈ J, Measurable (G θ)) {C₁ C₂ : ℝ}
    (hGC : ∀ θ ∈ J, ∀ x, |G θ x| ≤ C₁) (hGC' : ∀ θ ∈ J, ∀ x, |G' θ x| ≤ C₂)
    (hGd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => G θ x) (G' θ x) θ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun θ => parisiRecursionMean (f θ) (G θ) 1 ζ δ x)
      (parisiRecursionMean (f θ) (G' θ) 1 ζ δ x +
        ζ 0 * (parisiRecursionMean (f θ) (fun z => G θ z * H θ z) 1 ζ δ x -
          parisiRecursionMean (f θ) (G θ) 1 ζ δ x *
            parisiRecursionMean (f θ) (H θ) 1 ζ δ x)) θ := by
  obtain ⟨ε, hε, hb, he⟩ := exists_ball_exp_le hJ hθ (ζ 0) hd hC
  have hK := (hf θ hθ).lipschitzWith_of_abs_deriv_le (hD θ hθ)
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hK.continuous.measurable
    hK.isBigO_one_add_abs (ζ 0) x (δ 0)
  have hfm (θ : ℝ) (h : θ ∈ J) : Measurable (f θ) := (hf θ h).continuous.measurable
  have hs := Metric.ball_mem_nhds θ hε
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ hθ 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hGC' θ hθ 0)
  have hθm := hfm θ hθ
  have h := hasDerivAt_integral_tilted_moving (μ := gaussianReal 0 1)
    (e := fun θ y => ζ 0 * f θ (x + δ 0 * y)) (e' := fun θ y => ζ 0 * H θ (x + δ 0 * y))
    (F := fun θ y => G θ (x + δ 0 * y)) (F' := fun θ y => G' θ (x + δ 0 * y)) (C := C₁)
    (b := fun y => |ζ 0| * C * (Real.exp (|ζ 0| * (C * ε)) * Real.exp (ζ 0 * f θ (x + δ 0 * y))))
    (b₂ := fun y => C₂ * (Real.exp (|ζ 0| * (C * ε)) * Real.exp (ζ 0 * f θ (x + δ 0 * y)))) hs
    (eventually_of_mem hs fun η hη => by
      have := hfm η (hb hη)
      exact Measurable.aestronglyMeasurable (by fun_prop)) hi
    ((hi.const_mul _).const_mul _)
    (ae_of_all _ fun y η hη => by
      rw [abs_mul, abs_mul, Real.abs_exp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hC η (hb hη) _) (abs_nonneg _)) (he η hη _)
        (Real.exp_pos _).le (by positivity))
    (ae_of_all _ fun y η hη => (hd η (hb hη) _).const_mul (ζ 0))
    (eventually_of_mem hs fun η hη => by
      have := hG η (hb hη)
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y η hη => hGC η (hb hη) _)
    ((hi.const_mul _).const_mul _)
    (ae_of_all _ fun y η hη => mul_le_mul (hGC' η (hb hη) _) (he η hη _) (Real.exp_pos _).le hC₂)
    (ae_of_all _ fun y η hη => hGd η (hb hη) _)
  refine h.congr_deriv ?_
  simp only [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero,
    ← mul_assoc, mul_comm _ (ζ 0), integral_const_mul]
  simp only [mul_assoc, integral_const_mul]
  ring

/-- The derivative of one step of the recursion in a parameter of the terminal function. -/
private theorem hasDerivAt_step_param (hJ : IsOpen J) (hθ : θ ∈ J)
    (hf : ∀ θ ∈ J, Differentiable ℝ (f θ)) (hD : ∀ θ ∈ J, ∀ x, |deriv (f θ) x| ≤ D)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ)
    (hC : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C) (ζ δ : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun θ => parisiRecursion (f θ) 1 ζ δ x)
      (parisiRecursionMean (f θ) (H θ) 1 ζ δ x) θ := by
  obtain ⟨ε, hε, hb, he⟩ := exists_ball_exp_le hJ hθ (ζ 0) hd hC
  have hK := (hf θ hθ).lipschitzWith_of_abs_deriv_le (hD θ hθ)
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hK.continuous.measurable
    hK.isBigO_one_add_abs (ζ 0) x (δ 0)
  have hfm (θ : ℝ) (h : θ ∈ J) : Measurable (f θ) := (hf θ h).continuous.measurable
  have hs := Metric.ball_mem_nhds θ hε
  exact hasDerivAt_logMeanExp_of_dominated (μ := gaussianReal 0 1)
    (X := fun θ y => f θ (x + δ 0 * y)) (X' := fun θ y => H θ (x + δ 0 * y))
    (b := fun y => C * (Real.exp (|ζ 0| * (C * ε)) * Real.exp (ζ 0 * f θ (x + δ 0 * y)))) hs
    (eventually_of_mem hs fun η hη => by
      have := hfm η (hb hη)
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (fun _ => hK.integrable_comp_add_mul_gaussianReal x (δ 0)) hi
    ((hi.const_mul _).const_mul _)
    (ae_of_all _ fun y η hη => mul_le_mul (hC η (hb hη) _) (he η hη _) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hC θ hθ 0)))
    (ae_of_all _ fun y η hη => hd η (hb hη) _)

/-- The mean after one step is continuous in a parameter of the two functions. -/
private theorem continuousAt_mean_one_param (hJ : IsOpen J) (hθ : θ ∈ J)
    (hf : ∀ θ ∈ J, Differentiable ℝ (f θ)) (hD : ∀ θ ∈ J, ∀ x, |deriv (f θ) x| ≤ D)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ) (hC : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C)
    (hG : ∀ θ ∈ J, Measurable (G θ)) (hGC : ∀ θ ∈ J, ∀ x, |G θ x| ≤ C')
    (hGc : ∀ x, ContinuousAt (fun θ => G θ x) θ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    ContinuousAt (fun θ => parisiRecursionMean (f θ) (G θ) 1 ζ δ x) θ := by
  obtain ⟨ε, hε, hb, he⟩ := exists_ball_exp_le hJ hθ (ζ 0) hd hC
  have hK := (hf θ hθ).lipschitzWith_of_abs_deriv_le (hD θ hθ)
  have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hK.continuous.measurable
    hK.isBigO_one_add_abs (ζ 0) x (δ 0)
  have hs := Metric.ball_mem_nhds θ hε
  have hC0 : 0 ≤ C' := (abs_nonneg _).trans (hGC θ hθ 0)
  have hec (y : ℝ) : ContinuousAt (fun θ => Real.exp (ζ 0 * f θ (x + δ 0 * y))) θ :=
    (((hd θ hθ _).continuousAt).const_mul (ζ 0)).rexp
  have h1 : ContinuousAt (fun θ => ∫ y, Real.exp (ζ 0 * f θ (x + δ 0 * y)) ∂gaussianReal 0 1) θ :=
    continuousAt_of_dominated (eventually_of_mem hs fun η hη => by
        have := (hf η (hb hη)).continuous.measurable
        exact Measurable.aestronglyMeasurable (by fun_prop))
      (eventually_of_mem hs fun η hη => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.abs_exp]; exact he η hη _) (hi.const_mul _) (ae_of_all _ hec)
  have h2 : ContinuousAt (fun θ => ∫ y, G θ (x + δ 0 * y) * Real.exp (ζ 0 * f θ (x + δ 0 * y))
      ∂gaussianReal 0 1) θ :=
    continuousAt_of_dominated (eventually_of_mem hs fun η hη => by
        have := (hf η (hb hη)).continuous.measurable
        have := hG η (hb hη)
        exact Measurable.aestronglyMeasurable (by fun_prop))
      (eventually_of_mem hs fun η hη => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
        exact mul_le_mul (hGC η (hb hη) _) (he η hη _) (Real.exp_pos _).le hC0)
      ((hi.const_mul _).const_mul C') (ae_of_all _ fun y => (hGc _).mul (hec y))
  refine (h2.div h1 (integral_exp_pos hi).ne').congr (.of_forall fun η => ?_)
  exact (integral_tilted_eq_div (μ := gaussianReal 0 1) (fun y => ζ 0 * f η (x + δ 0 * y))
    fun y => G η (x + δ 0 * y)).symm

/-- The derivative of the mean after one step is continuous in a parameter of the functions. -/
private theorem continuousAt_deriv_mean_one_param (hJ : IsOpen J) (hθ : θ ∈ J)
    (hf : ∀ θ ∈ J, Differentiable ℝ (f θ)) (hD : ∀ θ ∈ J, ∀ x, |deriv (f θ) x| ≤ D)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ) (hC : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C)
    (hfc : ∀ x, ContinuousAt (fun θ => deriv (f θ) x) θ)
    (hG : ∀ θ ∈ J, Differentiable ℝ (G θ)) (hGC : ∀ θ ∈ J, ∀ x, |G θ x| ≤ C')
    (hGL : ∀ θ ∈ J, ∀ x, |deriv (G θ) x| ≤ L) (hGc : ∀ x, ContinuousAt (fun θ => G θ x) θ)
    (hGc' : ∀ x, ContinuousAt (fun θ => deriv (G θ) x) θ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    ContinuousAt (fun θ => deriv (parisiRecursionMean (f θ) (G θ) 1 ζ δ) x) θ := by
  have hGm (θ) (h : θ ∈ J) := (hG θ h).continuous.measurable
  have h1 := continuousAt_mean_one_param hJ hθ hf hD hd hC (fun θ _ => measurable_deriv (G θ)) hGL
    hGc' ζ δ x
  have h2 := continuousAt_mean_one_param hJ hθ hf hD hd hC (fun θ _ => measurable_deriv (f θ)) hD
    hfc ζ δ x
  have h3 := continuousAt_mean_one_param hJ hθ hf hD hd hC hGm hGC hGc ζ δ x
  have h4 := continuousAt_mean_one_param hJ hθ hf hD hd hC (G := fun θ z => deriv (f θ) z * G θ z)
    (C' := D * C') (fun θ h => (measurable_deriv (f θ)).mul (hGm θ h)) (fun θ h z => by
      rw [abs_mul]
      exact mul_le_mul (hD θ h z) (hGC θ h z) (abs_nonneg _) ((abs_nonneg _).trans (hD θ h z)))
    (fun z => (hfc z).mul (hGc z)) ζ δ x
  refine (h1.add ((h4.sub (h2.mul h3)).const_mul (ζ 0))).congr
    (eventually_of_mem (hJ.mem_nhds hθ) fun η hη => ?_)
  exact (hasDerivAt_mean_one (hf η hη) (hD η hη) (hG η hη) (hGC η hη) (hGL η hη) ζ δ x).deriv.symm

/-- The conditions on a family of functions `f θ` that move in the direction `H θ`. The slope of
`f θ` has a positive derivative, and `H θ` is a convex function of this slope. One step of the
recursion preserves these conditions. -/
private structure MovesConvexly (J : Set ℝ) (D D₂ L C : ℝ) (f H : ℝ → ℝ → ℝ) : Prop where
  diff : ∀ θ ∈ J, Differentiable ℝ (f θ)
  abs_deriv_le : ∀ θ ∈ J, ∀ x, |deriv (f θ) x| ≤ D
  diff_deriv : ∀ θ ∈ J, Differentiable ℝ (deriv (f θ))
  pos : ∀ θ ∈ J, ∀ x, 0 < deriv (deriv (f θ)) x
  le : ∀ θ ∈ J, ∀ x, deriv (deriv (f θ)) x ≤ D₂
  cont : ∀ θ ∈ J, Continuous (deriv (deriv (f θ)))
  contParam : ∀ θ ∈ J, ∀ x, ContinuousAt (fun θ => deriv (deriv (f θ)) x) θ
  hasDerivAt : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => f θ x) (H θ x) θ
  hasDerivAt_deriv : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => deriv (f θ) x) (deriv (H θ) x) θ
  diffH : ∀ θ ∈ J, Differentiable ℝ (H θ)
  contH : ∀ θ ∈ J, Continuous (deriv (H θ))
  absH : ∀ θ ∈ J, ∀ x, |H θ x| ≤ C
  absH' : ∀ θ ∈ J, ∀ x, |deriv (H θ) x| ≤ L * deriv (deriv (f θ)) x
  slopeH : ∀ θ ∈ J, ∀ a b c, a < b → b < c →
    (deriv (f θ) c - deriv (f θ) b) * (H θ b - H θ a) ≤
      (deriv (f θ) b - deriv (f θ) a) * (H θ c - H θ b)

/-- The conditions on observables `A θ` that move in the direction `A' θ`, while the functions `f θ`
move in the direction `H θ`. The observable is a convex function of the slope of `f θ`. The last
condition says that at a fixed slope it does not decrease in `θ`. -/
private structure IncreasesAtFixedSlope (J : Set ℝ) (D₂ L C : ℝ) (f H A A' : ℝ → ℝ → ℝ) :
    Prop where
  diffA : ∀ θ ∈ J, Differentiable ℝ (A θ)
  absA : ∀ θ ∈ J, ∀ x, |A θ x| ≤ C
  absA' : ∀ θ ∈ J, ∀ x, |deriv (A θ) x| ≤ L * deriv (deriv (f θ)) x
  slopeA : ∀ θ ∈ J, ∀ a b c, a < b → b < c →
    (deriv (f θ) c - deriv (f θ) b) * (A θ b - A θ a) ≤
      (deriv (f θ) b - deriv (f θ) a) * (A θ c - A θ b)
  hasDerivAtA : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => A θ x) (A' θ x) θ
  contParamA : ∀ θ ∈ J, ∀ x, ContinuousAt (fun θ => deriv (A θ) x) θ
  measA : ∀ θ ∈ J, Measurable (A' θ)
  absA'' : ∀ θ ∈ J, ∀ x, |A' θ x| ≤ C
  ineq : ∀ θ ∈ J, ∀ x, deriv (A θ) x * deriv (H θ) x ≤ deriv (deriv (f θ)) x * A' θ x

/-- The bound `|h'| ≤ L g''` is preserved by one step. -/
private theorem abs_deriv_mean_one_le (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hh : Differentiable ℝ h) (hC : ∀ x, |h x| ≤ C)
    (hL : ∀ x, |deriv h x| ≤ L * deriv (deriv g) x) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (hL' : ∀ x, |deriv h x| ≤ C') (ζ δ : ℕ → ℝ) (x : ℝ) :
    |deriv (parisiRecursionMean g h 1 ζ δ) x| ≤
      L * deriv (parisiRecursionMean g (deriv g) 1 ζ δ) x := by
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  have hO := hK.isBigO_one_add_abs
  have h1 := hasDerivAt_mean_one hg hD hh hC hL' ζ δ x
  have h2 := hasDerivAt_mean_one hg hD hg' hD hD₂ ζ δ x
  have key (σ : ℝ) (hσ : |σ| = 1) : 0 ≤ L * deriv (parisiRecursionMean g (deriv g) 1 ζ δ) x +
      σ * deriv (parisiRecursionMean g h 1 ζ δ) x := by
    have hd (z : ℝ) : HasDerivAt (fun z => L * deriv g z + σ * h z)
        (L * deriv (deriv g) z + σ * deriv h z) z :=
      ((hg' z).hasDerivAt.const_mul L).add ((hh z).hasDerivAt.const_mul σ)
    have hm : Monotone fun z => L * deriv g z + σ * h z :=
      monotone_of_hasDerivAt_nonneg hd fun z => by
        have := (neg_abs_le (σ * deriv h z))
        rw [abs_mul, hσ, one_mul] at this
        have := hL z
        simp only [Pi.zero_apply]
        linarith
    have hb (z : ℝ) : |L * deriv g z + σ * h z| ≤ |L| * D + C := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD z) (abs_nonneg L)
      · rw [abs_mul, hσ, one_mul]
        exact hC z
    have h3 := monotone_parisiRecursionMean hK.continuous.measurable hO hm hb 1 ζ δ
    have e : parisiRecursionMean g (fun z => L * deriv g z + σ * h z) 1 ζ δ =
        fun x => L * parisiRecursionMean g (deriv g) 1 ζ δ x +
          σ * parisiRecursionMean g h 1 ζ δ x := funext fun x => by
      have hm := measurable_deriv g
      have e1 := parisiRecursionMean_add_const_mul hK.continuous.measurable hO
        (A := fun z => L * deriv g z) (C := |L| * D) (by fun_prop) (fun z => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD z) (abs_nonneg L))
        hh.continuous.measurable hC σ 1 ζ δ x
      have e2 := parisiRecursionMean_add_const_mul hK.continuous.measurable hO
        (A := fun _ => 0) (C := 0) measurable_const (by simp) hm hD L 1 ζ δ x
      simp only [zero_add] at e2
      have e3 : parisiRecursionMean g (fun _ => 0) 1 ζ δ x = 0 := integral_zero _ _
      rw [e1, e2, e3, zero_add]
    rw [e] at h3
    rw [h1.deriv, h2.deriv]
    exact ((h2.const_mul L).add (h1.const_mul σ)).nonneg_of_monotone h3
  have h3 := key 1 (by simp)
  have h4 := key (-1) (by simp)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The mean of a bounded continuous function after one step is continuous. -/
private theorem continuous_mean_one (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hh : Continuous h) (hC : ∀ x, |h x| ≤ C) (ζ δ : ℕ → ℝ) :
    Continuous (parisiRecursionMean g h 1 ζ δ) := by
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  have h1 := continuous_parisiRecursionMean (P := Unit) (F := fun _ => g) (G := fun _ => h)
    (hK.continuous.comp continuous_snd) (fun _ => hK) (hh.comp continuous_snd) (fun _ => hC) 1 ζ
    (δ := fun _ => δ) continuous_const
  have h2 : Continuous fun x : ℝ => ((), x) := by fun_prop
  simpa only [Function.comp_def] using h1.comp h2

/-- The derivative of the mean after one step is continuous. -/
private theorem continuous_deriv_mean_one (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Continuous (deriv g)) (hh : Differentiable ℝ h) (hC : ∀ x, |h x| ≤ C)
    (hh' : Continuous (deriv h)) (hL : ∀ x, |deriv h x| ≤ L) (ζ δ : ℕ → ℝ) :
    Continuous (deriv (parisiRecursionMean g h 1 ζ δ)) := by
  rw [show deriv (parisiRecursionMean g h 1 ζ δ) = _ from
    funext fun x => (hasDerivAt_mean_one hg hD hh hC hL ζ δ x).deriv]
  have h1 := continuous_mean_one hg hD hh' hL ζ δ
  have h2 := continuous_mean_one hg hD hg' hD ζ δ
  have h3 := continuous_mean_one hg hD hh.continuous hC ζ δ
  have h4 := continuous_mean_one hg hD (h := fun z => deriv g z * h z) (C := D * C)
    (hg'.mul hh.continuous) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (hD x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hD x))) ζ δ
  exact h1.add ((h4.sub (h2.mul h3)).const_mul (ζ 0))

/-- The slope after one step has a positive derivative. -/
private theorem deriv_mean_one_pos (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 0) (δ : ℕ → ℝ) (x : ℝ) :
    0 < deriv (parisiRecursionMean g (deriv g) 1 ζ δ) x := by
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  have hO := hK.isBigO_one_add_abs
  have hm := hK.continuous.measurable
  rw [(hasDerivAt_mean_one hg hD hg' hD hD₂ ζ δ x).deriv]
  have h1 : 0 < parisiRecursionMean g (deriv (deriv g)) 1 ζ δ x := by
    have := isProbabilityMeasure_tilted_parisiRecursion hm hO 0 (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    refine (integral_pos_iff_support_of_nonneg (fun y => (h0 _).le)
      (integrable_parisiRecursionMean hm hO (measurable_deriv _) hD₂ 0 _ _ (ζ 0) x (δ 0))).2 ?_
    rw [show Function.support (fun y => deriv (deriv g) (x + δ 0 * y)) = univ from
      eq_univ_of_forall fun y => (h0 _).ne']
    simp
  have h2 := sq_parisiRecursionMean_le hm hO (measurable_deriv g) hD 1 ζ δ x
  simp only [pow_two] at h2
  exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hζ (sub_nonneg.2 h2))

/-- The inequality at a fixed slope is preserved by one step. -/
private theorem IncreasesAtFixedSlope.ineq_step (hA : IncreasesAtFixedSlope J D₂ L C' f H A A')
    (hF : MovesConvexly J D D₂ L C f H) (hCC : C ≤ C') (hζ : 0 ≤ ζ 0) (δ : ℕ → ℝ) (hθ : θ ∈ J)
    (x : ℝ) :
    deriv (parisiRecursionMean (f θ) (A θ) 1 ζ δ) x *
        deriv (parisiRecursionMean (f θ) (H θ) 1 ζ δ) x ≤
      deriv (parisiRecursionMean (f θ) (deriv (f θ)) 1 ζ δ) x *
        (parisiRecursionMean (f θ) (A' θ) 1 ζ δ x +
          ζ 0 * (parisiRecursionMean (f θ) (fun z => A θ z * H θ z) 1 ζ δ x -
            parisiRecursionMean (f θ) (A θ) 1 ζ δ x *
              parisiRecursionMean (f θ) (H θ) 1 ζ δ x)) := by
  have hg := hF.diff θ hθ
  have hD := hF.abs_deriv_le θ hθ
  have hg' := hF.diff_deriv θ hθ
  have h0 := hF.pos θ hθ
  have hD₂ (x : ℝ) : |deriv (deriv (f θ)) x| ≤ D₂ := (abs_of_pos (h0 x)).trans_le (hF.le θ hθ x)
  have hL0 : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hF.absH' θ hθ 0)) (h0 0)
  have hLb {h : ℝ → ℝ} (hh : ∀ x, |deriv h x| ≤ L * deriv (deriv (f θ)) x) (x : ℝ) :
      |deriv h x| ≤ L * D₂ := (hh x).trans (mul_le_mul_of_nonneg_left (hF.le θ hθ x) hL0)
  have hq {h : ℝ → ℝ} (hh : ∀ x, |deriv h x| ≤ L * deriv (deriv (f θ)) x) (x : ℝ) :
      |deriv h x / deriv (deriv (f θ)) x| ≤ L := by
    rw [abs_div, abs_of_pos (h0 x), div_le_iff₀ (h0 x)]
    exact hh x
  have hd {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : ℝ) :
      HasDerivAt h (deriv h x / deriv (deriv (f θ)) x * deriv (deriv (f θ)) x) x := by
    rw [div_mul_cancel₀ _ (h0 x).ne']
    exact (hh x).hasDerivAt
  have key := integral_tilted_add_covariance_mul_le (s := δ 0) (x := x) (F := A θ) (H := H θ) hg hD
    hg' h0 (hF.le θ hθ) hζ (hd (hA.diffA θ hθ)) (hd (hF.diffH θ hθ))
    (monotone_deriv_div_of_slope_le hg' (hA.diffA θ hθ) h0 (hA.slopeA θ hθ))
    (monotone_deriv_div_of_slope_le hg' (hF.diffH θ hθ) h0 (hF.slopeH θ hθ))
    ((hF.contH θ hθ).div₀ (hF.cont θ hθ) fun x => (h0 x).ne') (hq (hA.absA' θ hθ))
    (hq (hF.absH' θ hθ)) (hA.absA θ hθ) (fun x => (hF.absH θ hθ x).trans hCC) rfl
  simp only [div_mul_cancel₀ _ (h0 _).ne'] at key
  have h1 := (hasDerivAt_mean_one hg hD (hA.diffA θ hθ) (hA.absA θ hθ) (hLb (hA.absA' θ hθ)) ζ δ
    x).deriv
  have h2 := (hasDerivAt_mean_one hg hD (hF.diffH θ hθ) (hF.absH θ hθ) (hLb (hF.absH' θ hθ)) ζ δ
    x).deriv
  have h3 := (hasDerivAt_mean_one hg hD hg' hD hD₂ ζ δ x).deriv
  have h4 : parisiRecursionMean (f θ)
      (fun z => deriv (A θ) z * (deriv (H θ) z / deriv (deriv (f θ)) z)) 1 ζ δ x ≤
        parisiRecursionMean (f θ) (A' θ) 1 ζ δ x := by
    have hK := hg.lipschitzWith_of_abs_deriv_le hD
    have m1 := measurable_deriv (A θ)
    have m2 := measurable_deriv (H θ)
    have m3 := measurable_deriv (deriv (f θ))
    refine parisiRecursionMean_mono hK.continuous.measurable hK.isBigO_one_add_abs (by fun_prop)
      (C := L * D₂ * L) (fun z => ?_) (hA.measA θ hθ) (hA.absA'' θ hθ) (fun z => ?_) 1 ζ δ x
    · rw [abs_mul]
      exact mul_le_mul (hLb (hA.absA' θ hθ) z) (hq (hF.absH' θ hθ) z) (abs_nonneg _)
        ((abs_nonneg _).trans (hLb (hA.absA' θ hθ) z))
    · rw [← mul_div_assoc, div_le_iff₀ (h0 z)]
      exact (hA.ineq θ hθ z).trans_eq (mul_comm _ _)
  have h5 := deriv_mean_one_pos hg hD hg' hD₂ h0 hζ δ x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left h4 _) h5.le)
  rw [h1, h2, h3]
  simp only [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero]
  simpa only [mul_comm (A θ _) (deriv (f θ) _), mul_comm (∫ y, A θ _ ∂_) (∫ y, deriv (f θ) _ ∂_)]
    using key

/-- The conditions bound the derivatives without the factor `f''`. -/
private theorem MovesConvexly.mul_le (hF : MovesConvexly J D D₂ L C f H) (θ) (hθ : θ ∈ J) (x : ℝ) :
    L * deriv (deriv (f θ)) x ≤ L * D₂ :=
  mul_le_mul_of_nonneg_left (hF.le θ hθ x)
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hF.absH' θ hθ 0)) (hF.pos θ hθ 0))

private theorem MovesConvexly.abs_le (hF : MovesConvexly J D D₂ L C f H) (θ) (hθ : θ ∈ J) (x : ℝ) :
    |deriv (deriv (f θ)) x| ≤ D₂ := (abs_of_pos (hF.pos θ hθ x)).trans_le (hF.le θ hθ x)

/-- One step preserves the relation "`G θ` is a convex function of the slope". -/
private theorem MovesConvexly.slope_step (hF : MovesConvexly J D D₂ L C f H) (hθ : θ ∈ J)
    (hh : Continuous h) (hC : ∀ x, |h x| ≤ C')
    (hs : ∀ a b c, a < b → b < c → (deriv (f θ) c - deriv (f θ) b) * (h b - h a) ≤
      (deriv (f θ) b - deriv (f θ) a) * (h c - h b)) (ζ δ : ℕ → ℝ) (a b c : ℝ) (hab : a < b)
    (hbc : b < c) :
    (deriv (parisiRecursion (f θ) 1 ζ δ) c - deriv (parisiRecursion (f θ) 1 ζ δ) b) *
        (parisiRecursionMean (f θ) h 1 ζ δ b - parisiRecursionMean (f θ) h 1 ζ δ a) ≤
      (deriv (parisiRecursion (f θ) 1 ζ δ) b - deriv (parisiRecursion (f θ) 1 ζ δ) a) *
        (parisiRecursionMean (f θ) h 1 ζ δ c - parisiRecursionMean (f θ) h 1 ζ δ b) := by
  have hK := (hF.diff θ hθ).lipschitzWith_of_abs_deriv_le (hF.abs_deriv_le θ hθ)
  rw [(deriv_parisiRecursion (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) 1 ζ δ).2.2]
  exact parisiRecursionMean_slope_le hK.continuous.measurable hK.isBigO_one_add_abs
    (strictMono_of_deriv_pos (hF.pos θ hθ)).monotone (hF.abs_deriv_le θ hθ) hh.measurable hC hs
      1 ζ δ a b c hab hbc

/-- One step of the recursion preserves the conditions on the functions. -/
private theorem MovesConvexly.step (hJ : IsOpen J) (hF : MovesConvexly J D D₂ L C f H)
    (hζ : 0 ≤ ζ 0) (δ : ℕ → ℝ) :
    MovesConvexly J D (D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range 1, |ζ p|) L C
      (fun θ => parisiRecursion (f θ) 1 ζ δ) fun θ => parisiRecursionMean (f θ) (H θ) 1 ζ δ := by
  have hdr (θ) (hθ : θ ∈ J) := deriv_parisiRecursion (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) 1 ζ δ
  have hbd (θ) (hθ : θ ∈ J) := parisiRecursion_derivative_bounds (hF.diff θ hθ)
    (hF.abs_deriv_le θ hθ) (hF.diff_deriv θ hθ) (hF.abs_le θ hθ) 1 ζ δ
  have hL (θ) (hθ : θ ∈ J) (x) := (hF.absH' θ hθ x).trans (hF.mul_le θ hθ x)
  have hdH (θ) (hθ : θ ∈ J) := hasDerivAt_mean_one (hF.diff θ hθ) (hF.abs_deriv_le θ hθ)
    (hF.diffH θ hθ) (hF.absH θ hθ) (hL θ hθ) ζ δ
  have hS (θ) (hθ : θ ∈ J) (z) := (hF.hasDerivAt_deriv θ hθ z).continuousAt
  refine ⟨fun θ hθ => (hdr θ hθ).1, fun θ hθ => (hdr θ hθ).2.1, fun θ hθ => (hbd θ hθ).2.2.1,
    fun θ hθ x => ?_, fun θ hθ x => (le_abs_self _).trans ((hbd θ hθ).2.2.2 x), fun θ hθ => ?_,
    fun θ hθ x => ?_, fun θ hθ x => ?_, fun θ hθ x => ?_,
    fun θ hθ x => (hdH θ hθ x).differentiableAt, fun θ hθ => ?_,
    fun θ hθ => abs_parisiRecursionMean_le _ (hF.absH θ hθ) 1 ζ δ, fun θ hθ x => ?_,
    fun θ hθ => hF.slope_step hθ (hF.diffH θ hθ).continuous (hF.absH θ hθ) (hF.slopeH θ hθ) ζ δ⟩
  · rw [(hdr θ hθ).2.2]
    exact deriv_mean_one_pos (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) (hF.diff_deriv θ hθ)
      (hF.abs_le θ hθ) (hF.pos θ hθ) hζ δ x
  · rw [(hdr θ hθ).2.2]
    exact continuous_deriv_mean_one (hF.diff θ hθ) (hF.abs_deriv_le θ hθ)
      (hF.diff_deriv θ hθ).continuous (hF.diff_deriv θ hθ) (hF.abs_deriv_le θ hθ) (hF.cont θ hθ)
      (hF.abs_le θ hθ) ζ δ
  · refine (continuousAt_deriv_mean_one_param hJ hθ hF.diff hF.abs_deriv_le hF.hasDerivAt hF.absH
      (hS θ hθ) hF.diff_deriv hF.abs_deriv_le hF.abs_le (hS θ hθ) (hF.contParam θ hθ) ζ δ x).congr
        (eventually_of_mem (hJ.mem_nhds hθ) fun η hη => ?_)
    exact congrArg (fun F => deriv F x) (hdr η hη).2.2.symm
  · exact hasDerivAt_step_param hJ hθ hF.diff hF.abs_deriv_le hF.hasDerivAt hF.absH ζ δ x
  · rw [(hdH θ hθ x).deriv]
    exact (hasDerivAt_mean_one_param hJ hθ hF.diff hF.abs_deriv_le hF.hasDerivAt hF.absH
      (fun η _ => measurable_deriv (f η)) hF.abs_deriv_le hL hF.hasDerivAt_deriv ζ δ
      x).congr_of_eventuallyEq
        (eventually_of_mem (hJ.mem_nhds hθ) fun η hη => congrFun (hdr η hη).2.2 x)
  · exact continuous_deriv_mean_one (hF.diff θ hθ) (hF.abs_deriv_le θ hθ)
      (hF.diff_deriv θ hθ).continuous (hF.diffH θ hθ) (hF.absH θ hθ) (hF.contH θ hθ) (hL θ hθ) ζ δ
  · rw [(hdr θ hθ).2.2]
    exact abs_deriv_mean_one_le (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) (hF.diff_deriv θ hθ)
      (hF.diffH θ hθ) (hF.absH θ hθ) (hF.absH' θ hθ) (hF.abs_le θ hθ) (hL θ hθ) ζ δ x

/-- One step of the recursion preserves the conditions on the observables. -/
private theorem IncreasesAtFixedSlope.step (hJ : IsOpen J)
    (hA : IncreasesAtFixedSlope J D₂ L C' f H A A') (hF : MovesConvexly J D D₂ L C f H)
    (hCC : C ≤ C') (hζ : 0 ≤ ζ 0) (δ : ℕ → ℝ) :
    ∃ C₃ A₃, C ≤ C₃ ∧ IncreasesAtFixedSlope J (D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range 1, |ζ p|) L C₃
      (fun θ => parisiRecursion (f θ) 1 ζ δ) (fun θ => parisiRecursionMean (f θ) (H θ) 1 ζ δ)
      (fun θ => parisiRecursionMean (f θ) (A θ) 1 ζ δ) A₃ := by
  have hdr (θ) (hθ : θ ∈ J) :=
    (deriv_parisiRecursion (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) 1 ζ δ).2.2
  have hL (θ) (hθ : θ ∈ J) (x) := (hA.absA' θ hθ x).trans (hF.mul_le θ hθ x)
  have hmH (θ) (hθ : θ ∈ J) := (hF.diffH θ hθ).continuous.measurable
  have hmA (θ) (hθ : θ ∈ J) := (hA.diffA θ hθ).continuous.measurable
  have hdA (θ) (hθ : θ ∈ J) := hasDerivAt_mean_one (hF.diff θ hθ) (hF.abs_deriv_le θ hθ)
    (hA.diffA θ hθ) (hA.absA θ hθ) (hL θ hθ) ζ δ
  have hmul {u v : ℝ → ℝ} (hu : ∀ x, |u x| ≤ C') (hv : ∀ x, |v x| ≤ C) (x : ℝ) :
      |u x * v x| ≤ C' * C := by
    rw [abs_mul]
    exact mul_le_mul (hu x) (hv x) (abs_nonneg _) ((abs_nonneg _).trans (hu x))
  have hC₃ (θ) (hθ : θ ∈ J) : C' ≤ C' + |ζ 0| * |C' * C + C' * C| :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨C' + |ζ 0| * |C' * C + C' * C|, fun θ x => parisiRecursionMean (f θ) (A' θ) 1 ζ δ x +
      ζ 0 * (parisiRecursionMean (f θ) (fun z => A θ z * H θ z) 1 ζ δ x -
        parisiRecursionMean (f θ) (A θ) 1 ζ δ x * parisiRecursionMean (f θ) (H θ) 1 ζ δ x),
    hCC.trans (le_add_of_nonneg_right (by positivity)),
    fun θ hθ x => (hdA θ hθ x).differentiableAt,
    fun θ hθ x => (abs_parisiRecursionMean_le _ (hA.absA θ hθ) 1 ζ δ x).trans (hC₃ θ hθ),
    fun θ hθ x => ?_, fun θ hθ => hF.slope_step hθ (hA.diffA θ hθ).continuous (hA.absA θ hθ)
      (hA.slopeA θ hθ) ζ δ, fun θ hθ => hasDerivAt_mean_one_param hJ hθ hF.diff hF.abs_deriv_le
        hF.hasDerivAt hF.absH hmA hA.absA hA.absA'' hA.hasDerivAtA ζ δ,
    fun θ hθ => continuousAt_deriv_mean_one_param hJ hθ hF.diff hF.abs_deriv_le hF.hasDerivAt
      hF.absH (fun z => (hF.hasDerivAt_deriv θ hθ z).continuousAt) hA.diffA hA.absA hL
      (fun z => (hA.hasDerivAtA θ hθ z).continuousAt) (hA.contParamA θ hθ) ζ δ,
    fun θ hθ => ?_, fun θ hθ x => ?_, fun θ hθ x => ?_⟩
  · rw [hdr θ hθ]
    exact abs_deriv_mean_one_le (hF.diff θ hθ) (hF.abs_deriv_le θ hθ) (hF.diff_deriv θ hθ)
      (hA.diffA θ hθ) (hA.absA θ hθ) (hA.absA' θ hθ) (hF.abs_le θ hθ) (hL θ hθ) ζ δ x
  · have hm := (hF.diff θ hθ).continuous.measurable
    have h1 := measurable_parisiRecursionMean hm (hA.measA θ hθ) 1 ζ δ
    have h2 := measurable_parisiRecursionMean hm ((hmA θ hθ).mul (hmH θ hθ)) 1 ζ δ
    have h3 := measurable_parisiRecursionMean hm (hmA θ hθ) 1 ζ δ
    have h4 := measurable_parisiRecursionMean hm (hmH θ hθ) 1 ζ δ
    exact h1.add ((h2.sub (h3.mul h4)).const_mul (ζ 0))
  · refine (abs_add_le _ _).trans (add_le_add
      (abs_parisiRecursionMean_le _ (hA.absA'' θ hθ) 1 ζ δ x) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (((abs_sub _ _).trans (add_le_add ?_ ?_)).trans (le_abs_self _))
          (abs_nonneg _))))
    · exact abs_parisiRecursionMean_le _ (hmul (hA.absA θ hθ) (hF.absH θ hθ)) 1 ζ δ x
    · exact hmul (abs_parisiRecursionMean_le _ (hA.absA θ hθ) 1 ζ δ)
        (abs_parisiRecursionMean_le _ (hF.absH θ hθ) 1 ζ δ) x
  · rw [hdr θ hθ]
    exact hA.ineq_step hF hCC hζ δ hθ x

/-- The recursion preserves the conditions. -/
private theorem IncreasesAtFixedSlope.recursion (hJ : IsOpen J)
    (hF : MovesConvexly J D D₂ L C f H) (hA : IncreasesAtFixedSlope J D₂ L C' f H A A')
    (hCC : C ≤ C') : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) → ∃ D₃ C₃ A₃,
      MovesConvexly J D D₃ L C (fun θ => parisiRecursion (f θ) r ζ δ)
        (fun θ => parisiRecursionMean (f θ) (H θ) r ζ δ) ∧ C ≤ C₃ ∧
      IncreasesAtFixedSlope J D₃ L C₃ (fun θ => parisiRecursion (f θ) r ζ δ)
        (fun θ => parisiRecursionMean (f θ) (H θ) r ζ δ)
        (fun θ => parisiRecursionMean (f θ) (A θ) r ζ δ) A₃
  | 0, _, _, _ => ⟨D₂, C', A', hF, hCC, hA⟩
  | r + 1, ζ, δ, hζ => by
    obtain ⟨D₃, C₃, A₃, h1, h2, h3⟩ := hA.recursion hJ hF hCC r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) fun p hp => hζ _ (by omega)
    obtain ⟨C₄, A₄, h4, h5⟩ := h3.step hJ h1 h2 (hζ 0 r.succ_pos) δ
    exact ⟨_, C₄, A₄, h1.step hJ (hζ 0 r.succ_pos) δ, h4, h5⟩

/-- The mean of the observable does not decrease at a fixed slope. -/
private theorem IncreasesAtFixedSlope.le_of_slope_eq
    (hA' : IncreasesAtFixedSlope J D₂ L C' f H A A') (hF : MovesConvexly J D D₂ L C f H)
    {u v m : ℝ} (huv : u ≤ v) (hJ : Ioo u v ⊆ J)
    {X : ℝ → ℝ} (hX : ∀ θ ∈ Icc u v, deriv (f θ) (X θ) = m)
    (hS : ∀ θ ∈ Icc u v, StrictMono (deriv (f θ)))
    (hSc : ∀ x, ContinuousOn (fun θ => deriv (f θ) x) (Icc u v))
    (hA : ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) (Icc u v ×ˢ univ)) : A u (X u) ≤ A v (X v) := by
  refine le_of_level_curve (S := fun θ => deriv (f θ))
    (a := fun θ x => deriv (A θ) x / deriv (deriv (f θ)) x) huv hX hS hSc hA
    (fun θ hθ => hF.hasDerivAt_deriv θ (hJ hθ)) (fun θ hθ => hA'.hasDerivAtA θ (hJ hθ))
    (fun θ hθ x => (hA'.contParamA θ (hJ hθ) x).div₀ (hF.contParam θ (hJ hθ) x)
      (hF.pos θ (hJ hθ) x).ne') (fun θ hθ x y => ?_) fun θ hθ x => ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (hF.pos θ (hJ hθ) x), mul_comm (A θ y - A θ x)]
    exact deriv_mul_sub_le_of_slope_le (hF.diff_deriv θ (hJ hθ)) (hA'.diffA θ (hJ hθ))
      (hA'.slopeA θ (hJ hθ)) x y
  · rw [div_mul_eq_mul_div, div_le_iff₀ (hF.pos θ (hJ hθ) x), mul_comm (A' θ x)]
    exact hA'.ineq θ (hJ hθ) x

section TwoLevels

/-- The function at the second of two levels. -/
local notation "U₁(" g ", " ζ ", " δ ")" =>
  parisiRecursion g (2 - 1) (fun q => ζ (1 + q)) (fun q => δ (1 + q))

/-- The second moment at the second of two levels, as a function of the starting point: it is
differentiable, and its derivative is at most `2 D` times the derivative of the slope. -/
private theorem secondMoment_two_levels (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 1) (δ : ℕ → ℝ) :
    (∀ x, HasDerivAt (parisiDerivSecondMoment g 2 ζ δ 1)
      (parisiRecursionMean U₁(g, ζ, δ) (deriv fun z => deriv U₁(g, ζ, δ) z ^ 2) 1 ζ δ x +
        ζ 0 * (parisiRecursionMean U₁(g, ζ, δ)
            (fun z => deriv U₁(g, ζ, δ) z * deriv U₁(g, ζ, δ) z ^ 2) 1 ζ δ x -
          parisiRecursionMean U₁(g, ζ, δ) (deriv U₁(g, ζ, δ)) 1 ζ δ x *
            parisiRecursionMean U₁(g, ζ, δ) (fun z => deriv U₁(g, ζ, δ) z ^ 2) 1 ζ δ x)) x) ∧
      ∀ x, |deriv (parisiDerivSecondMoment g 2 ζ δ 1) x| ≤
        2 * D * deriv (deriv (parisiRecursion g 2 ζ δ)) x := by
  obtain ⟨u1, u2, u3, u4⟩ := parisiRecursion_derivative_bounds hg hD hg' hD₂ (2 - 1)
    (fun q => ζ (1 + q)) fun q => δ (1 + q)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hpos (x : ℝ) : 0 < deriv (deriv U₁(g, ζ, δ)) x := by
    rw [(deriv_parisiRecursion hg hD (2 - 1) _ _).2.2]
    exact deriv_mean_one_pos hg hD hg' hD₂ h0 hζ _ x
  have hsq (z : ℝ) : deriv (fun z => deriv U₁(g, ζ, δ) z ^ 2) z =
      2 * deriv U₁(g, ζ, δ) z * deriv (deriv U₁(g, ζ, δ)) z := by
    simpa using ((u3 z).hasDerivAt.fun_pow 2).deriv
  have hd : Differentiable ℝ fun z => deriv U₁(g, ζ, δ) z ^ 2 := u3.pow 2
  have hb (z : ℝ) : |deriv U₁(g, ζ, δ) z ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (u2 z) 2
  have hL (z : ℝ) : |deriv (fun z => deriv U₁(g, ζ, δ) z ^ 2) z| ≤
      2 * D * deriv (deriv U₁(g, ζ, δ)) z := by
    have h2 : |deriv (deriv U₁(g, ζ, δ)) z| = deriv (deriv U₁(g, ζ, δ)) z := abs_of_pos (hpos z)
    rw [hsq, abs_mul, abs_mul, abs_two]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (u2 z) two_pos.le) (hpos z).le
  have hL' (z : ℝ) := (hL z).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (u4 z)) (by positivity : 0 ≤ 2 * D))
  refine ⟨hasDerivAt_mean_one u1 u2 hd hb hL' ζ δ, fun x => ?_⟩
  have h := abs_deriv_mean_one_le u1 u2 u3 hd hb hL u4 hL' ζ δ x
  rwa [← (deriv_parisiRecursion u1 u2 1 ζ δ).2.2, ← parisiRecursion_add_levels] at h

/-- The slope of two levels has a positive derivative. -/
private theorem deriv_deriv_two_levels_pos (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 0) (hζ1 : 0 ≤ ζ 1) (δ : ℕ → ℝ) (x : ℝ) :
    0 < deriv (deriv (parisiRecursion g 2 ζ δ)) x := by
  obtain ⟨u1, u2, u3, u4⟩ := parisiRecursion_derivative_bounds hg hD hg' hD₂ (2 - 1)
    (fun q => ζ (1 + q)) fun q => δ (1 + q)
  have h := deriv_mean_one_pos u1 u2 u3 u4 (fun x => by
    rw [(deriv_parisiRecursion hg hD (2 - 1) _ _).2.2]
    exact deriv_mean_one_pos hg hD hg' hD₂ h0 hζ1 _ x) hζ δ x
  rwa [← (deriv_parisiRecursion u1 u2 1 ζ δ).2.2, ← parisiRecursion_add_levels] at h

/-- The derivative of the second moment in the starting point is continuous in the starting point
and in a parameter of the standard deviations. -/
private theorem continuous_deriv_secondMoment_two_levels (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hg'' : Continuous (deriv (deriv g)))
    (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 1) {δ : ℝ → ℕ → ℝ} (hδ : Continuous δ) :
    Continuous fun z : ℝ × ℝ => deriv (parisiDerivSecondMoment g 2 ζ (δ z.1) 1) z.2 := by
  simp only [fun a x => ((secondMoment_two_levels hg hD hg' hD₂ h0 hζ (δ a)).1 x).deriv]
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  have hδ' : Continuous fun a q => δ a (1 + q) := by fun_prop
  have hb (a : ℝ) := parisiRecursion_derivative_bounds hg hD hg' hD₂ (2 - 1)
    (fun q => ζ (1 + q)) fun q => δ a (1 + q)
  have c0 := continuous_parisiRecursion (F := fun _ : ℝ => g) (hK.continuous.comp continuous_snd)
    (fun _ => hK) (2 - 1) (fun q => ζ (1 + q)) hδ'
  have c1 := continuous_deriv_parisiRecursion hg hD hg'.continuous (2 - 1) (fun q => ζ (1 + q)) hδ'
  have c2 := continuous_deriv_deriv_parisiRecursion hg hD hg' hD₂ hg'' (2 - 1)
    (fun q => ζ (1 + q)) hδ'
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hsq (a z : ℝ) : deriv (fun z => deriv U₁(g, ζ, δ a) z ^ 2) z =
      2 * deriv U₁(g, ζ, δ a) z * deriv (deriv U₁(g, ζ, δ a)) z := by
    simpa using (((hb a).2.2.1 z).hasDerivAt.fun_pow 2).deriv
  have hp (a z : ℝ) : |deriv U₁(g, ζ, δ a) z ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hb a).2.1 z) 2
  have key {G : ℝ → ℝ → ℝ} {C : ℝ} (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2)
      (hC : ∀ a x, |G a x| ≤ C) := continuous_parisiRecursionMean
    (F := fun a => U₁(g, ζ, δ a)) (G := G) c0 (fun a => lipschitzWith_parisiRecursion hK _ _ _) hG
      hC 1 ζ hδ
  have k1 := key (G := fun a => deriv fun z => deriv U₁(g, ζ, δ a) z ^ 2)
    (C := 2 * D * (D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range (2 - 1), |ζ (1 + p)|))
    (by simp only [hsq]; exact (c1.const_mul 2).mul c2) fun a z => by
      rw [hsq, abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hb a).2.1 z) two_pos.le) ((hb a).2.2.2 z)
        (abs_nonneg _) (by positivity)
  have k2 := key (G := fun a z => deriv U₁(g, ζ, δ a) z * deriv U₁(g, ζ, δ a) z ^ 2)
    (C := D * D ^ 2) (c1.mul (c1.pow 2)) fun a z => by
      rw [abs_mul]
      exact mul_le_mul ((hb a).2.1 z) (hp a z) (abs_nonneg _) hD0
  have k3 := key (G := fun a => deriv U₁(g, ζ, δ a)) c1 fun a => (hb a).2.1
  have k4 := key (G := fun a z => deriv U₁(g, ζ, δ a) z ^ 2) (c1.pow 2) hp
  exact k1.add ((k2.sub (k3.mul k4)).const_mul (ζ 0))

/-- If the derivative of two levels in a parameter is a multiple of the second moment, then the
derivative of the slope is the same multiple of the derivative of the second moment. -/
private theorem hasDerivAt_deriv_two_levels (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (hg'' : Continuous (deriv (deriv g))) (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 1)
    (hJ : IsOpen J) {δ : ℝ → ℕ → ℝ} (hδ : Continuous δ) {c : ℝ}
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => parisiRecursion g 2 ζ (δ θ) x)
      (c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x) θ) (hθ : θ ∈ J) (x : ℝ) :
    HasDerivAt (fun θ => deriv (parisiRecursion g 2 ζ (δ θ)) x)
      (c * deriv (parisiDerivSecondMoment g 2 ζ (δ θ) 1) x) θ := by
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ, x), p.1 ∈ J :=
    continuous_fst.continuousAt.eventually (hJ.mem_nhds hθ)
  refine hasDerivAt_of_continuousAt_mixed (V := fun θ => parisiRecursion g 2 ζ (δ θ))
    (H := fun θ x => c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x)
    (H' := fun θ x => c * deriv (parisiDerivSecondMoment g 2 ζ (δ θ) 1) x)
    (hs.mono fun p hp => hd p.1 hp p.2) (.of_forall fun p => ?_) (.of_forall fun w => ?_) ?_
  · have h := (secondMoment_two_levels hg hD hg' hD₂ h0 hζ (δ p.1)).1 p.2
    exact (h.differentiableAt.hasDerivAt).const_mul _
  · exact ((deriv_parisiRecursion hg hD 2 ζ (δ w)).1 x).hasDerivAt
  · exact ((continuous_deriv_secondMoment_two_levels hg hD hg' hD₂ hg'' h0 hζ
      hδ).const_mul _).continuousAt

/-- If the derivative of two levels in a parameter is a nonnegative multiple of the second moment,
then the two levels satisfy the conditions. -/
private theorem movesConvexly_two_levels (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hg'' : Continuous (deriv (deriv g)))
    (h0 : ∀ x, 0 < deriv (deriv g) x) (hζ : 0 ≤ ζ 0) (hζ1 : 0 ≤ ζ 1) (hJ : IsOpen J)
    {δ : ℝ → ℕ → ℝ} (hδ : Continuous δ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ θ ∈ J, ∀ x, HasDerivAt (fun θ => parisiRecursion g 2 ζ (δ θ) x)
      (c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x) θ) :
    MovesConvexly J D (D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range 2, |ζ p|) (c * (2 * D)) (c * D ^ 2)
      (fun θ => parisiRecursion g 2 ζ (δ θ))
      (fun θ x => c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x) := by
  have hbd (θ : ℝ) := parisiRecursion_derivative_bounds hg hD hg' hD₂ 2 ζ (δ θ)
  have hsm (θ : ℝ) := secondMoment_two_levels hg hD hg' hD₂ h0 hζ1 (δ θ)
  have hH (θ x : ℝ) : deriv (fun x => c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x) x =
      c * deriv (parisiDerivSecondMoment g 2 ζ (δ θ) 1) x :=
    (((hsm θ).1 x).differentiableAt.hasDerivAt.const_mul c).deriv
  have cS' : Continuous fun z : ℝ × ℝ => deriv (deriv (parisiRecursion g 2 ζ (δ z.1))) z.2 :=
    continuous_deriv_deriv_parisiRecursion hg hD hg' hD₂ hg'' 2 ζ hδ
  have cρ : Continuous fun z : ℝ × ℝ => deriv (parisiDerivSecondMoment g 2 ζ (δ z.1) 1) z.2 :=
    continuous_deriv_secondMoment_two_levels hg hD hg' hD₂ hg'' h0 hζ1 hδ
  have cS (θ : ℝ) : Continuous (deriv (deriv (parisiRecursion g 2 ζ (δ θ)))) := by
    have h : Continuous fun x : ℝ => (θ, x) := by fun_prop
    simpa only [Function.comp_def] using cS'.comp h
  have cSθ (x : ℝ) : Continuous fun θ => deriv (deriv (parisiRecursion g 2 ζ (δ θ))) x := by
    have h : Continuous fun θ : ℝ => (θ, x) := by fun_prop
    simpa only [Function.comp_def] using cS'.comp h
  have cρ' (θ : ℝ) : Continuous (deriv (parisiDerivSecondMoment g 2 ζ (δ θ) 1)) := by
    have h : Continuous fun x : ℝ => (θ, x) := by fun_prop
    simpa only [Function.comp_def] using cρ.comp h
  refine ⟨fun θ _ => (hbd θ).1, fun θ _ => (hbd θ).2.1, fun θ _ => (hbd θ).2.2.1,
    fun θ _ => deriv_deriv_two_levels_pos hg hD hg' hD₂ h0 hζ hζ1 (δ θ),
    fun θ _ x => (le_abs_self _).trans ((hbd θ).2.2.2 x), fun θ _ => cS θ,
    fun θ _ x => (cSθ x).continuousAt, hd,
    fun θ hθ x => (hasDerivAt_deriv_two_levels hg hD hg' hD₂ hg'' h0 hζ1 hJ hδ hd hθ x).congr_deriv
      (hH θ x).symm, fun θ _ x => ((hsm θ).1 x).differentiableAt.const_mul c, fun θ _ => ?_,
    fun θ _ x => ?_, fun θ _ x => ?_, fun θ _ a b' c' hab hbc => ?_⟩
  · exact ((cρ' θ).const_mul c).congr fun x => (hH θ x).symm
  · rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left (abs_parisiRecursionMean_le _ (fun z => ?_) 1 ζ _ x) hc
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((deriv_parisiRecursion hg hD _ _ _).2.1 z) 2
  · rw [hH, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hsm θ).2 x) hc
  · have h := mul_le_mul_of_nonneg_left (parisiDerivSecondMoment_slope_le hg hD
      (strictMono_of_deriv_pos h0).monotone one_le_two ζ (δ θ) hab hbc) hc
    linarith

end TwoLevels

/-- The constant in the bound of `H'` can be enlarged. -/
private theorem MovesConvexly.mono (hF : MovesConvexly J D D₂ L C f H) {L' : ℝ} (hL : L ≤ L') :
    MovesConvexly J D D₂ L' C f H := by
  refine { hF with absH' := fun θ hθ x => (hF.absH' θ hθ x).trans ?_ }
  exact mul_le_mul_of_nonneg_right hL (hF.pos θ hθ x).le

/-- A convex function of the slope is an observable that satisfies the conditions. The last one is
an equality. -/
private theorem MovesConvexly.exists_increasesAtFixedSlope (hF : MovesConvexly J D D₂ L C f H)
    (hJ : J.Nonempty) (hJ' : IsOpen J) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hφ' : ContDiff ℝ 1 φ) :
    ∃ L' C' A', L ≤ L' ∧ C ≤ C' ∧
      IncreasesAtFixedSlope J D₂ L' C' f H (fun θ x => φ (deriv (f θ) x)) A' := by
  obtain ⟨θ₀, hθ₀⟩ := hJ
  have hφd := hφ'.differentiable one_ne_zero
  have hφc : Continuous (deriv φ) := hφ'.continuous_deriv le_rfl
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D)
    hφ'.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D)
    hφc.continuousOn
  have h1 (θ) (hθ : θ ∈ J) (x : ℝ) := hC₁ _ (_root_.abs_le.1 (hF.abs_deriv_le θ hθ x))
  have h2 (θ) (hθ : θ ∈ J) (x : ℝ) := hC₂ _ (_root_.abs_le.1 (hF.abs_deriv_le θ hθ x))
  simp only [Real.norm_eq_abs] at h1 h2
  have hC₂0 := (abs_nonneg _).trans (h2 θ₀ hθ₀ 0)
  have hA (θ) (hθ : θ ∈ J) (x : ℝ) : HasDerivAt (fun x => φ (deriv (f θ) x))
      (deriv φ (deriv (f θ) x) * deriv (deriv (f θ)) x) x :=
    (hφd _).hasDerivAt.comp x (hF.diff_deriv θ hθ x).hasDerivAt
  refine ⟨max L C₂, max C (max C₁ (C₂ * (L * D₂))),
    fun θ x => deriv φ (deriv (f θ) x) * deriv (H θ) x, le_max_left _ _, le_max_left _ _,
    fun θ hθ x => (hA θ hθ x).differentiableAt,
    fun θ hθ x => (h1 θ hθ x).trans ((le_max_left _ _).trans (le_max_right _ _)), fun θ hθ x => ?_,
    fun θ hθ a b c hab hbc => ?_,
    fun θ hθ x => (hφd _).hasDerivAt.comp θ (hF.hasDerivAt_deriv θ hθ x), fun θ hθ x => ?_,
    fun θ hθ => (hφc.measurable.comp (measurable_deriv _)).mul (measurable_deriv _),
    fun θ hθ x => ?_, fun θ hθ x => ?_⟩
  · rw [(hA θ hθ x).deriv, abs_mul, abs_of_pos (hF.pos θ hθ x)]
    exact mul_le_mul_of_nonneg_right ((h2 θ hθ x).trans (le_max_right _ _)) (hF.pos θ hθ x).le
  · have hm := strictMono_of_deriv_pos (hF.pos θ hθ)
    have h := hφ.slope_mono_adjacent (mem_univ _) (mem_univ _) (hm hab) (hm hbc)
    rw [div_le_div_iff₀ (sub_pos.2 (hm hab)) (sub_pos.2 (hm hbc))] at h
    linarith
  · refine ((hφc.continuousAt.comp (hF.hasDerivAt_deriv θ hθ x).continuousAt).mul
      (hF.contParam θ hθ x)).congr (eventually_of_mem (hJ'.mem_nhds hθ) fun η hη => ?_)
    exact (hA η hη x).deriv.symm
  · rw [abs_mul]
    exact (mul_le_mul (h2 θ hθ x) ((hF.absH' θ hθ x).trans (hF.mul_le θ hθ x)) (abs_nonneg _)
      hC₂0).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [(hA θ hθ x).deriv]
    exact (by ring : _ = _).le

/-- The recursion preserves the conditions on the functions. -/
private theorem MovesConvexly.recursion (hJ : IsOpen J) (hF : MovesConvexly J D D₂ L C f H) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) → ∃ D₃,
      MovesConvexly J D D₃ L C (fun θ => parisiRecursion (f θ) r ζ δ)
        fun θ => parisiRecursionMean (f θ) (H θ) r ζ δ
  | 0, _, _, _ => ⟨D₂, hF⟩
  | r + 1, ζ, δ, hζ => by
    obtain ⟨D₃, h⟩ := hF.recursion hJ r (fun p => ζ (p + 1)) (fun p => δ (p + 1))
      fun p hp => hζ _ (by omega)
    exact ⟨_, h.step hJ (hζ 0 r.succ_pos) δ⟩

/-- A family of functions whose slopes are bounded, strictly increasing and jointly continuous. -/
private structure SlopeFamily (D : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  diff : ∀ θ, Differentiable ℝ (f θ)
  abs_deriv_le : ∀ θ x, |deriv (f θ) x| ≤ D
  mono : ∀ θ, StrictMono (deriv (f θ))
  cont : Continuous fun z : ℝ × ℝ => f z.1 z.2
  contDeriv : Continuous fun z : ℝ × ℝ => deriv (f z.1) z.2

private theorem SlopeFamily.recursion (hf : SlopeFamily D f) (r : ℕ) (ζ : ℕ → ℝ) {δ : ℝ → ℕ → ℝ}
    (hδ : Continuous δ) : SlopeFamily D fun θ => parisiRecursion (f θ) r ζ (δ θ) := by
  have hK (θ) := (hf.diff θ).lipschitzWith_of_abs_deriv_le (hf.abs_deriv_le θ)
  have hd (θ) := deriv_parisiRecursion (hf.diff θ) (hf.abs_deriv_le θ) r ζ (δ θ)
  refine ⟨fun θ => (hd θ).1, fun θ => (hd θ).2.1, fun θ => strictMono_deriv_parisiRecursion
    (hf.diff θ) (hf.abs_deriv_le θ) (hf.mono θ) r ζ (δ θ),
    continuous_parisiRecursion hf.cont hK r ζ hδ, ?_⟩
  exact (continuous_parisiRecursionMean hf.cont hK hf.contDeriv hf.abs_deriv_le r ζ hδ).congr
    fun z => (congrFun (hd z.1).2.2 z.2).symm

private theorem SlopeFamily.range (hf : SlopeFamily D f) (r : ℕ) (ζ : ℕ → ℝ) (δ : ℝ → ℕ → ℝ)
    (θ : ℝ) : range (deriv (parisiRecursion (f θ) r ζ (δ θ))) = range (deriv (f θ)) := by
  refine range_deriv_parisiRecursion (hf.diff θ) (hf.abs_deriv_le θ) (hf.mono θ) ?_ r ζ (δ θ)
  have h : Continuous fun x : ℝ => (θ, x) := by fun_prop
  simpa only [Function.comp_def] using hf.contDeriv.comp h

/-- **The case of three separate blocks** of `m`, `n` and `2` levels, for a family of variances of
the last two levels along which the recursion increases. -/
private theorem mean_comp_deriv_le_of_blocks (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂)
    (hg'' : Continuous (deriv (deriv g))) (h0 : ∀ x, 0 < deriv (deriv g) x) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hφ' : ContDiff ℝ 1 φ) (hζ : 0 ≤ ζ 0) (hζ1 : 0 ≤ ζ 1) {m n : ℕ}
    {ζ₁ ζ₂ δ₁ δ₂ : ℕ → ℝ} (h₁ : ∀ q < n, 0 ≤ ζ₁ q) (h₂ : ∀ q < m, 0 ≤ ζ₂ q) {u v x y c : ℝ}
    {δ : ℝ → ℕ → ℝ} (hδ : Continuous δ) (hc : 0 ≤ c) (huv : u ≤ v)
    (hd : ∀ θ ∈ Ioo u v, ∀ x, HasDerivAt (fun θ => parisiRecursion g 2 ζ (δ θ) x)
      (c * parisiDerivSecondMoment g 2 ζ (δ θ) 1 x) θ)
    (hxy : deriv (parisiRecursion (parisiRecursion (parisiRecursion g 2 ζ (δ u)) n ζ₁ δ₁)
        m ζ₂ δ₂) x =
      deriv (parisiRecursion (parisiRecursion (parisiRecursion g 2 ζ (δ v)) n ζ₁ δ₁) m ζ₂ δ₂) y) :
    parisiRecursionMean (parisiRecursion (parisiRecursion g 2 ζ (δ u)) n ζ₁ δ₁)
        (fun z => φ (deriv (parisiRecursion (parisiRecursion g 2 ζ (δ u)) n ζ₁ δ₁) z)) m ζ₂ δ₂ x ≤
      parisiRecursionMean (parisiRecursion (parisiRecursion g 2 ζ (δ v)) n ζ₁ δ₁)
        (fun z => φ (deriv (parisiRecursion (parisiRecursion g 2 ζ (δ v)) n ζ₁ δ₁) z))
          m ζ₂ δ₂ y := by
  have hS0 : SlopeFamily D fun _ => g := ⟨fun _ => hg, fun _ => hD,
    fun _ => strictMono_of_deriv_pos h0, hg.continuous.comp continuous_snd,
    hg'.continuous.comp continuous_snd⟩
  have hS1 := hS0.recursion 2 ζ hδ
  have hS2 := hS1.recursion n ζ₁ (δ := fun _ => δ₁) continuous_const
  have hS3 := hS2.recursion m ζ₂ (δ := fun _ => δ₂) continuous_const
  rcases huv.eq_or_lt with rfl | huv
  · rw [(hS3.mono u).injective hxy]
  obtain ⟨D₃, hF⟩ := (movesConvexly_two_levels hg hD hg' hD₂ hg'' h0 hζ hζ1 isOpen_Ioo hδ hc
    hd).recursion isOpen_Ioo n ζ₁ δ₁ h₁
  obtain ⟨L', C', A', hL, hC, hA⟩ := hF.exists_increasesAtFixedSlope (nonempty_Ioo.2 huv)
    isOpen_Ioo hφ hφ'
  obtain ⟨D₄, C₄, A₄, hF2, -, hA2⟩ := hA.recursion isOpen_Ioo (hF.mono hL) hC m ζ₂ δ₂ h₂
  have hr (θ : ℝ) := (hS2.range m ζ₂ (fun _ => δ₂) θ).trans
    ((hS1.range n ζ₁ (fun _ => δ₁) θ).trans (hS0.range 2 ζ δ θ))
  have hX (θ : ℝ) := (hr θ).ge ((hr u).le (mem_range_self x))
  choose X hX using hX
  have hXu : X u = x := (hS3.mono u).injective (hX u)
  have hXv : X v = y := (hS3.mono v).injective ((hX v).trans hxy)
  obtain ⟨C₅, hC₅⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D)
    hφ'.continuous.continuousOn
  have h := hA2.le_of_slope_eq hF2 huv.le subset_rfl (fun θ _ => hX θ) (fun θ _ => hS3.mono θ)
    (fun x => ?_) ?_
  · rwa [hXu, hXv] at h
  · have h : Continuous fun θ : ℝ => (θ, x) := by fun_prop
    have h' := hS3.contDeriv.comp h
    simp only [Function.comp_def] at h'
    exact h'.continuousOn
  · exact (continuous_parisiRecursionMean hS2.cont
      (fun θ => (hS2.diff θ).lipschitzWith_of_abs_deriv_le (hS2.abs_deriv_le θ))
      (hφ'.continuous.comp hS2.contDeriv)
      (fun θ x => hC₅ _ (abs_le.1 (hS2.abs_deriv_le θ x))) m ζ₂ continuous_const).continuousOn

/-- Two levels in terms of the variance `-θ` of the first one and the sum `b` of the variances. -/
private theorem two_levels_eq (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D) (ζ δ : ℕ → ℝ)
    {b : ℝ} (hb : δ 0 ^ 2 + δ 1 ^ 2 = b) : parisiRecursion g 2 ζ δ =
      parisiRecursion g 2 ζ fun q => √(if q = 0 then - -δ 0 ^ 2 else b - - -δ 0 ^ 2) := by
  have hK := hg.lipschitzWith_of_abs_deriv_le hD
  have hm := hK.continuous.measurable
  refine parisiRecursion_succ_congr hm hK.isBigO_one_add_abs rfl ?_
    (parisiRecursion_succ_congr hm hK.isBigO_one_add_abs rfl ?_ rfl)
  · rw [ite_eq_left rfl, neg_neg, Real.sq_sqrt (sq_nonneg _)]
  · have h : b - - -δ 0 ^ 2 = δ 1 ^ 2 := by rw [neg_neg, ← hb, add_sub_cancel_left]
    rw [zero_add, ite_eq_right one_ne_zero, h, Real.sq_sqrt (sq_nonneg _)]

/-- The two levels increase in `θ` if the variances are `-θ` and `b + θ`. -/
private theorem hasDerivAt_two_levels_neg (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    (hg' : Differentiable ℝ (deriv g)) (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (ζ : ℕ → ℝ) {b : ℝ}
    (hθ : θ ∈ Ioo (-b) 0) (x : ℝ) :
    HasDerivAt (fun θ => parisiRecursion g 2 ζ (fun q => √(if q = 0 then -θ else b - -θ)) x)
      ((ζ 1 - ζ 0) / 2 * parisiDerivSecondMoment g 2 ζ
        (fun q => √(if q = 0 then -θ else b - -θ)) 1 x) θ := by
  have h := (hasDerivAt_parisiRecursion_two_levels hg hD hg' hD₂ ζ (b := b) (u := -θ)
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ x).scomp θ (hasDerivAt_neg θ)
  refine h.congr_deriv ?_
  rw [smul_eq_mul]
  ring

/-- The case of three separate blocks, for the variances `-θ` and `b + θ` of the last two levels. -/
private theorem mean_comp_deriv_le_of_variances (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hg'' : Continuous (deriv (deriv g)))
    (h0 : ∀ x, 0 < deriv (deriv g) x) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hφ' : ContDiff ℝ 1 φ)
    (hζ : 0 ≤ ζ 0) (hζ1 : ζ 0 ≤ ζ 1) {m n : ℕ} {ζ₁ ζ₂ δ₁ δ₂ : ℕ → ℝ} (h₁ : ∀ q < n, 0 ≤ ζ₁ q)
    (h₂ : ∀ q < m, 0 ≤ ζ₂ q) {b u v x y : ℝ} (hu : -b ≤ u) (huv : u ≤ v) (hv : v ≤ 0)
    {F : ℝ → ℝ → ℝ} (hF : ∀ θ, F θ = parisiRecursion (parisiRecursion g 2 ζ
      fun q => √(if q = 0 then -θ else b - -θ)) n ζ₁ δ₁)
    (hxy : deriv (parisiRecursion (F u) m ζ₂ δ₂) x = deriv (parisiRecursion (F v) m ζ₂ δ₂) y) :
    parisiRecursionMean (F u) (fun z => φ (deriv (F u) z)) m ζ₂ δ₂ x ≤
      parisiRecursionMean (F v) (fun z => φ (deriv (F v) z)) m ζ₂ δ₂ y := by
  have hc : Continuous fun (θ : ℝ) (q : ℕ) => √(if q = 0 then -θ else b - -θ) :=
    continuous_pi fun q => Continuous.sqrt (by split_ifs <;> fun_prop)
  rw [hF, hF] at hxy ⊢
  exact mean_comp_deriv_le_of_blocks (δ := fun θ q => √(if q = 0 then -θ else b - -θ)) hg hD hg'
    hD₂ hg'' h0 hφ hφ' hζ (hζ.trans hζ1) h₁ h₂ hc (div_nonneg (sub_nonneg.2 hζ1) zero_le_two) huv
    (fun θ hθ x => hasDerivAt_two_levels_neg hg hD hg' hD₂ ζ
      ⟨hu.trans_lt hθ.1, hθ.2.trans_le hv⟩ x) hxy

/-- The function at level `p` of the recursion with `r` levels. -/
local notation "U(" f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursion f (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q))

/-- The recursion as a composition of three blocks of `p`, `n` and `2` levels. The first two blocks
have the standard deviations `δ₀`, and `b` is the total variance of the last one. -/
private theorem recursion_eq_blocks (hg : Differentiable ℝ g) (hD : ∀ x, |deriv g x| ≤ D)
    {p n : ℕ} (ζ : ℕ → ℝ) {δ δ₀ : ℕ → ℝ} {b : ℝ} (hδ : ∀ q < p + n, δ q = δ₀ q)
    (hb : δ (p + n) ^ 2 + δ (p + n + 1) ^ 2 = b) :
    U(g, p + n + 2, ζ, δ; p) = parisiRecursion (parisiRecursion g 2 (fun q => ζ (p + n + q))
        fun q => √(if q = 0 then - -δ (p + n) ^ 2 else b - - -δ (p + n) ^ 2)) n
          (fun q => ζ (p + q)) (fun q => δ₀ (p + q)) ∧
      parisiRecursion g (p + n + 2) ζ δ =
        parisiRecursion U(g, p + n + 2, ζ, δ; p) p ζ δ₀ := by
  constructor
  · rw [show p + n + 2 - p = n + 2 by omega, parisiRecursion_add_levels]
    simp only [← add_assoc]
    rw [parisiRecursion_congr _ (fun _ _ => rfl) fun q hq => hδ (p + q) (by omega)]
    exact congrArg (fun F => parisiRecursion F n (fun q => ζ (p + q)) fun q => δ₀ (p + q))
      (two_levels_eq hg hD (fun q => ζ (p + n + q)) (fun q => δ (p + n + q)) hb)
  · rw [parisiRecursion_congr _ (fun _ _ => rfl) fun q hq => (hδ q (by omega)).symm,
      ← parisiRecursion_add_levels, show p + (p + n + 2 - p) = p + n + 2 by omega]

/-- **Moving variance to an earlier level at a fixed slope.** Let the variance of the level `r` be
larger for `δ'` than for `δ`, let the sum of the variances of the levels `r` and `r + 1` be the
same, and let all earlier levels agree. Let the weights be nonnegative, with `ζ r ≤ ζ (r + 1)`. If
the slopes at the starting points `x` and `y` are equal, then the mean of a convex function of the
derivative at a level `p ≤ r` is smaller for `δ'`. -/
theorem parisiRecursionMean_comp_deriv_le_of_deriv_eq (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hg'' : Continuous (deriv (deriv g)))
    (h0 : ∀ x, 0 < deriv (deriv g) x) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hφ' : ContDiff ℝ 1 φ)
    {r p : ℕ} (hp : p ≤ r) (hζ : ∀ q ≤ r, 0 ≤ ζ q) (hζr : ζ r ≤ ζ (r + 1)) {δ δ' : ℕ → ℝ}
    (hδ : ∀ q < r, δ q = δ' q) (hr : δ r ^ 2 ≤ δ' r ^ 2)
    (hs : δ r ^ 2 + δ (r + 1) ^ 2 = δ' r ^ 2 + δ' (r + 1) ^ 2) {x y : ℝ}
    (hxy : deriv (parisiRecursion g (r + 2) ζ δ) x = deriv (parisiRecursion g (r + 2) ζ δ') y) :
    parisiRecursionMean U(g, r + 2, ζ, δ'; p) (fun z => φ (deriv U(g, r + 2, ζ, δ'; p) z))
        p ζ δ' y ≤
      parisiRecursionMean U(g, r + 2, ζ, δ; p) (fun z => φ (deriv U(g, r + 2, ζ, δ; p) z))
        p ζ δ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨h1, h2⟩ := recursion_eq_blocks hg hD ζ hδ hs
  obtain ⟨h3, h4⟩ := recursion_eq_blocks (δ := δ') (δ₀ := δ') hg hD ζ (fun _ _ => rfl) rfl
  rw [h2, h4] at hxy
  rw [parisiRecursionMean_congr (δ := δ) _ _ (fun _ _ => rfl) fun q hq => hδ q (by omega)]
  have h := mean_comp_deriv_le_of_variances (ζ := fun q => ζ (p + n + q)) (m := p) (n := n)
    (ζ₁ := fun q => ζ (p + q)) (ζ₂ := ζ) (δ₁ := fun q => δ' (p + q)) (δ₂ := δ')
    (b := δ' (p + n) ^ 2 + δ' (p + n + 1) ^ 2) (x := y) (y := x) hg hD hg' hD₂ hg'' h0 hφ hφ'
    (hζ _ le_rfl) hζr (fun q hq => hζ _ (by omega)) (fun q hq => hζ q (by omega))
    (neg_le_neg (le_add_of_nonneg_right (sq_nonneg _))) (neg_le_neg hr)
    (neg_nonpos.2 (sq_nonneg _)) (fun _ => rfl)
  rw [← h1, ← h3] at h
  exact h hxy.symm

/-- **Moving variance to an earlier level lowers the second moments at a fixed slope.** This is the
case `φ z = z ^ 2` of `parisiRecursionMean_comp_deriv_le_of_deriv_eq`. -/
theorem parisiDerivSecondMoment_le_of_deriv_eq (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) (hg'' : Continuous (deriv (deriv g)))
    (h0 : ∀ x, 0 < deriv (deriv g) x) {r p : ℕ} (hp : p ≤ r) (hζ : ∀ q ≤ r, 0 ≤ ζ q)
    (hζr : ζ r ≤ ζ (r + 1)) {δ δ' : ℕ → ℝ} (hδ : ∀ q < r, δ q = δ' q) (hr : δ r ^ 2 ≤ δ' r ^ 2)
    (hs : δ r ^ 2 + δ (r + 1) ^ 2 = δ' r ^ 2 + δ' (r + 1) ^ 2) {x y : ℝ}
    (hxy : deriv (parisiRecursion g (r + 2) ζ δ) x = deriv (parisiRecursion g (r + 2) ζ δ') y) :
    parisiDerivSecondMoment g (r + 2) ζ δ' p y ≤ parisiDerivSecondMoment g (r + 2) ζ δ p x := by
  simp only [parisiDerivSecondMoment_def]
  exact parisiRecursionMean_comp_deriv_le_of_deriv_eq hg hD hg' hD₂ hg'' h0
    (even_two.convexOn_pow) (contDiff_id.pow 2) hp hζ hζr hδ hr hs hxy

end SpinGlasses

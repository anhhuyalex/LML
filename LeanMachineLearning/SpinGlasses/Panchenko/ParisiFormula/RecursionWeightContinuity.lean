/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpContinuity

/-!
# Continuity of the recursion in the weights

The value of the recursion, the tilted means and the second moments of the derivatives are jointly
continuous in the weights, in the standard deviations and in the starting point. The weights and the
standard deviations may be `0`. At the weight `0` the step of the recursion is a mean instead of a
logarithm of an exponential mean, so the continuity there is not a consequence of the formula. It
follows from the Lipschitz bound in the weights (`SpinGlasses.abs_parisiRecursion_sub_weight_le`).

## Main results

* `SpinGlasses.continuous_parisiRecursion_weight`: the value.
* `SpinGlasses.continuous_parisiRecursionMean_weight`: the tilted means.
* `SpinGlasses.continuous_parisiDerivSecondMoment_weight`: the second moments of the derivatives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] {F G : P → ℝ → ℝ} {f : ℝ → ℝ}
  {K : ℝ≥0} {C D : ℝ}

/-- **The recursion is continuous in the weights,** in the standard deviations, in the starting
point and in a parameter of the terminal function. The weights are nonnegative, and they may be
`0`. -/
theorem continuous_parisiRecursion_weight (hF : Continuous fun z : P × ℝ => F z.1 z.2)
    (hL : ∀ a, LipschitzWith K (F a)) {r : ℕ} {ζ δ : P → ℕ → ℝ} (hζ : Continuous ζ)
    (h0 : ∀ a, ∀ p < r, 0 ≤ ζ a p) (hδ : Continuous δ) :
    Continuous fun z : P × ℝ => parisiRecursion (F z.1) r (ζ z.1) (δ z.1) z.2 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have h1 := (continuous_parisiRecursion hF hL r (ζ z₀.1) hδ).tendsto z₀
  have h2 : Continuous fun z : P × ℝ =>
      K ^ 2 / 2 * ∑ p ∈ Finset.range r, δ z.1 p ^ 2 * |ζ z.1 p - ζ z₀.1 p| := by fun_prop
  have h3 := squeeze_zero_norm (f := fun z : P × ℝ =>
    parisiRecursion (F z.1) r (ζ z.1) (δ z.1) z.2 -
      parisiRecursion (F z.1) r (ζ z₀.1) (δ z.1) z.2) (fun z => abs_parisiRecursion_sub_weight_le
      (hL z.1) (δ z.1) (h0 z.1) (h0 z₀.1) z.2) (by simpa using h2.tendsto z₀)
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using h3.add h1

/-- **The tilted means are continuous in the weights,** in the standard deviations, in the starting
point and in a parameter of the two functions. The weights are in `[0, 1]`. -/
theorem continuous_parisiRecursionMean_weight (hF : Continuous fun z : P × ℝ => F z.1 z.2)
    (hL : ∀ a, LipschitzWith K (F a)) (hG : Continuous fun z : P × ℝ => G z.1 z.2)
    (hC : ∀ a x, |G a x| ≤ C) : ∀ (r : ℕ) {ζ δ : P → ℕ → ℝ}, Continuous ζ →
      (∀ a, ∀ p < r, ζ a p ∈ Icc (0 : ℝ) 1) → Continuous δ →
      Continuous fun z : P × ℝ => parisiRecursionMean (F z.1) (G z.1) r (ζ z.1) (δ z.1) z.2
  | 0, _, _, _, _, _ => hG
  | r + 1, ζ, δ, hζ, h0, hδ => by
    have hζ' : Continuous fun a p => ζ a (p + 1) := by fun_prop
    have hδ' : Continuous fun a p => δ a (p + 1) := by fun_prop
    have h0' (a : P) (p : ℕ) (hp : p < r) := h0 a (p + 1) (by omega)
    have hU := continuous_parisiRecursion_weight hF hL hζ' (fun a p hp => (h0' a p hp).1) hδ'
    have hUL (a : P) : LipschitzWith K fun x => ζ a 0 *
        parisiRecursion (F a) r (fun p => ζ a (p + 1)) (fun p => δ a (p + 1)) x := by
      refine ((lipschitzWith_smul (ζ a 0)).comp (lipschitzWith_parisiRecursion (hL a) r _ _)).weaken
        (mul_le_of_le_one_left' ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (h0 a 0 r.succ_pos).1]
      exact (h0 a 0 r.succ_pos).2
    simp only [parisiRecursionMean_succ]
    have h := continuous_integral_tilted_gaussianReal (δ := fun a => δ a 0)
      (A := fun a => parisiRecursionMean (F a) (G a) r (fun p => ζ a (p + 1)) fun p => δ a (p + 1))
      ((((continuous_apply 0).comp hζ).comp continuous_fst).mul hU) hUL
      (continuous_parisiRecursionMean_weight hF hL hG hC r hζ' h0' hδ')
      (fun a => abs_parisiRecursionMean_le (F a) (hC a) r _ _) (by fun_prop) 1
    simpa only [one_mul] using h

/-- **The second moments of the derivatives are continuous in the weights** and in the standard
deviations. The weights are in `[0, 1]`. -/
theorem continuous_parisiDerivSecondMoment_weight (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Continuous (deriv f)) {r p : ℕ} (hp : p ≤ r)
    {ζ δ : P → ℕ → ℝ} (hζ : Continuous ζ) (h0 : ∀ a, ∀ q < r, ζ a q ∈ Icc (0 : ℝ) 1)
    (hδ : Continuous δ) (x : ℝ) :
    Continuous fun a => parisiDerivSecondMoment f r (ζ a) (δ a) p x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hder := fun a => deriv_parisiRecursion hf hD (r - p) (fun q => ζ a (p + q))
    fun q => δ a (p + q)
  have hζp : Continuous fun a q => ζ a (p + q) := by fun_prop
  have hδp : Continuous fun a q => δ a (p + q) := by fun_prop
  have h0p (a : P) (q : ℕ) (hq : q < r - p) := h0 a (p + q) (by omega)
  have h1 := continuous_parisiRecursion_weight (F := fun _ => f) (hL.continuous.comp continuous_snd)
    (fun _ => hL) hζp (fun a q hq => (h0p a q hq).1) hδp
  have h2 : Continuous fun z : P × ℝ => deriv (parisiRecursion f (r - p) (fun q => ζ z.1 (p + q))
      fun q => δ z.1 (p + q)) z.2 := by
    simp only [fun a => (hder a).2.2]
    exact continuous_parisiRecursionMean_weight (F := fun _ => f) (G := fun _ => deriv f)
      (hL.continuous.comp continuous_snd) (fun _ => hL) (hf'.comp continuous_snd) (fun _ => hD)
      (r - p) hζp h0p hδp
  exact (continuous_parisiRecursionMean_weight (C := D ^ 2)
    (F := fun a => parisiRecursion f (r - p) (fun q => ζ a (p + q)) fun q => δ a (p + q))
    (G := fun a z => deriv (parisiRecursion f (r - p) (fun q => ζ a (p + q))
      fun q => δ a (p + q)) z ^ 2) h1
    (fun a => lipschitzWith_parisiRecursion hL _ _ _) (h2.pow 2)
    (fun a z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hder a).2.1 z) 2) p hζ
      (fun a q hq => h0 a q (by omega)) hδ).comp (by fun_prop : Continuous fun a : P => (a, x))

end SpinGlasses

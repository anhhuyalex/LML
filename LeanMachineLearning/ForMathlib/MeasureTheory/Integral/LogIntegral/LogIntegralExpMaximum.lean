/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The logarithm of the integral of the exponential of a maximum

Let `g s t x` be functions of a parameter `t`, for finitely many indices `s`, whose derivatives in
`t` are bounded by `C`, and let `L t = log ∫ exp (-max_s g s t x)`. The function `L` is Lipschitz,
but not differentiable in general. If `τ x` is an index of the maximum at the parameter `t`, then
the function `H z = log ∫ exp (-g (τ x) z x)`, with a fixed index at every point `x`, lies above `L`
and is equal to `L` at `t`. It is differentiable at `t`.

## Main results

* `MeasureTheory.hasDerivAt_log_integral_exp_neg`: the derivative of `log ∫ exp (-g z x)`.
* `MeasureTheory.lipschitzWith_log_integral_exp_neg_sup`: the function `L` is Lipschitz.
* `MeasureTheory.exists_hasDerivAt_log_integral_exp_neg_sup`: the function `H`.
-/

public section

open Filter Finset Real Set Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

/-- If `g t x` vanishes at `t = 0` and its derivative in `t` is bounded by `C`, then `|g t x|` is at
most `C |t|`, and `g` is Lipschitz in `t`. -/
private lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hC : ∀ t, |f' t| ≤ C) (s t : ℝ) : |f s - f t| ≤ C * |s - t| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hd z).hasDerivWithinAt) (fun z _ ↦ hC z) (mem_univ t) (mem_univ s)

/-- **The derivative of `log ∫ exp (-g t x)` in the parameter `t`.** -/
theorem hasDerivAt_log_integral_exp_neg {g g' : ℝ → α → ℝ} {C : ℝ} (hgm : ∀ t, Measurable (g t))
    (hgm' : ∀ t, Measurable (g' t)) (hg0 : ∀ x, g 0 x = 0)
    (hd : ∀ t x, HasDerivAt (fun t ↦ g t x) (g' t x) t) (hC : ∀ t x, |g' t x| ≤ C) (t : ℝ) :
    HasDerivAt (fun t ↦ log (∫ x, exp (-g t x) ∂ν))
      ((∫ x, exp (-g t x) * -g' t x ∂ν) / ∫ x, exp (-g t x) ∂ν) t := by
  have hgb (s : ℝ) (x : α) : |-g s x| ≤ C * |s| := by
    simpa [hg0] using abs_sub_le_of_hasDerivAt (fun t ↦ hd t x) (fun t ↦ hC t x) s 0
  have hi (s : ℝ) : Integrable (fun x ↦ exp (-g s x)) ν :=
    .of_bound (hgm s).neg.exp.aestronglyMeasurable (exp (C * |s|)) (.of_forall fun x ↦ by
      rw [norm_of_nonneg (exp_nonneg _)]
      exact exp_le_exp.2 ((le_abs_self _).trans (hgb s x)))
  refine HasDerivAt.log ?_ (integral_exp_pos (hi t)).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦
    exp (C * (|t| + 1)) * C) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s ↦ (hgm s).neg.exp.aestronglyMeasurable) (hi t)
    ((hgm t).neg.exp.mul (hgm' t).neg).aestronglyMeasurable (.of_forall fun x s hs ↦ ?_)
    (integrable_const _) (.of_forall fun x s _ ↦ (hd s x).neg.exp)).2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s x)
  have hst : |s| ≤ |t| + 1 := by
    have h1 : |s - t| < 1 := by simpa [dist_eq] using hs
    linarith [abs_sub_abs_le_abs_sub s t]
  rw [norm_mul, norm_of_nonneg (exp_nonneg _), norm_neg, norm_eq_abs]
  exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans ((hgb s x).trans
    (mul_le_mul_of_nonneg_left hst hC0)))) (hC s x) (abs_nonneg _) (exp_nonneg _)

variable {S : Type*} [Fintype S] [Nonempty S] {g g' : S → ℝ → α → ℝ} {C : ℝ}

/-- **The function `log ∫ exp (-max_s g s t x)` is Lipschitz** in the parameter `t`, if the
derivatives of the functions `g s` in `t` are bounded. -/
theorem lipschitzWith_log_integral_exp_neg_sup {C : NNReal} (hgm : ∀ s t, Measurable (g s t))
    (hg0 : ∀ s x, g s 0 x = 0) (hd : ∀ s t x, HasDerivAt (fun t ↦ g s t x) (g' s t x) t)
    (hC : ∀ s t x, |g' s t x| ≤ C) :
    LipschitzWith C fun t ↦ log (∫ x, exp (-Function.max fun s ↦ g s t x) ∂ν) := by
  have hle (t z : ℝ) (x : α) : (Function.max fun s ↦ g s t x) ≤
      (Function.max fun s ↦ g s z x) + C * |t - z| := by
    rw [← argmax_spec fun s ↦ g s t x]
    have h1 := (le_abs_self _).trans (abs_sub_le_of_hasDerivAt
      (fun u ↦ hd (argmax fun s ↦ g s t x) u x) (fun u ↦ hC (argmax fun s ↦ g s t x) u x) t z)
    linarith [Function.le_max (fun s ↦ g s z x) (argmax fun s ↦ g s t x)]
  have hb (t : ℝ) (x : α) : |Function.max fun s ↦ g s t x| ≤ C * |t| := by
    rw [← argmax_spec fun s ↦ g s t x]
    simpa [hg0] using abs_sub_le_of_hasDerivAt
      (fun u ↦ hd (argmax fun s ↦ g s t x) u x) (fun u ↦ hC (argmax fun s ↦ g s t x) u x) t 0
  have hi (t : ℝ) : Integrable (fun x ↦ exp (-Function.max fun s ↦ g s t x)) ν :=
    .of_bound ((measurable_max.comp (Measurable.of_eval fun s ↦ hgm s t)).neg.exp
      |>.aestronglyMeasurable) (exp (C * |t|)) (.of_forall fun x ↦ by
        rw [norm_of_nonneg (exp_nonneg _)]
        exact exp_le_exp.2 ((neg_le_abs _).trans (hb t x)))
  refine LipschitzWith.of_le_add_mul C fun t z ↦ ?_
  refine log_integral_exp_le_log_integral_exp_add (hi t) (hi z) (.of_forall fun x ↦ ?_)
  have := hle z t x
  rw [dist_eq, abs_sub_comm]
  linarith

/-- **A differentiable function which touches `log ∫ exp (-max_s g s z x)` from above** at a given
parameter `t`. Its derivative at `t` is the mean of `-g' (τ x) t x` under the normalized density
`exp (-g (τ x) t x)`, where `τ x` is an index of the maximum at the parameter `t`. -/
theorem exists_hasDerivAt_log_integral_exp_neg_sup [MeasurableSpace S] [MeasurableSingletonClass S]
    (hgm : ∀ s t, Measurable (g s t)) (hgm' : ∀ s t, Measurable (g' s t))
    (hg0 : ∀ s x, g s 0 x = 0) (hd : ∀ s t x, HasDerivAt (fun t ↦ g s t x) (g' s t x) t)
    (hC : ∀ s t x, |g' s t x| ≤ C) (t : ℝ) :
    ∃ H : ℝ → ℝ, H t = log (∫ x, exp (-Function.max fun s ↦ g s t x) ∂ν) ∧
      (∀ z, log (∫ x, exp (-Function.max fun s ↦ g s z x) ∂ν) ≤ H z) ∧
      HasDerivAt H ((∫ x, exp (-Function.max fun s ↦ g s t x) *
        -g' (argmax fun s ↦ g s t x) t x ∂ν) /
          ∫ x, exp (-Function.max fun s ↦ g s t x) ∂ν) t := by
  have hτ : Measurable fun x ↦ argmax fun s ↦ g s t x :=
    measurable_argmax.comp (Measurable.of_eval fun s ↦ hgm s t)
  have hsel {k : S → α → ℝ} (hk : ∀ s, Measurable (k s)) :
      Measurable fun x ↦ k (argmax fun s ↦ g s t x) x :=
    (measurable_from_prod_countable_left (f := fun p : α × S ↦ k p.2 p.1) hk).comp
      (measurable_id.prodMk hτ)
  have hb {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (h' : ∀ t, |f' t| ≤ C) (h0 : f 0 = 0)
      (z : ℝ) : |f z| ≤ C * |z| := by simpa [h0] using abs_sub_le_of_hasDerivAt h h' z 0
  have hi {k : α → ℝ} {B : ℝ} (hk : Measurable k) (hB : ∀ x, |k x| ≤ B) :
      Integrable (fun x ↦ exp (-k x)) ν :=
    .of_bound hk.neg.exp.aestronglyMeasurable (exp B) (.of_forall fun x ↦ by
      rw [norm_of_nonneg (exp_nonneg _)]
      exact exp_le_exp.2 ((neg_le_abs _).trans (hB x)))
  have hder := hasDerivAt_log_integral_exp_neg (ν := ν)
    (g := fun z x ↦ g (argmax fun s ↦ g s t x) z x)
    (g' := fun z x ↦ g' (argmax fun s ↦ g s t x) z x)
    (fun z ↦ hsel fun s ↦ hgm s z) (fun z ↦ hsel fun s ↦ hgm' s z) (fun x ↦ hg0 _ x)
    (fun z x ↦ hd _ z x) (fun z x ↦ hC _ z x) t
  simp only [argmax_spec (f := fun s ↦ g s t _)] at hder
  refine ⟨_, by simp only [argmax_spec (f := fun s ↦ g s t _)], fun z ↦ ?_, hder⟩
  have h1 : Integrable (fun x ↦ exp (-Function.max fun s ↦ g s z x)) ν :=
    hi (measurable_max.comp (Measurable.of_eval fun s ↦ hgm s z)) fun x ↦ by
      rw [← argmax_spec fun s ↦ g s z x]
      exact hb (fun t ↦ hd _ t x) (fun t ↦ hC _ t x) (hg0 _ x) z
  refine log_le_log (integral_exp_pos h1) (integral_mono h1
    (hi (hsel fun s ↦ hgm s z) fun x ↦ hb (fun t ↦ hd _ t x) (fun t ↦ hC _ t x) (hg0 _ x) z)
      fun x ↦ exp_le_exp.2 (neg_le_neg ?_))
  exact Function.le_max (fun s ↦ g s z x) _

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Second moments of the derivative for a measurable family of terminal functions

Let `f θ` be terminal functions that depend measurably on a parameter `θ`. The second moments of
the derivative along the recursion are then measurable functions of `θ`, for finitely many levels
and for a weight function. For a weight function they are also continuous in the time, so they are
jointly measurable in the parameter and the time.

## Main results

* `SpinGlasses.measurable_parisiDerivSecondMoment_left`: finitely many levels.
* `SpinGlasses.exists_measurable_eq_integral_parisiDerivSecondMomentOfWeight`: the
  integral over `[0, s]` for a weight function is jointly measurable in `θ` and `s`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {f A : Θ → ℝ → ℝ} {D D₂ T : ℝ} {w : ℝ → ℝ}

/-- **The tilted mean of a jointly measurable family** is jointly measurable in the parameter and
the starting point. -/
theorem measurable_uncurry_parisiRecursionMean (hf : Measurable (Function.uncurry f))
    (hA : Measurable (Function.uncurry A)) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ),
      Measurable (Function.uncurry fun θ => parisiRecursionMean (f θ) (A θ) r ζ δ)
  | 0, _, _ => hA
  | r + 1, ζ, δ => by
    have hs : Measurable fun p : (Θ × ℝ) × ℝ => (p.1.1, p.1.2 + δ 0 * p.2) := by fun_prop
    have h1 := (measurable_uncurry_parisiRecursionMean hf hA r (fun p => ζ (p + 1))
      fun p => δ (p + 1)).comp hs
    have h2 := ((measurable_uncurry_parisiRecursion hf r (fun p => ζ (p + 1))
      fun p => δ (p + 1)).comp hs).const_mul (ζ 0) |>.exp
    have h3 : Measurable fun p : Θ × ℝ => ∫ y, Real.exp (ζ 0 * parisiRecursion (f p.1) r
        (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (p.2 + δ 0 * y)) ∂gaussianReal 0 1 :=
      h2.stronglyMeasurable.integral_prod_right'.measurable
    have h4 := ((h2.div (h3.comp measurable_fst)).mul h1).stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 1)
    convert h4.measurable using 1
    funext p
    simp only [Function.uncurry, parisiRecursionMean_succ, integral_tilted, smul_eq_mul]
    rfl

/-- The derivatives of a jointly measurable family of differentiable functions are jointly
measurable. -/
theorem measurable_uncurry_deriv (hf : Measurable (Function.uncurry f))
    (hd : ∀ θ, Differentiable ℝ (f θ)) : Measurable (Function.uncurry fun θ => deriv (f θ)) := by
  refine (stronglyMeasurable_of_hasDerivAt_param (x := (0 : ℝ))
    (G := fun (p : Θ × ℝ) s => f p.1 (p.2 + s)) (fun p => ?_) fun s => ?_).measurable
  · have h := (hd p.1 (p.2 + 0)).hasDerivAt.comp_const_add p.2 0
    rwa [add_zero] at h
  · exact (hf.comp (by fun_prop : Measurable fun p : Θ × ℝ => (p.1, p.2 + s))).stronglyMeasurable

/-- **The second moments of the derivative are measurable functions of the parameter,** for finitely
many levels. -/
theorem measurable_parisiDerivSecondMoment_left (hm : Measurable (Function.uncurry f))
    (hf : ∀ θ, Differentiable ℝ (f θ)) (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (r : ℕ) (ζ δ : ℕ → ℝ)
    (p : ℕ) (x : ℝ) : Measurable fun θ => parisiDerivSecondMoment (f θ) r ζ δ p x := by
  have h1 := measurable_uncurry_parisiRecursion hm (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  have h2 := measurable_uncurry_deriv h1 fun θ => (deriv_parisiRecursion (hf θ) (hD θ) _ _ _).1
  exact (measurable_uncurry_parisiRecursionMean h1 (A := fun θ z => deriv (parisiRecursion (f θ)
    (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)) z ^ 2) (h2.pow_const 2) p ζ δ).comp
      (measurable_prodMk_right (y := x))

variable (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
  (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
  (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂) (hw : MonotoneOn w (Icc 0 T))
  (hw01 : MapsTo w (Icc 0 T) (Icc 0 1))
include hm hf hD hf' hD₂ hw hw01

/-- The second moments of the derivative for a weight function are jointly measurable in the
parameter and the time. The time is projected to `[0, T]`. -/
theorem measurable_uncurry_parisiDerivSecondMomentOfWeight (hT : 0 ≤ T) :
    Measurable (Function.uncurry fun (θ : Θ) (t : ℝ) =>
      parisiDerivSecondMomentOfWeight (f θ) T w (projIcc 0 T hT t)) := by
  have h1 (θ : Θ) : Continuous fun t : ℝ =>
      parisiDerivSecondMomentOfWeight (f θ) T w (projIcc 0 T hT t) :=
    (continuousOn_parisiDerivSecondMomentOfWeight (hf θ) (hD θ) (hf' θ) (hD₂ θ) hw
      hw01).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun t => (projIcc 0 T hT t).property
  have h2 (t : ℝ) (ht : t ∈ Icc 0 T) :
      Measurable fun θ => parisiDerivSecondMomentOfWeight (f θ) T w t :=
    measurable_of_tendsto_metrizable
      (fun N => measurable_parisiDerivSecondMoment_left hm hf hD _ _ _ _ 0)
      (tendsto_pi_nhds.2 fun θ => tendsto_parisiDerivSecondMomentOfWeight (hf θ) (hD θ) (hf' θ)
        (hD₂ θ) hw hw01 ht)
  have h3 : StronglyMeasurable (Function.uncurry fun (t : ℝ) (θ : Θ) =>
      parisiDerivSecondMomentOfWeight (f θ) T w (projIcc 0 T hT t)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h1
      fun t => (h2 _ (projIcc 0 T hT t).property).stronglyMeasurable
  exact (measurable_swap_iff (f := Function.uncurry fun (θ : Θ) (t : ℝ) =>
    parisiDerivSecondMomentOfWeight (f θ) T w (projIcc 0 T hT t))).1 h3.measurable

/-- **The integral of the second moments** over `[0, s]` is jointly measurable in the parameter and
in `s`, up to its values for `s` outside of `[0, T]`. -/
theorem exists_measurable_eq_integral_parisiDerivSecondMomentOfWeight :
    ∃ J : Θ × ℝ → ℝ, Measurable J ∧ ∀ θ, ∀ s ∈ Icc 0 T,
      J (θ, s) = ∫ t in 0..s, parisiDerivSecondMomentOfWeight (f θ) T w t := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, measurable_const, fun θ s hs => absurd (hs.1.trans hs.2) hT.not_ge⟩
  have h1 := (measurable_uncurry_parisiDerivSecondMomentOfWeight hm hf hD hf' hD₂ hw hw01 hT).comp
    (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ => (p.1.1, p.2))
  have hS : MeasurableSet {p : (Θ × ℝ) × ℝ | p.2 ∈ Ioc 0 p.1.2} :=
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  refine ⟨_, ((h1.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable,
    fun θ s hs => ?_⟩
  rw [intervalIntegral.integral_of_le hs.1, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  by_cases ht : t ∈ Ioc 0 s
  · rw [indicator_of_mem ht, indicator_of_mem (by exact ht)]
    simp only [Function.comp_apply, Function.uncurry]
    rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.trans hs.2⟩]
  · rw [indicator_of_notMem ht, indicator_of_notMem (by exact ht)]

end SpinGlasses

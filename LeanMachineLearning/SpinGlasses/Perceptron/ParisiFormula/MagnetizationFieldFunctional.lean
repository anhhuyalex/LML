/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MonotoneAlongLevelCurve
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SaddleEnvelope
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionConvexityInSlope
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalConcavity
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OrderedVariationConcavity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathFirstVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondVariation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldSecondMomentOrder
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv

/-!
# The field functional of the Ising perceptron at a fixed magnetization

An external field `e` moves the starting point of the recursion of `log cosh` from `0` to `e`. This
gives the field functional `ℓ e`. It is not concave in the path `h` for `e ≠ 0`. This file fixes the
magnetization `m ∈ (-1, 1)` instead of the field and studies
`G m h = inf_e (ℓ e h - e m)`. The infimum is attained at the field where the slope of the recursion
is `m`, and `G m` is concave in `h`. For `m = 0` this is the field functional without field.

The first variation of `G m` is the one of `ℓ e` at the minimizing field. At a fixed slope the
second moments decrease if a later value of the path increases, and they increase if all the values
increase by the same number. So the general concavity result for ordered second moments applies.

## Main declarations

* `SpinGlasses.isingFieldFunctionalWithField`: the field functional with an external field.
* `SpinGlasses.magnetizationField`: the field with the magnetization `m`.
* `SpinGlasses.magnetizationFieldFunctional`: the field functional at the magnetization `m`.
* `SpinGlasses.concaveOn_magnetizationFieldFunctional`,
  `SpinGlasses.continuousOn_magnetizationFieldFunctional`: concavity and continuity in `m`.
* `SpinGlasses.isOrderedStepPathVariation_magnetizationFieldFunctional`: its first variation and
  the order of the second moments.
* `SpinGlasses.magnetizationFieldFunctional_concave_segment`: concavity.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 3.5 (the case without
  field).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {k : ℕ} {ζ h h' : ℕ → ℝ} {e m T : ℝ}

/-- The standard deviations of the levels of the path `h`. -/
local notation "dev[" h "]" => fun p : ℕ => √(h (p + 1) - h p)

/-- The recursion of `log cosh` along the path `h`, as a function of the starting point. -/
local notation "U[" k ", " ζ ", " h "]" =>
  parisiRecursion (fun x : ℝ => Real.log (Real.cosh x)) k ζ (fun p : ℕ => √(h (p + 1) - h p))

/-- The second moment at the level `p` for the recursion of `log cosh` started at `e`. -/
local notation "ρ[" k ", " ζ ", " h ", " p ", " e "]" =>
  parisiDerivSecondMoment (fun x : ℝ => Real.log (Real.cosh x)) k ζ
    (fun q : ℕ => √(h (q + 1) - h q)) p e

private theorem log_cosh_bounds :
    Differentiable ℝ (fun x : ℝ => Real.log (Real.cosh x)) ∧
      (∀ x, |deriv (fun x : ℝ => Real.log (Real.cosh x)) x| ≤ 1) ∧
      Differentiable ℝ (deriv fun x : ℝ => Real.log (Real.cosh x)) ∧
      (∀ x, |deriv (deriv fun x : ℝ => Real.log (Real.cosh x)) x| ≤ 1) ∧
      Continuous (deriv (deriv fun x : ℝ => Real.log (Real.cosh x))) ∧
      (∀ x, 0 < deriv (deriv fun x : ℝ => Real.log (Real.cosh x)) x) ∧
      StrictMono (deriv fun x : ℝ => Real.log (Real.cosh x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have e2 : deriv (deriv fun x : ℝ => Real.log (Real.cosh x)) = fun x => 1 / Real.cosh x ^ 2 := by
    rw [Real.deriv_log_cosh]
    exact funext Real.deriv_tanh
  refine ⟨h1, h2, h3, h4, ?_, fun x => ?_, ?_⟩
  · rw [e2]
    exact continuous_const.div (Real.continuous_cosh.pow 2) fun x =>
      (pow_pos (Real.cosh_pos x) 2).ne'
  · rw [e2]
    exact one_div_pos.2 (pow_pos (Real.cosh_pos x) 2)
  · rw [Real.deriv_log_cosh]
    exact Real.tanh_strictMono

/-! ### The field functional with an external field -/

/-- **The field functional with the external field** `e`: the recursion of `log cosh` along the path
`h`, started at `e`, minus `h k / 2`. -/
noncomputable def isingFieldFunctionalWithField (k : ℕ) (ζ h : ℕ → ℝ) (e : ℝ) : ℝ :=
  U[k, ζ, h] e - h k / 2

theorem isingFieldFunctionalWithField_def (k : ℕ) (ζ h : ℕ → ℝ) (e : ℝ) :
    isingFieldFunctionalWithField k ζ h e = U[k, ζ, h] e - h k / 2 := rfl

/-- Without field this is the field functional. -/
theorem isingFieldFunctionalWithField_zero (hh : IsStepPath k ζ h) :
    isingFieldFunctionalWithField k ζ h 0 = isingFieldFunctional k ζ h :=
  (isingFieldFunctional_eq_parisiRecursion_sub hh).symm

/-- The field functional with a field as the recursion of a step path with any total variance
`T ≥ h k`. -/
theorem isingFieldFunctionalWithField_eq_stepPathRecursion (hh : IsStepPath k ζ h) (hT : h k ≤ T)
    (e : ℝ) : isingFieldFunctionalWithField k ζ h e =
      stepPathRecursion (fun x => Real.log (Real.cosh (x + e)) - T / 2) T k ζ h := by
  have hL := Real.lipschitzWith_log_cosh
  have e1 (x : ℝ) : Real.log (∫ y, Real.exp (Real.log (Real.cosh (x + √(T - h k) * y + e)) - T / 2)
      ∂gaussianReal 0 1) = Real.log (Real.cosh (x + e)) + -(h k / 2) := by
    simp only [add_right_comm x _ e, ← sub_eq_add_neg]
    exact log_integral_exp_log_cosh_sub hT (x + e)
  have e2 := parisiRecursion_comp_add_const (fun x => Real.log (Real.cosh x) + -(h k / 2)) e k ζ
    dev[h]
  rw [stepPathRecursion_eq_parisiRecursion _ T hh]
  simp only [e1]
  rw [e2]
  simp only [parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs, zero_add,
    isingFieldFunctionalWithField_def, sub_eq_add_neg]

/-- The second moments of the recursion of a step path with a field do not depend on the total
variance `T`. -/
theorem stepPathDerivSecondMoment_log_cosh_add_sub (hh : IsStepPath k ζ h) {p : ℕ} (hp : p ≤ k)
    (T e : ℝ) :
    stepPathDerivSecondMoment (fun x => Real.log (Real.cosh (x + e)) - T / 2) T k ζ h p =
      ρ[k, ζ, h, p, e] := by
  have e1 := parisiDerivSecondMoment_comp_add_const (fun x => Real.log (Real.cosh x) - T / 2) e
    (k + 1) ζ (fun p => √(Function.update h (k + 1) T (p + 1) - h p)) p 0
  rw [stepPathDerivSecondMoment_def, e1, zero_add,
    parisiDerivSecondMoment_log_cosh_sub _ _ hh.weight_last hp]
  refine congrFun (parisiDerivSecondMoment_congr _ hp (fun _ _ => rfl) fun q hq => ?_) e
  rw [Function.update_of_ne (by omega)]

private theorem log_cosh_add_sub_bounds (e c : ℝ) :
    Differentiable ℝ (fun x => Real.log (Real.cosh (x + e)) - c) ∧
      (∀ x, |deriv (fun x => Real.log (Real.cosh (x + e)) - c) x| ≤ 1) ∧
      Differentiable ℝ (deriv fun x => Real.log (Real.cosh (x + e)) - c) ∧
      ∀ x, |deriv (deriv fun x => Real.log (Real.cosh (x + e)) - c) x| ≤ 1 := by
  obtain ⟨g1, g2, g3, g4⟩ := log_cosh_sub_const_derivative_bounds c
  have hd : (deriv fun x => Real.log (Real.cosh (x + e)) - c) =
      fun x => deriv (fun x => Real.log (Real.cosh x) - c) (x + e) :=
    funext fun x => deriv_comp_add_const (fun x => Real.log (Real.cosh x) - c) e x
  have ha : Differentiable ℝ fun x : ℝ => x + e := differentiable_id.add_const e
  refine ⟨g1.comp ha, fun x => ?_, ?_, fun x => ?_⟩
  · rw [hd]
    exact g2 (x + e)
  · rw [hd]
    exact g3.comp ha
  · rw [hd, deriv_comp_add_const]
    exact g4 (x + e)

/-- **The first variation of the field functional with a field** along the segment between two step
paths with the same partition. -/
theorem hasDerivWithinAt_isingFieldFunctionalWithField_segment (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (e : ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun a => isingFieldFunctionalWithField k ζ (fun p => h p + a * (h' p - h p)) e)
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        ρ[k, ζ, (fun q => h q + a * (h' q - h q)), (p + 1), e]) / 2) (Icc 0 1) a := by
  have hT : ∀ {b : ℝ}, b ∈ Icc (0 : ℝ) 1 → h k + b * (h' k - h k) ≤ max (h k) (h' k) := by
    intro b hb
    have h1 : h k ≤ max (h k) (h' k) := le_max_left _ _
    have h2 : h' k ≤ max (h k) (h' k) := le_max_right _ _
    nlinarith [hb.1, hb.2, mul_le_mul_of_nonneg_left h2 hb.1,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hb.2)]
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_add_sub_bounds e (max (h k) (h' k) / 2)
  refine ((hasDerivWithinAt_stepPathRecursion_segment h1 h2 h3 h4 hh hh' (le_max_left _ _)
    (le_max_right _ _) ha).congr (fun b hb => ?_) ?_).congr_deriv ?_
  · exact isingFieldFunctionalWithField_eq_stepPathRecursion (hh.segment hh' hb) (hT hb) e
  · exact isingFieldFunctionalWithField_eq_stepPathRecursion (hh.segment hh' ha) (hT ha) e
  · refine congrArg (fun s => -s / 2) (Finset.sum_congr rfl fun p hp => ?_)
    rw [stepPathDerivSecondMoment_log_cosh_add_sub (hh.segment hh' ha) (Finset.mem_range.1 hp)]

/-! ### The field with a given magnetization -/

/-- **The field with the magnetization** `m`: the starting point at which the slope of the recursion
is `m`. It is meaningful for `m ∈ (-1, 1)`. -/
noncomputable def magnetizationField (k : ℕ) (ζ h : ℕ → ℝ) (m : ℝ) : ℝ :=
  Function.invFun (deriv U[k, ζ, h]) m

theorem magnetizationField_def (k : ℕ) (ζ h : ℕ → ℝ) (m : ℝ) :
    magnetizationField k ζ h m = Function.invFun (deriv U[k, ζ, h]) m := rfl

/-- The slope of the recursion is strictly increasing in the starting point. -/
theorem strictMono_deriv_parisiRecursion_log_cosh (k : ℕ) (ζ δ : ℕ → ℝ) :
    StrictMono (deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ δ)) := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := log_cosh_bounds
  exact strictMono_deriv_parisiRecursion h1 h2 h7 k ζ δ

/-- The slope of the recursion takes exactly the values in `(-1, 1)`. -/
theorem range_deriv_parisiRecursion_log_cosh (k : ℕ) (ζ δ : ℕ → ℝ) :
    range (deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ δ)) = Ioo (-1) 1 := by
  obtain ⟨h1, h2, h3, -, -, -, h7⟩ := log_cosh_bounds
  rw [range_deriv_parisiRecursion h1 h2 h7 h3.continuous, Real.deriv_log_cosh, ← image_univ,
    Real.tanh_bijOn.image_eq]

/-- At the field with the magnetization `m` the slope is `m`. -/
theorem deriv_parisiRecursion_magnetizationField (k : ℕ) (ζ h : ℕ → ℝ) (hm : m ∈ Ioo (-1) 1) :
    deriv U[k, ζ, h] (magnetizationField k ζ h m) = m :=
  Function.invFun_eq (show m ∈ range (deriv U[k, ζ, h]) by
    rwa [range_deriv_parisiRecursion_log_cosh])

/-- The field with the magnetization that belongs to the field `e` is `e`. -/
theorem magnetizationField_deriv (k : ℕ) (ζ h : ℕ → ℝ) (e : ℝ) :
    magnetizationField k ζ h (deriv U[k, ζ, h] e) = e :=
  Function.leftInverse_invFun (strictMono_deriv_parisiRecursion_log_cosh k ζ _).injective e

/-- Without magnetization the field is `0`. -/
theorem magnetizationField_zero (k : ℕ) (ζ h : ℕ → ℝ) : magnetizationField k ζ h 0 = 0 := by
  have h0 : deriv U[k, ζ, h] 0 = 0 :=
    (parisiRecursion_neg (fun x => by simp only [Real.cosh_neg]) k ζ _).deriv.map_zero
  have := magnetizationField_deriv k ζ h 0
  rwa [h0] at this

/-- The field with the magnetization `m` depends continuously on the point of a segment of paths. -/
theorem continuous_magnetizationField_segment (k : ℕ) (ζ h h' : ℕ → ℝ) (hm : m ∈ Ioo (-1) 1) :
    Continuous fun a : ℝ => magnetizationField k ζ (fun p => h p + a * (h' p - h p)) m := by
  obtain ⟨h1, h2, h3, -⟩ := log_cosh_bounds
  rw [← continuousOn_univ]
  refine continuousOn_level_curve
    (S := fun a => deriv U[k, ζ, (fun p => h p + a * (h' p - h p))]) (m := m)
    (fun a _ => deriv_parisiRecursion_magnetizationField k ζ
      (fun p => h p + a * (h' p - h p)) hm)
    (fun a _ => strictMono_deriv_parisiRecursion_log_cosh k ζ _) fun x => ?_
  have hδ : Continuous fun a : ℝ => fun p => √(h (p + 1) + a * (h' (p + 1) - h (p + 1)) -
      (h p + a * (h' p - h p))) := by fun_prop
  exact ((continuous_deriv_parisiRecursion h1 h2 h3.continuous k ζ hδ).comp
    (continuous_id.prodMk continuous_const : Continuous fun a : ℝ => (a, x))).continuousOn

/-! ### The field functional at a given magnetization -/

/-- **The field functional at the magnetization** `m`: `inf_e (ℓ e h - e m)`. -/
noncomputable def magnetizationFieldFunctional (k : ℕ) (ζ h : ℕ → ℝ) (m : ℝ) : ℝ :=
  ⨅ e, (isingFieldFunctionalWithField k ζ h e - e * m)

theorem magnetizationFieldFunctional_def (k : ℕ) (ζ h : ℕ → ℝ) (m : ℝ) :
    magnetizationFieldFunctional k ζ h m = ⨅ e, (isingFieldFunctionalWithField k ζ h e - e * m) :=
  rfl

/-- The infimum is attained at the field with the magnetization `m`. -/
theorem isingFieldFunctionalWithField_magnetizationField_le (k : ℕ) (ζ h : ℕ → ℝ)
    (hm : m ∈ Ioo (-1) 1) (e : ℝ) :
    isingFieldFunctionalWithField k ζ h (magnetizationField k ζ h m) -
      magnetizationField k ζ h m * m ≤ isingFieldFunctionalWithField k ζ h e - e * m := by
  obtain ⟨h1, h2, -⟩ := log_cosh_bounds
  have hd := (deriv_parisiRecursion h1 h2 k ζ dev[h]).1
  have hc : ConvexOn ℝ univ U[k, ζ, h] :=
    (strictMono_deriv_parisiRecursion_log_cosh k ζ _).monotone.convexOn_univ_of_deriv hd
  have hm' := deriv_parisiRecursion_magnetizationField k ζ h hm
  simp only [isingFieldFunctionalWithField_def]
  set e₀ := magnetizationField k ζ h m
  rcases lt_trichotomy e₀ e with hlt | rfl | hlt
  · have := hc.deriv_le_slope (mem_univ e₀) (mem_univ e) hlt (hd e₀)
    rw [hm', slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · exact le_rfl
  · have := hc.slope_le_deriv (mem_univ e) (mem_univ e₀) hlt (hd e₀)
    rw [hm', slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
    linarith

theorem magnetizationFieldFunctional_eq (k : ℕ) (ζ h : ℕ → ℝ) (hm : m ∈ Ioo (-1) 1) :
    magnetizationFieldFunctional k ζ h m =
      isingFieldFunctionalWithField k ζ h (magnetizationField k ζ h m) -
        magnetizationField k ζ h m * m :=
  have hmin := isingFieldFunctionalWithField_magnetizationField_le k ζ h hm
  le_antisymm (ciInf_le ⟨_, forall_mem_range.2 hmin⟩ _) (le_ciInf hmin)

/-- `G m h ≤ ℓ e h - e m` for every field `e`. -/
theorem magnetizationFieldFunctional_le (k : ℕ) (ζ h : ℕ → ℝ) (hm : m ∈ Ioo (-1) 1) (e : ℝ) :
    magnetizationFieldFunctional k ζ h m ≤ isingFieldFunctionalWithField k ζ h e - e * m :=
  (magnetizationFieldFunctional_eq k ζ h hm).trans_le
    (isingFieldFunctionalWithField_magnetizationField_le k ζ h hm e)

/-- **The field functional is concave in the magnetization** `m ∈ (-1, 1)`, at a fixed path, as an
infimum of affine functions. -/
theorem concaveOn_magnetizationFieldFunctional (k : ℕ) (ζ h : ℕ → ℝ) :
    ConcaveOn ℝ (Ioo (-1) 1) (magnetizationFieldFunctional k ζ h) := by
  refine ⟨convex_Ioo _ _, fun m hm m' hm' a b ha hb hab => ?_⟩
  have hmem := convex_Ioo (-1 : ℝ) 1 hm hm' ha hb hab
  set e := magnetizationField k ζ h (a • m + b • m') with he
  rw [magnetizationFieldFunctional_eq k ζ h hmem, ← he]
  have h1 := mul_le_mul_of_nonneg_left (magnetizationFieldFunctional_le k ζ h hm e) ha
  have h2 := mul_le_mul_of_nonneg_left (magnetizationFieldFunctional_le k ζ h hm' e) hb
  simp only [smul_eq_mul]
  refine (add_le_add h1 h2).trans_eq ?_
  linear_combination isingFieldFunctionalWithField k ζ h e * hab

/-- The field functional is continuous in the magnetization `m ∈ (-1, 1)`, at a fixed path. -/
theorem continuousOn_magnetizationFieldFunctional (k : ℕ) (ζ h : ℕ → ℝ) :
    ContinuousOn (magnetizationFieldFunctional k ζ h) (Ioo (-1) 1) :=
  (concaveOn_magnetizationFieldFunctional k ζ h).continuousOn isOpen_Ioo

/-- Without magnetization this is the field functional. -/
theorem magnetizationFieldFunctional_zero (hh : IsStepPath k ζ h) :
    magnetizationFieldFunctional k ζ h 0 = isingFieldFunctional k ζ h := by
  rw [magnetizationFieldFunctional_eq k ζ h ⟨by norm_num, one_pos⟩, magnetizationField_zero,
    isingFieldFunctionalWithField_zero hh]
  simp

/-- The field functional with the field `e` is at least `|e| - log 2 - h k / 2`. -/
theorem abs_sub_le_isingFieldFunctionalWithField (hh : IsStepPath k ζ h) (e : ℝ) :
    |e| - Real.log 2 - h k / 2 ≤ isingFieldFunctionalWithField k ζ h e := by
  have hL := Real.lipschitzWith_log_cosh
  have hc : ConvexOn ℝ univ fun x : ℝ => Real.log (Real.cosh x) :=
    log_cosh_bounds.2.2.2.2.2.2.monotone.convexOn_univ_of_deriv log_cosh_bounds.1
  have h1 := le_parisiRecursion_of_convexOn hL.continuous.measurable hL.isBigO_one_add_abs hc
    (r := k) (ζ := ζ) dev[h] (fun p hp => hh.weight_nonneg hp.le) e
  have h2 := Real.abs_le_log_two_mul_cosh e
  rw [Real.log_mul two_ne_zero (Real.cosh_pos e).ne'] at h2
  rw [isingFieldFunctionalWithField_def]
  linarith

/-- **The field with a given magnetization is bounded** if the last value of the path is bounded. -/
theorem abs_magnetizationField_le (hh : IsStepPath k ζ h) (hm : m ∈ Ioo (-1) 1) :
    |magnetizationField k ζ h m| ≤ (Real.log 2 + h k / 2) / (1 - |m|) := by
  have hm1 : 0 < 1 - |m| := sub_pos.2 (abs_lt.2 hm)
  have h1 := isingFieldFunctionalWithField_magnetizationField_le k ζ h hm 0
  rw [isingFieldFunctionalWithField_zero hh, zero_mul, sub_zero] at h1
  have h2 := abs_sub_le_isingFieldFunctionalWithField hh (magnetizationField k ζ h m)
  have h3 : magnetizationField k ζ h m * m ≤ |magnetizationField k ζ h m| * |m| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  rw [le_div_iff₀ hm1]
  linarith [isingFieldFunctional_nonpos hh]

/-- **The first variation of the field functional at a given magnetization** is the one of the field
functional with the field that gives this magnetization. -/
theorem hasDerivWithinAt_magnetizationFieldFunctional_segment (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hm : m ∈ Ioo (-1) 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun a => magnetizationFieldFunctional k ζ (fun p => h p + a * (h' p - h p)) m)
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        ρ[k, ζ, (fun q => h q + a * (h' q - h q)), (p + 1),
          (magnetizationField k ζ (fun q => h q + a * (h' q - h q)) m)]) / 2) (Icc 0 1) a := by
  obtain ⟨h1, h2, h3, -⟩ := log_cosh_bounds
  have hL := Real.lipschitzWith_log_cosh
  set x : ℝ → ℝ := fun a => magnetizationField k ζ (fun p => h p + a * (h' p - h p)) m with hx_def
  set D : ℝ → ℝ → ℝ := fun a e => -(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
    (h' (p + 1) - h (p + 1)) * ρ[k, ζ, (fun q => h q + a * (h' q - h q)), (p + 1), e]) / 2
    with hD_def
  have hx : Continuous x := continuous_magnetizationField_segment k ζ h h' hm
  have hδ : Continuous fun z : ℝ × ℝ => fun p => √(h (p + 1) + z.1 * (h' (p + 1) - h (p + 1)) -
      (h p + z.1 * (h' p - h p))) := by fun_prop
  have hD : Continuous fun z : ℝ × ℝ => D z.1 z.2 :=
    ((continuous_finsetSum _ fun p _ => (continuous_parisiDerivSecondMoment h1 h2 h3.continuous k ζ
      hδ (p + 1) continuous_snd).const_mul _).neg).div_const 2
  have hF : Continuous fun a => isingFieldFunctionalWithField k ζ
      (fun p => h p + a * (h' p - h p)) (x a) - x a * m := by
    have hU := continuous_parisiRecursion (F := fun _ : ℝ × ℝ => fun x => Real.log (Real.cosh x))
      (hL.continuous.comp continuous_snd) (fun _ => hL) k ζ hδ
    have hz : Continuous fun a => ((a, x a), x a) := (continuous_id.prodMk hx).prodMk hx
    exact ((hU.comp hz).sub (by fun_prop)).sub (hx.mul_const m)
  simp only [fun a => magnetizationFieldFunctional_eq k ζ (fun p => h p + a * (h' p - h p)) hm]
  refine hasDerivWithinAt_Icc_of_continuous_derivative one_pos _ (fun a => D a (x a))
    hF.continuousOn (hD.comp (continuous_id.prodMk hx)).continuousOn (fun b hb => ?_) a ha
  refine hasDerivAt_saddle_envelope (Y := Unit)
    (G := fun a e _ => isingFieldFunctionalWithField k ζ (fun p => h p + a * (h' p - h p)) e -
      e * m) (G' := fun a e _ => D a e) (S := univ) (T := univ) (x := x) (y := fun _ => ())
    (U := Ioo 0 1) (Ux := univ) (Uy := univ) (Ioo_mem_nhds hb.1 hb.2) Filter.univ_mem
    Filter.univ_mem (fun _ _ => ⟨trivial, trivial⟩)
    (fun a _ e _ => isingFieldFunctionalWithField_magnetizationField_le k ζ _ hm e)
    (fun _ _ _ _ => le_rfl) hx.continuousAt continuousAt_const (fun c hc u _ _ _ => ?_)
    (hD.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
  exact ((hasDerivWithinAt_isingFieldFunctionalWithField_segment hh hh' u
    (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)).sub_const (u * m)

/-! ### The order of the second moments at a given magnetization -/

/-- A last level with the weight `1` adds a constant to the recursion of `log cosh`. -/
private theorem deriv_parisiRecursion_log_cosh_succ (hζ : ζ k = 1) (δ : ℕ → ℝ) :
    deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) (k + 1) ζ δ) =
      deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ δ) := by
  have hL := Real.lipschitzWith_log_cosh
  have e1 : parisiRecursion (fun x => Real.log (Real.cosh x)) 1 (fun q => ζ (k + q))
      (fun q => δ (k + q)) = fun x => Real.log (Real.cosh x) + δ k ^ 2 / 2 := by
    funext x
    have := log_integral_exp_log_cosh_add_const_gaussianReal x (δ k) 0
    simp only [add_zero] at this
    simp only [parisiRecursion_succ, parisiRecursion_zero, add_zero, hζ, logMeanExp_one, this]
  rw [parisiRecursion_add_levels _ 1 k, e1]
  refine (congrArg deriv (funext
    (parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs _ k ζ δ))).trans ?_
  exact funext fun x => deriv_add_const _

/-- The recursion with the extended path of total variance `T` has the slopes and the second moments
of the recursion without the last level. -/
private theorem extended_path (hh : IsStepPath k ζ h) (T : ℝ) :
    deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) (k + 1) ζ
        fun p => √(Function.update h (k + 1) T (p + 1) - h p)) = deriv U[k, ζ, h] ∧
      ∀ p ≤ k, parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) (k + 1) ζ
        (fun p => √(Function.update h (k + 1) T (p + 1) - h p)) p = fun x => ρ[k, ζ, h, p, x] := by
  have hd : ∀ q < k, √(Function.update h (k + 1) T (q + 1) - h q) = √(h (q + 1) - h q) :=
    fun q hq => by rw [Function.update_of_ne (by omega)]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [deriv_parisiRecursion_log_cosh_succ hh.weight_last,
      parisiRecursion_congr _ (fun _ _ => rfl) hd]
  · have e1 := parisiDerivSecondMoment_log_cosh_sub (k := k) 0
      (fun p => √(Function.update h (k + 1) T (p + 1) - h p)) hh.weight_last hp
    simp only [sub_zero] at e1
    rw [e1]
    exact parisiDerivSecondMoment_congr _ hp (fun _ _ => rfl) hd

/-- **At a given magnetization, the second moments decrease if a later value of the path
increases.** -/
theorem magnetizationField_secondMoment_le_of_eq_off (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hm : m ∈ Ioo (-1) 1) {j p : ℕ} (hjk : j ≤ k)
    (heq : ∀ i, i ≠ j → h' i = h i) (hle : h j ≤ h' j) (hp : p < j) :
    ρ[k, ζ, h', p, (magnetizationField k ζ h' m)] ≤
      ρ[k, ζ, h, p, (magnetizationField k ζ h m)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := log_cosh_bounds
  have hT : h k ≤ h' k := by
    rcases eq_or_ne k j with rfl | hk
    exacts [hle, (heq k hk).ge]
  have e1 := extended_path hh (h' k)
  have e2 := extended_path hh' (h' k)
  have key := parisiDerivSecondMoment_le_of_eq_off_of_deriv_eq h1 h2 h3 h4 h5 h6 hh hh' le_rfl hjk
    heq hle hp (x := magnetizationField k ζ h m) (y := magnetizationField k ζ h' m) (by
      rw [e1.1, e2.1, deriv_parisiRecursion_magnetizationField k ζ h hm,
        deriv_parisiRecursion_magnetizationField k ζ h' hm])
  rwa [e1.2 p (by omega), e2.2 p (by omega)] at key

/-- **At a given magnetization, the second moments increase if all the values of the path increase
by the same number.** This fails at a given field. -/
theorem magnetizationField_secondMoment_le_of_add_const (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hm : m ∈ Ioo (-1) 1) {a : ℝ} (ha : 0 ≤ a)
    (heq : ∀ i < k, h' (i + 1) = h (i + 1) + a) {p : ℕ} (hp : p < k) :
    ρ[k, ζ, h, (p + 1), (magnetizationField k ζ h m)] ≤
      ρ[k, ζ, h', (p + 1), (magnetizationField k ζ h' m)] := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := log_cosh_bounds
  obtain ⟨r, rfl⟩ : ∃ r, k = 1 + r := ⟨k - 1, by omega⟩
  rw [add_comm p 1]
  refine parisiDerivSecondMoment_le_of_first_variance_of_deriv_eq h1 h2 h7 (by omega) ζ ?_
    (fun q hq => ?_) (by
      rw [deriv_parisiRecursion_magnetizationField (1 + r) ζ h hm,
        deriv_parisiRecursion_magnetizationField (1 + r) ζ h' hm])
  · have h0 := hh.value_le_succ (p := 0) (by omega)
    have h0' := hh'.value_le_succ (p := 0) (by omega)
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    linarith [hh.value_zero, hh'.value_zero, heq 0 (by omega)]
  · rw [show 1 + q = q + 1 by omega, heq (q + 1) (by omega), heq q (by omega)]
    simp only [add_sub_add_right_eq_sub]

/-- **The field functional at a given magnetization** has ordered second moments. -/
theorem isOrderedStepPathVariation_magnetizationFieldFunctional (k : ℕ) (ζ : ℕ → ℝ)
    (K : ℝ) (hm : m ∈ Ioo (-1) 1) :
    IsOrderedStepPathVariation k ζ K (fun h => magnetizationFieldFunctional k ζ h m)
      fun h p => ρ[k, ζ, h, p, (magnetizationField k ζ h m)] where
  hasDerivWithinAt_segment hh hh' _ _ _ ha :=
    hasDerivWithinAt_magnetizationFieldFunctional_segment hh hh' hm ha
  exists_bound := ⟨1, fun h _ _ p _ => by
    obtain ⟨h1, h2, -⟩ := log_cosh_bounds
    rw [abs_of_nonneg (parisiDerivSecondMoment_nonneg _ _ _ _ _ _)]
    exact (parisiDerivSecondMoment_le h1 h2 _ _ _ _ _).trans_eq (one_pow 2)⟩
  le_of_eq_off hh hh' _ _ _ hjk heq hle hp :=
    magnetizationField_secondMoment_le_of_eq_off hh hh' hm hjk heq hle hp
  le_of_add_const hh hh' _ _ ha heq _ hp :=
    magnetizationField_secondMoment_le_of_add_const hh hh' hm ha heq hp

/-- **The field functional at a given magnetization is concave** along the segment between two step
paths with the same partition. -/
theorem magnetizationFieldFunctional_concave_segment (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') (hm : m ∈ Ioo (-1) 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) * magnetizationFieldFunctional k ζ h m + a * magnetizationFieldFunctional k ζ h' m ≤
      magnetizationFieldFunctional k ζ (fun p => h p + a * (h' p - h p)) m :=
  (isOrderedStepPathVariation_magnetizationFieldFunctional k ζ (2 * max (h k) (h' k)) hm
    ).concave_segment hh hh' (by gcongr; exact le_max_left _ _)
      (by gcongr; exact le_max_right _ _) ha

/-- **The supporting inequality at a given magnetization.** -/
theorem magnetizationFieldFunctional_le_sub_sum (hh : IsStepPath k ζ h) (hh' : IsStepPath k ζ h')
    (hm : m ∈ Ioo (-1) 1) :
    magnetizationFieldFunctional k ζ h' m ≤ magnetizationFieldFunctional k ζ h m -
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        ρ[k, ζ, h, (p + 1), (magnetizationField k ζ h m)]) / 2 :=
  (isOrderedStepPathVariation_magnetizationFieldFunctional k ζ (2 * max (h k) (h' k)) hm
    ).le_sub_sum hh hh' (by gcongr; exact le_max_left _ _) (by gcongr; exact le_max_right _ _)

end SpinGlasses

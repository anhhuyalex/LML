/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBound
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Two-sided moment bounds from one-sided drops

Let `f` be a function of independent variables. If the squares of the decreases of `f` under the
resampling of single variables have a sum of at most `V`, then the inequality of Efron and Stein
gives `Var f ≤ 𝔼 V`. This file proves the corresponding bound for all moments of order `q ≥ 2`, for
both signs of `f - 𝔼 f`: no bound for the sum of the squared increases is needed, because each
single decrease is at most `√V`.

## Main results

* `ProbabilityTheory.eLpNorm_sub_integral_sq_le_of_sum_sq_max_le`:
  `‖f - 𝔼 f‖_q ^ 2 ≤ 11 q² ‖V‖_{q / 2}`.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Oxford University Press (2013),
  Theorems 15.5 and 15.7, for the two one-sided bounds.
-/

public section

open MeasureTheory Function
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, X i) → ℝ} {q : ℝ}

/-- The norm of the square root. -/
private theorem eLpNorm_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℝ}
    (hVm : AEMeasurable V μ) (hV0 : ∀ x, 0 ≤ V x) (hq : 0 < q) :
    eLpNorm (fun x => √(V x)) (ENNReal.ofReal q) μ ^ 2 =
      eLpNorm V (ENNReal.ofReal (q / 2)) μ := by
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (q / 2)) (μ := μ) (fun x => √(V x))
    hVm.sqrt.aestronglyMeasurable two_pos
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ q two_ne_zero, ENNReal.rpow_ofNat] at h
  rw [← h]
  refine congrArg (eLpNorm · _ μ) (funext fun x => ?_)
  rw [Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hV0 x)]

/-- **Two-sided moments from one-sided drops.** Let `f` be a function of independent variables, and
let the sum of the squares of the decreases of `f`, if the variable `x i` is replaced by `y i`, be
at most `V x` for all `x` and `y`. Then `‖f - 𝔼 f‖_q ^ 2 ≤ 11 q² ‖V‖_{q / 2}` for all real
`q ≥ 2`. -/
theorem eLpNorm_sub_integral_sq_le_of_sum_sq_max_le (hf : Measurable f)
    (hVm : AEMeasurable V (Measure.pi P))
    (h : ∀ x y : ∀ i, X i, ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ V x) (hq : 2 ≤ q) :
    eLpNorm (fun x => f x - ∫ y, f y ∂Measure.pi P) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (11 * q ^ 2) * eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P) := by
  have hV0 (x : ∀ i, X i) : 0 ≤ V x := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (h x x)
  have hVe : eLpNorm (fun x => ENNReal.ofReal (V x)) (ENNReal.ofReal (q / 2)) (Measure.pi P) =
      eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P) := eLpNorm_ofReal V (.of_forall hV0)
  have hdrop : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂P i ≤ ENNReal.ofReal (V x) :=
    .of_forall fun x => sum_lintegral_sq_max_le hf (.of_forall (h x))
  have hsingle (i : ι) (x : ∀ i, X i) (y : X i) : f x - f (update x i y) ≤ √(V x) := by
    refine Real.le_sqrt_of_sq_le ?_ |>.trans' (le_max_left _ 0)
    have h1 := (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (h x (update x i y))
    simpa only [update_self] using h1
  have hpos := eLpNorm_posPart_sub_integral_sq_le hf hVm.ennreal_ofReal hdrop hq
  have hneg := eLpNorm_posPart_sub_integral_sq_le_max (P := P) hf.neg hVm.ennreal_ofReal
    (by simpa only [Pi.neg_apply, neg_sub_neg] using hdrop) hVm.sqrt
    (fun i x y => by simpa only [Pi.neg_apply, neg_sub_neg] using hsingle i x y)
    (by norm_num) Real.exp_neg_half_add_exp_div_le_one hq
  simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at hneg
  rw [hVe] at hpos hneg
  rw [eLpNorm_sqrt_sq hVm hV0 (by linarith)] at hneg
  set v := eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P)
  have hneg' := hneg.trans (mul_le_mul' le_rfl (max_le (b := ENNReal.ofReal q * v)
    (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by linarith))) le_rfl))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hneg'
  have hpos' := hpos.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.sub_one_div_one_sub_rpow_le (by linarith : 1 ≤ q))) le_rfl)
  have hsub : eLpNorm (fun x => f x - ∫ y, f y ∂Measure.pi P) (ENNReal.ofReal q) (Measure.pi P) ≤
      eLpNorm (fun x => max (f x - ∫ y, f y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) +
        eLpNorm (fun x => max ((∫ y, f y ∂Measure.pi P) - f x) 0) (ENNReal.ofReal q)
          (Measure.pi P) := by
    refine le_of_eq_of_le (congrArg (eLpNorm · _ _) (funext fun x => ?_)) (eLpNorm_sub_le
      (ENNReal.one_le_ofReal.2 (by linarith)))
    rw [Pi.sub_apply]
    grind
  have hsq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
    norm_num at this
    exact this
  refine ((pow_le_pow_left hsub 2).trans (hsq _ _)).trans
    ((mul_le_mul' le_rfl (add_le_add hpos' hneg')).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl

end ProbabilityTheory

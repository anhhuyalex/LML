/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor
public import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumGaussianComparison
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor

/-!
# Gaussian means as functions of the shift and of the variance

For a function `f` with bounded derivatives and a standard Gaussian variable `g`, the function
`(u, s) ↦ 𝔼 f (u + √s g)` on `ℝ × [0, ∞)` has a first-order Taylor expansion with a remainder of
order two, also at the boundary `s = 0`. The coefficient of `s` is `𝔼 f'' (u + √s g) / 2`, by the
heat equation. The dependence on `s` alone is in `LogSmoothingTaylor.lean`
(`abs_integral_comp_sqrt_mul_gaussianReal_sub_sub_le`).

Consequently, if `U` and `S ≥ 0` are random variables, then `𝔼 f (U + √S g)` is
`𝔼 f (𝔼 U + √(𝔼 S) g)` up to a constant times `Var U + Var S`.

## Main results

* `ProbabilityTheory.abs_integral_gaussianReal_comp_add_sub_sub_le`: the expansion in the shift.
* `ProbabilityTheory.abs_integral_comp_add_sqrt_sub_sub_le`: the expansion in both variables.
* `ProbabilityTheory.abs_integral_integral_comp_add_sqrt_sub_le`: random shift and variance.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {f : ℝ → ℝ} {K : ℝ}

/-- **Expansion in the shift.** -/
theorem abs_integral_gaussianReal_comp_add_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (y s u : ℝ) :
    |∫ g, f (y + u + s * g) ∂gaussianReal 0 1 - ∫ g, f (y + s * g) ∂gaussianReal 0 1 -
      u * ∫ g, iteratedDeriv 1 f (y + s * g) ∂gaussianReal 0 1| ≤ K / 2 * u ^ 2 := by
  have hfi : ∀ i ≤ 4, ∀ z, Integrable (fun g => iteratedDeriv i f (z + s * g))
      (gaussianReal 0 1) := fun i hi z =>
    .of_bound ((hf.continuous_iteratedDeriv i (by exact_mod_cast hi)).comp
      (by fun_prop)).aestronglyMeasurable K (.of_forall fun g => hK i hi _)
  have hfi0 := hfi 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hfi0
  have e1 := integral_sub ((hfi0 (y + u)).sub (hfi0 y)) ((hfi 1 (by norm_num) y).const_mul u)
  simp only [Pi.sub_apply] at e1
  rw [integral_sub (hfi0 _) (hfi0 _), integral_const_mul] at e1
  rw [← e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_ae_norm_le (.of_forall fun g => ?_))
  have hd (i : ℕ) (hi : i < 4) := hf.hasDerivAt_iteratedDeriv (r := i) (mod_cast hi)
  have h := norm_sub_sub_smul_le_of_norm_deriv_deriv_le (f := f) (C := K)
    (f' := iteratedDeriv 1 f) (x₀ := y + s * g) (x := y + s * g + u)
    (fun t _ => by simpa using (hd 0 (by norm_num) t).hasDerivWithinAt)
    (fun t _ => (hd 1 (by norm_num) t).hasDerivWithinAt) fun t _ => hK 2 (by norm_num) t
  simpa [add_right_comm] using h

/-- **First-order expansion in the shift and in the variance**, with an error of order two. -/
theorem abs_integral_comp_add_sqrt_sub_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) (u₀ u : ℝ) {s₀ s : ℝ} (h0 : 0 ≤ s₀)
    (hs : 0 ≤ s) :
    |∫ g, f (u + √s * g) ∂gaussianReal 0 1 - ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1 -
        (u - u₀) * ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1 -
        (s - s₀) / 2 * ∫ g, iteratedDeriv 2 f (u₀ + √s₀ * g) ∂gaussianReal 0 1| ≤
      K * ((u - u₀) ^ 2 + (s - s₀) ^ 2) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by norm_num) 0)
  have hd (i : ℕ) (hi : i < 4) := hf.hasDerivAt_iteratedDeriv (r := i) (mod_cast hi)
  have h1 := abs_integral_comp_sqrt_mul_gaussianReal_sub_sub_le (hd 0 (by norm_num))
    (hd 1 (by norm_num)) (hd 2 (by norm_num)) (hd 3 (by norm_num)) (hK 2 (by norm_num))
    (hK 4 le_rfl) h0 hs u₀
  rw [iteratedDeriv_zero] at h1
  replace h1 := abs_le.1 h1
  have h2 := abs_integral_comp_sqrt_mul_gaussianReal_sub_le (hd 1 (by norm_num))
    (hd 2 (by norm_num)) (hK 3 (by norm_num)) h0 hs u₀
  have h3 := abs_integral_gaussianReal_comp_add_sub_sub_le hf hK u₀ (√s) (u - u₀)
  rw [add_sub_cancel] at h3
  set I := ∫ g, iteratedDeriv 1 f (u₀ + √s * g) ∂gaussianReal 0 1
  set I₀ := ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  have h4 : |(u - u₀) * (I - I₀)| ≤ K / 2 * ((u - u₀) ^ 2 + (s - s₀) ^ 2) := by
    rw [abs_mul, ← sq_abs (u - u₀), ← sq_abs (s - s₀)]
    calc _ ≤ |u - u₀| * (K / 2 * |s - s₀|) := by gcongr
      _ = K / 2 * (|u - u₀| * |s - s₀|) := by ring
      _ ≤ _ := by
        gcongr
        linarith [sq_nonneg (|u - u₀| - |s - s₀|), sq_nonneg |u - u₀|, sq_nonneg |s - s₀|]
  have h5 := abs_le.1 h3
  have h6 := abs_le.1 h4
  have h7 := mul_nonneg hK0 (sq_nonneg (s - s₀))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The Gaussian mean of a continuous function is measurable in a random shift and variance. -/
theorem aestronglyMeasurable_integral_comp_add_sqrt {f : ℝ → ℝ} (hf : Continuous f) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {U S : Ω → ℝ} (hU : AEStronglyMeasurable U P)
    (hS : AEStronglyMeasurable S P) :
    AEStronglyMeasurable (fun ω => ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1) P :=
  AEStronglyMeasurable.integral_prod_right' (f := fun p : Ω × ℝ => f (U p.1 + √(S p.1) * p.2))
    (hf.comp_aestronglyMeasurable (hU.comp_fst.add
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hS).comp_fst.mul
        measurable_snd.aestronglyMeasurable)))

/-- **Random shift and variance.** If `U` and `S ≥ 0` are square integrable, the mean of
`𝔼 f (U + √S g)` is `𝔼 f (u₀ + √s₀ g)` up to `K` times the distances of the means `𝔼 U` and `𝔼 S` to
`u₀` and `s₀` plus the mean square distances. So for `u₀ = 𝔼 U` and `s₀ = 𝔼 S` the error is `K`
times the sum of the variances. -/
theorem abs_integral_integral_comp_add_sqrt_sub_le (hf : ContDiff ℝ 4 f)
    (hK : ∀ i ≤ 4, ∀ y, |iteratedDeriv i f y| ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U S : Ω → ℝ} (hU : MemLp U 2 P) (hS : MemLp S 2 P)
    (hS0 : ∀ ω, 0 ≤ S ω) (u₀ : ℝ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    |∫ ω, ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1 ∂P -
        ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1| ≤
      K * (|∫ ω, U ω ∂P - u₀| + |∫ ω, S ω ∂P - s₀| +
        ∫ ω, (U ω - u₀) ^ 2 ∂P + ∫ ω, (S ω - s₀) ^ 2 ∂P) := by
  have hKf := hK 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hKf
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKf 0)
  have hbd {F : ℝ → ℝ} (hF : ∀ y, |F y| ≤ K) (v t : ℝ) :
      |∫ g, F (v + t * g) ∂gaussianReal 0 1| ≤ K := by
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun g => F (v + t * g)) (.of_forall fun g => hF _)
  have ha := hbd (hK 1 (by norm_num)) u₀ (√s₀)
  have hb := hbd (hK 2 (by norm_num)) u₀ (√s₀)
  have hexp := fun ω => abs_integral_comp_add_sqrt_sub_sub_le hf hK u₀ (U ω) hs₀ (hS0 ω)
  set a := ∫ g, iteratedDeriv 1 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  set b := ∫ g, iteratedDeriv 2 f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  set c := ∫ g, f (u₀ + √s₀ * g) ∂gaussianReal 0 1
  have iU := hU.integrable one_le_two
  have iS := hS.integrable one_le_two
  have iU2 := (hU.sub (memLp_const u₀)).integrable_sq
  have iS2 := (hS.sub (memLp_const s₀)).integrable_sq
  simp only [Pi.sub_apply] at iU2 iS2
  have iF : Integrable (fun ω => ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1) P := by
    exact .of_bound (aestronglyMeasurable_integral_comp_add_sqrt hf.continuous
      hU.aestronglyMeasurable hS.aestronglyMeasurable) K (.of_forall fun ω => hbd hKf _ _)
  have i1 : Integrable (fun ω => (U ω - u₀) * a) P := (iU.sub (integrable_const _)).mul_const a
  have i2 : Integrable (fun ω => (S ω - s₀) / 2 * b) P :=
    ((iS.sub (integrable_const _)).div_const 2).mul_const b
  have i3 : Integrable (fun ω => c + (U ω - u₀) * a) P := (integrable_const c).add i1
  have i4 : Integrable (fun ω => c + (U ω - u₀) * a + (S ω - s₀) / 2 * b) P := i3.add i2
  have e1 : ∫ ω, (c + (U ω - u₀) * a + (S ω - s₀) / 2 * b) ∂P =
      c + (∫ ω, U ω ∂P - u₀) * a + (∫ ω, S ω ∂P - s₀) / 2 * b := by
    rw [integral_add i3 i2, integral_add (integrable_const c) i1]
    simp only [integral_mul_const, integral_div, integral_sub iU (integrable_const _),
      integral_sub iS (integrable_const _)]
    simp
  have h1 : |∫ ω, ∫ g, f (U ω + √(S ω) * g) ∂gaussianReal 0 1 ∂P -
      (c + (∫ ω, U ω ∂P - u₀) * a + (∫ ω, S ω ∂P - s₀) / 2 * b)| ≤
      K * (∫ ω, (U ω - u₀) ^ 2 ∂P + ∫ ω, (S ω - s₀) ^ 2 ∂P) := by
    rw [← e1, ← integral_sub iF i4, ← integral_add iU2 iS2, ← integral_const_mul]
    refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le
      ((iU2.add iS2).const_mul K) (.of_forall fun ω => ?_))
    rw [Real.norm_eq_abs]
    convert hexp ω using 2
    ring
  have h2 : |(∫ ω, U ω ∂P - u₀) * a| ≤ |∫ ω, U ω ∂P - u₀| * K := by
    rw [abs_mul]
    gcongr
  have h3 : |(∫ ω, S ω ∂P - s₀) / 2 * b| ≤ |∫ ω, S ω ∂P - s₀| / 2 * K := by
    rw [abs_mul, abs_div, abs_two]
    gcongr
  have h4 := mul_nonneg hK0 (abs_nonneg (∫ ω, S ω ∂P - s₀))
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end ProbabilityTheory

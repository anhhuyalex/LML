/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
public import Mathlib.Probability.Moments.Variance

/-!
# The mean-field `tanh` estimate for a concentrated variable

Krzakala--Zdeborová, Appendix 1.C, Theorem 5. If `X ∈ [-1, 1]` is concentrated around its mean
`m`, then the ratio of the means of `sinh (β X + h)` and `cosh (β X + h)` is close to
`tanh (β m + h)`. For a Gibbs measure this says that the magnetization of one spin is close to
`tanh (β (m + h))`.

* `MeasureTheory.integral_abs_sub_integral_le_sqrt_variance`: `𝔼 |X - 𝔼 X| ≤ √Var X`.
* `abs_div_sub_div_le_of_one_le`: the quotient estimate behind the book's inequality for
  `|a₁ / b₁ - a₂ / b₂|`, in the form needed for `a = sinh`, `b = cosh`.
* `MeasureTheory.abs_integral_sinh_div_integral_cosh_sub_tanh_le`: the estimate, with the explicit
  constant `2 |β| cosh (|β| + |h|)`, for every real `β` and `h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- `|a₁ / b₁ - a₂ / b₂| ≤ |a₁ - a₂| + |b₁ - b₂|` when `1 ≤ b₁`, `0 < b₂` and `|a₂| ≤ b₂`. -/
theorem abs_div_sub_div_le_of_one_le {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 1 ≤ b₁) (hb₂ : 0 < b₂)
    (ha₂ : |a₂| ≤ b₂) : |a₁ / b₁ - a₂ / b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hb₁0 : 0 < b₁ := one_pos.trans_le hb₁
  have key : a₁ / b₁ - a₂ / b₂ = (a₁ - a₂) / b₁ + (a₂ / b₂) * ((b₂ - b₁) / b₁) := by
    field_simp
    ring
  have h1 : |(a₁ - a₂) / b₁| ≤ |a₁ - a₂| := by
    rw [abs_div, abs_of_pos hb₁0]
    exact div_le_self (abs_nonneg _) hb₁
  have h2 : |(a₂ / b₂) * ((b₂ - b₁) / b₁)| ≤ |b₁ - b₂| := by
    have hq : |a₂ / b₂| ≤ 1 := by
      rw [abs_div, abs_of_pos hb₂, div_le_one hb₂]
      exact ha₂
    have : |(b₂ - b₁) / b₁| ≤ |b₁ - b₂| := by
      rw [abs_div, abs_of_pos hb₁0, abs_sub_comm]
      exact div_le_self (abs_nonneg _) hb₁
    rw [abs_mul]
    calc |a₂ / b₂| * |(b₂ - b₁) / b₁| ≤ 1 * |b₁ - b₂| :=
          mul_le_mul hq this (abs_nonneg _) zero_le_one
      _ = |b₁ - b₂| := one_mul _
  rw [key]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

namespace MeasureTheory

/-- **Mean absolute deviation is at most the standard deviation:** `𝔼 |X - 𝔼 X| ≤ √Var X`. -/
theorem integral_abs_sub_integral_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℝ} (hX : MemLp X 2 ν) :
    ∫ ω, |X ω - ∫ x, X x ∂ν| ∂ν ≤ √(Var[X; ν]) := by
  have hY : MemLp (fun ω => |X ω - ∫ x, X x ∂ν|) 2 ν := (hX.sub (memLp_const _)).abs
  have hvar := variance_nonneg (fun ω => |X ω - ∫ x, X x ∂ν|) ν
  rw [variance_eq_sub hY] at hvar
  have hsq : ∫ ω, (fun ω => |X ω - ∫ x, X x ∂ν|) ω ^ 2 ∂ν = Var[X; ν] := by
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => sq_abs _)
  simp only [Pi.pow_apply] at hvar
  rw [hsq] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Mean-field estimate** (Krzakala--Zdeborová, Appendix 1.C, Theorem 5). For a measurable random
variable `X` with `|X| ≤ 1` almost surely (hence square integrable) and real `β`, `h`,
`|∫ sinh (β X + h) / ∫ cosh (β X + h) - tanh (β 𝔼 X + h)| ≤ 2 |β| cosh (|β| + |h|) √Var X`. -/
theorem abs_integral_sinh_div_integral_cosh_sub_tanh_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℝ} (β h : ℝ) (hXm : AEStronglyMeasurable X ν)
    (hb : ∀ᵐ ω ∂ν, |X ω| ≤ 1) :
    |(∫ ω, Real.sinh (β * X ω + h) ∂ν) / ∫ ω, Real.cosh (β * X ω + h) ∂ν -
        Real.tanh (β * ∫ x, X x ∂ν + h)| ≤
      2 * |β| * Real.cosh (|β| + |h|) * √(Var[X; ν]) := by
  have hX : MemLp X 2 ν := MemLp.of_bound hXm 1 (hb.mono fun ω h => by simpa using h)
  set m := ∫ x, X x ∂ν with hm
  set M := |β| + |h| with hM
  have hbd : ∀ x : ℝ, |x| ≤ 1 → |β * x + h| ≤ M := fun x hx =>
    (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; nlinarith [abs_nonneg β]) le_rfl)
  have hm1 : |m| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := X) (C := 1) (by simpa using hb)
    simpa using this
  have hsinh : Integrable (fun ω => Real.sinh (β * X ω + h)) ν := by
    refine Integrable.of_bound (C := Real.cosh M)
      (Real.continuous_sinh.comp_aestronglyMeasurable
        ((hXm.const_mul β).add aestronglyMeasurable_const)) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs]
    exact (Real.abs_sinh_le_cosh _).trans (Real.cosh_le_cosh.2 ((hbd _ hω).trans (le_abs_self M)))
  have hcosh : Integrable (fun ω => Real.cosh (β * X ω + h)) ν := by
    refine Integrable.of_bound (C := Real.cosh M)
      (Real.continuous_cosh.comp_aestronglyMeasurable
        ((hXm.const_mul β).add aestronglyMeasurable_const)) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact Real.cosh_le_cosh.2 ((hbd _ hω).trans (le_abs_self M))
  have hdev : ∫ ω, |X ω - m| ∂ν ≤ √(Var[X; ν]) :=
    integral_abs_sub_integral_le_sqrt_variance hX
  have hdevi : Integrable (fun ω => |X ω - m|) ν := (hX.sub (memLp_const m)).abs.integrable
    (by norm_num)
  -- the means of `sinh` and `cosh` move by at most a Lipschitz constant times `∫ |X - m|`
  have hlip : ∀ (f : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ x y : ℝ, |x| ≤ M → |y| ≤ M → |f x - f y| ≤ K * |x - y|) →
      Integrable (fun ω => f (β * X ω + h)) ν →
      |(∫ ω, f (β * X ω + h) ∂ν) - f (β * m + h)| ≤ K * |β| * √(Var[X; ν]) := by
    intro f K hK hf hfi
    have hc : (∫ ω, f (β * m + h) ∂ν) = f (β * m + h) := by simp
    rw [← hc, ← integral_sub hfi (integrable_const _)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono : ∫ ω, |f (β * X ω + h) - f (β * m + h)| ∂ν ≤
        ∫ ω, K * |β| * |X ω - m| ∂ν := by
      refine integral_mono_ae (hfi.sub (integrable_const _)).abs (hdevi.const_mul _) ?_
      filter_upwards [hb] with ω hω
      calc |f (β * X ω + h) - f (β * m + h)| ≤ K * |(β * X ω + h) - (β * m + h)| :=
            hf _ _ (hbd _ hω) (hbd _ hm1)
        _ = K * |β| * |X ω - m| := by
          rw [show β * X ω + h - (β * m + h) = β * (X ω - m) by ring, abs_mul, mul_assoc]
    refine hmono.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hdev (by positivity)
  have hM0 : 0 ≤ M := by positivity
  have hs := hlip Real.sinh (Real.cosh M) (Real.cosh_pos M).le
    (fun x y hx hy => abs_sinh_sub_sinh_le_cosh_mul hx hy) hsinh
  have hc := hlip Real.cosh (Real.sinh M) (Real.sinh_nonneg_iff.2 hM0)
    (fun x y hx hy => abs_cosh_sub_cosh_le_sinh_mul hx hy) hcosh
  have hB : 1 ≤ ∫ ω, Real.cosh (β * X ω + h) ∂ν := by
    have := integral_mono (integrable_const (1 : ℝ)) hcosh (fun ω => Real.one_le_cosh _)
    simpa using this
  rw [Real.tanh_eq_sinh_div_cosh]
  refine (abs_div_sub_div_le_of_one_le hB (Real.cosh_pos _) (Real.abs_sinh_le_cosh _)).trans ?_
  have hsc : Real.sinh M ≤ Real.cosh M := (Real.sinh_lt_cosh M).le
  have hV := Real.sqrt_nonneg (Var[X; ν])
  calc _ ≤ Real.cosh M * |β| * √(Var[X; ν]) + Real.sinh M * |β| * √(Var[X; ν]) :=
        add_le_add hs hc
    _ ≤ Real.cosh M * |β| * √(Var[X; ν]) + Real.cosh M * |β| * √(Var[X; ν]) := by
        gcongr
    _ = 2 * |β| * Real.cosh M * √(Var[X; ν]) := by ring

end MeasureTheory

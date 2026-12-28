/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic

/-!
# The mean-field `tanh` estimate for a concentrated variable

Krzakala--Zdeborová, Appendix 1.C, Theorem 5. If `X ∈ [-1, 1]` is concentrated around its mean
`m`, then the ratio of the means of `sinh (β X + h)` and `cosh (β X + h)` is close to
`tanh (β m + h)`. For a Gibbs measure this says that the magnetization of one spin is close to
`tanh (β (m + h))`.

* `abs_div_sub_div_le_of_one_le`: the quotient estimate behind the book's inequality for
  `|a₁ / b₁ - a₂ / b₂|`, in the form needed for `a = sinh`, `b = cosh`.
* `MeasureTheory.abs_integral_sinh_div_integral_cosh_sub_tanh_le`: the estimate, with the explicit
  constant `2 |β| cosh (|β| R + |h|)`, for every real `β` and `h` and `|X| ≤ R`.
* `MeasureTheory.abs_integral_sinh_div_integral_cosh_sub_tanh_le_mul_variance`: the error is at most
  `R |β| ^ 3 cosh (R β) ^ 2 Var X`, linear in the variance and independent of `h`; it follows from
  the exact remainder `MeasureTheory.integral_sinh_div_integral_cosh_sub_tanh_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- `|a₁ / b₁ - a₂ / b₂| ≤ |a₁ - a₂| + |b₁ - b₂|` when `1 ≤ b₁`, `0 < b₂` and `|a₂| ≤ b₂`. -/
theorem abs_div_sub_div_le_of_one_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {a₁ a₂ b₁ b₂ : 𝕜} (hb₁ : 1 ≤ b₁) (hb₂ : 0 < b₂)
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

/-- If `f` changes from `m` to `X` by at most `K |X - m|`, then the mean of `f X` differs from `f m`
by at most `K 𝔼 |X - m|`. -/
private theorem abs_integral_comp_sub_le_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} {f : ℝ → ℝ} {K m : ℝ}
    (hf : ∀ᵐ ω ∂ν, |f (X ω) - f m| ≤ K * |X ω - m|) (hfi : Integrable (fun ω => f (X ω)) ν)
    (hX : Integrable (fun ω => |X ω - m|) ν) :
    |(∫ ω, f (X ω) ∂ν) - f m| ≤ K * ∫ ω, |X ω - m| ∂ν := by
  have hc : (∫ _, f m ∂ν) = f m := by simp
  rw [← hc, ← integral_sub hfi (integrable_const _), ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hfi.sub (integrable_const _)).abs (hX.const_mul _) hf)

/-- **Mean-field estimate** (Krzakala--Zdeborová, Appendix 1.C, Theorem 5). For a measurable random
variable `X` with `|X| ≤ R` almost surely (hence square integrable) and real `β`, `h`,
`|∫ sinh (β X + h) / ∫ cosh (β X + h) - tanh (β 𝔼 X + h)| ≤ 2 |β| cosh (|β| R + |h|) √Var X`.
The notes have `R = 1`. -/
theorem abs_integral_sinh_div_integral_cosh_sub_tanh_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → ℝ} {R : ℝ} (β h : ℝ)
    (hXm : AEStronglyMeasurable X ν) (hb : ∀ᵐ ω ∂ν, |X ω| ≤ R) :
    |(∫ ω, Real.sinh (β * X ω + h) ∂ν) / ∫ ω, Real.cosh (β * X ω + h) ∂ν -
        Real.tanh (β * ∫ x, X x ∂ν + h)| ≤
      2 * |β| * Real.cosh (|β| * R + |h|) * √(Var[X; ν]) := by
  have hX : MemLp X 2 ν := MemLp.of_bound hXm R (hb.mono fun ω h => by simpa using h)
  set m := ∫ x, X x ∂ν with hm
  set M := |β| * R + |h| with hM
  have hbd : ∀ x : ℝ, |x| ≤ R → |β * x + h| ≤ M := fun x hx =>
    (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) le_rfl)
  have hm1 : |m| ≤ R := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := X) (C := R) (by simpa using hb)
  have hint {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun ω => f (β * X ω + h)) ν :=
    integrable_comp_of_ae_mem_isCompact (f := fun x => f (β * x + h)) isCompact_Icc hXm
      (hb.mono fun _ => abs_le.1) (by fun_prop)
  have hsinh := hint Real.continuous_sinh
  have hcosh := hint Real.continuous_cosh
  have hdev : ∫ ω, |X ω - m| ∂ν ≤ √(Var[X; ν]) :=
    TauCeti.integral_abs_sub_integral_le_sqrt_variance hX
  have hdevi : Integrable (fun ω => |X ω - m|) ν := (hX.sub (memLp_const m)).abs.integrable
    (by norm_num)
  -- the means of `sinh` and `cosh` move by at most a Lipschitz constant times `∫ |X - m|`
  have hlip : ∀ (f : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ x y : ℝ, |x| ≤ M → |y| ≤ M → |f x - f y| ≤ K * |x - y|) →
      Integrable (fun ω => f (β * X ω + h)) ν →
      |(∫ ω, f (β * X ω + h) ∂ν) - f (β * m + h)| ≤ K * |β| * √(Var[X; ν]) := by
    intro f K hK hf hfi
    refine (abs_integral_comp_sub_le_mul (f := fun x => f (β * x + h)) (K := K * |β|) ?_ hfi
      hdevi).trans (mul_le_mul_of_nonneg_left hdev (by positivity))
    filter_upwards [hb] with ω hω
    refine (hf _ _ (hbd _ hω) (hbd _ hm1)).trans_eq ?_
    rw [show β * X ω + h - (β * m + h) = β * (X ω - m) by ring, abs_mul, mul_assoc]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbd _ hm1)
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
  calc _ ≤ Real.cosh M * |β| * √(Var[X; ν]) + Real.sinh M * |β| * √(Var[X; ν]) :=
        add_le_add hs hc
    _ ≤ Real.cosh M * |β| * √(Var[X; ν]) + Real.cosh M * |β| * √(Var[X; ν]) := by
        gcongr
    _ = 2 * |β| * Real.cosh M * √(Var[X; ν]) := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Y : Ω → ℝ}

/-- **Exact remainder of the mean-field approximation:** for every real `a`,
`∫ sinh Y / ∫ cosh Y - tanh a = ∫ sinh (Y - a) / (cosh a * ∫ cosh Y)`. -/
theorem integral_sinh_div_integral_cosh_sub_tanh_eq [NeZero ν]
    (hs : Integrable (fun ω => Real.sinh (Y ω)) ν) (hc : Integrable (fun ω => Real.cosh (Y ω)) ν)
    (a : ℝ) :
    (∫ ω, Real.sinh (Y ω) ∂ν) / (∫ ω, Real.cosh (Y ω) ∂ν) - Real.tanh a =
      (∫ ω, Real.sinh (Y ω - a) ∂ν) / (Real.cosh a * ∫ ω, Real.cosh (Y ω) ∂ν) := by
  have hC : 0 < ∫ ω, Real.cosh (Y ω) ∂ν := by
    refine (integral_pos_iff_support_of_nonneg (fun ω => (Real.cosh_pos _).le) hc).2 ?_
    simp [Function.support, (Real.cosh_pos _).ne', pos_iff_ne_zero, NeZero.ne ν]
  simp_rw [Real.sinh_sub]
  rw [integral_sub (hs.mul_const _) (hc.mul_const _), integral_mul_const, integral_mul_const,
    Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ hC.ne' (Real.cosh_pos a).ne',
    mul_comm (Real.cosh a)]

/-- **Mean-field estimate with the variance.** If a real random variable `Y` stays within `2 M` of
its mean, then `|∫ sinh Y / ∫ cosh Y - tanh (𝔼 Y)| ≤ M cosh M ^ 2 Var Y`. The error is linear in
the variance because the first-order term `𝔼 (Y - 𝔼 Y)` vanishes. -/
theorem abs_integral_sinh_div_integral_cosh_sub_tanh_integral_le [IsProbabilityMeasure ν] {M : ℝ}
    (hY : AEStronglyMeasurable Y ν) (hb : ∀ᵐ ω ∂ν, |Y ω - ∫ x, Y x ∂ν| ≤ 2 * M) :
    |(∫ ω, Real.sinh (Y ω) ∂ν) / (∫ ω, Real.cosh (Y ω) ∂ν) - Real.tanh (∫ ω, Y ω ∂ν)| ≤
      M * Real.cosh M ^ 2 * Var[Y; ν] := by
  set a := ∫ ω, Y ω ∂ν with ha
  have hD : AEStronglyMeasurable (fun ω => Y ω - a) ν := hY.sub aestronglyMeasurable_const
  have hint {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun ω => f (Y ω - a)) ν :=
    integrable_comp_of_ae_mem_isCompact isCompact_Icc hD (hb.mono fun _ => abs_le.1) hf
  have hYint {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun ω => f (Y ω)) ν := by
    simpa using hint (hf.comp (continuous_add_const a))
  have hmean : ∫ ω, (Y ω - a) ∂ν = 0 := by
    rw [integral_sub (hYint (f := fun y => y) continuous_id) (integrable_const a)]
    simp [ha]
  have hsinh : |∫ ω, Real.sinh (Y ω - a) ∂ν| ≤ M * Real.cosh M ^ 2 * Var[Y; ν] := by
    rw [variance_eq_integral hY.aemeasurable, ← integral_const_mul, ← sub_zero (∫ ω, _ ∂ν),
      ← hmean, ← integral_sub (hint Real.continuous_sinh)
        (hint (f := fun z => z) continuous_id)]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (hint (f := fun z => |Real.sinh z - z|) (by fun_prop))
      (hint (f := fun z => M * Real.cosh M ^ 2 * z ^ 2) (by fun_prop)) (hb.mono fun ω hω => ?_))
    set z := Y ω - a
    have hcosh : Real.cosh (z / 2) ≤ Real.cosh M := Real.cosh_le_cosh.2 (by
      rw [abs_div, abs_two]; linarith [le_abs_self M])
    calc |Real.sinh z - z| ≤ |z| ^ 3 / 2 * Real.cosh (z / 2) ^ 2 := Real.abs_sinh_sub_self_le z
      _ = |z| / 2 * |z| ^ 2 * Real.cosh (z / 2) ^ 2 := by ring
      _ ≤ M * |z| ^ 2 * Real.cosh M ^ 2 := by
          have := (Real.cosh_pos (z / 2)).le
          have : |z| / 2 ≤ M := by linarith
          have : 0 ≤ M := by linarith [abs_nonneg z]
          gcongr
      _ = M * Real.cosh M ^ 2 * z ^ 2 := by rw [sq_abs]; ring
  have hC : 1 ≤ ∫ ω, Real.cosh (Y ω) ∂ν := by
    simpa using integral_mono (integrable_const (1 : ℝ)) (hYint Real.continuous_cosh)
      fun ω => Real.one_le_cosh _
  rw [integral_sinh_div_integral_cosh_sub_tanh_eq (hYint Real.continuous_sinh)
    (hYint Real.continuous_cosh), abs_div]
  exact (div_le_self (abs_nonneg _)
    ((one_le_mul_of_one_le_of_one_le (Real.one_le_cosh a) hC).trans (le_abs_self _))).trans hsinh

/-- **Mean-field estimate, variance form, for a bounded variable.** If `|X| ≤ R` almost surely,
then for all real `β`, `h` the error in `∫ sinh (β X + h) / ∫ cosh (β X + h) ≈ tanh (β 𝔼 X + h)`
is at most `R |β| ^ 3 cosh (R β) ^ 2 Var X`, which does not depend on `h`. -/
theorem abs_integral_sinh_div_integral_cosh_sub_tanh_le_mul_variance [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {R : ℝ} (β h : ℝ) (hX : AEStronglyMeasurable X ν) (hb : ∀ᵐ ω ∂ν, |X ω| ≤ R) :
    |(∫ ω, Real.sinh (β * X ω + h) ∂ν) / (∫ ω, Real.cosh (β * X ω + h) ∂ν) -
        Real.tanh (β * ∫ ω, X ω ∂ν + h)| ≤
      R * |β| ^ 3 * Real.cosh (R * β) ^ 2 * Var[X; ν] := by
  have hXi : Integrable X ν := Integrable.of_bound hX R hb
  have hm : |∫ ω, X ω ∂ν| ≤ R := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := X) (C := R) hb
  have hmean : ∫ ω, (β * X ω + h) ∂ν = β * ∫ ω, X ω ∂ν + h := by
    rw [integral_add (hXi.const_mul β) (integrable_const h), integral_const_mul]; simp
  have hvar : Var[fun ω => β * X ω + h; ν] = β ^ 2 * Var[X; ν] := by
    rw [variance_add_const (hX.const_mul β), variance_const_mul]
  have key := abs_integral_sinh_div_integral_cosh_sub_tanh_integral_le (M := R * |β|)
    (Y := fun ω => β * X ω + h) ((hX.const_mul β).add aestronglyMeasurable_const)
    (hb.mono fun ω hω => by
      rw [hmean, show β * X ω + h - (β * ∫ ω, X ω ∂ν + h) = β * (X ω - ∫ ω, X ω ∂ν) by ring,
        abs_mul]
      nlinarith [abs_nonneg β, abs_sub (X ω) (∫ ω, X ω ∂ν)])
  rw [hmean, hvar] at key
  refine key.trans_eq ?_
  have hR : |R| = R := abs_of_nonneg ((abs_nonneg _).trans hm)
  rw [← Real.cosh_abs (R * β), abs_mul, hR, ← sq_abs β]
  ring
end MeasureTheory

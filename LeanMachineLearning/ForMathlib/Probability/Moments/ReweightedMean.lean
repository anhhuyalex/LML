/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Probability.Moments.Variance

/-!
# Reweighting a bounded observable by a concentrated weight

Krzakala--Zdeborová, Appendix 1.C, Lemma 5. Let `ν` be a probability measure, `O` a bounded
observable, and `W ≥ a > 0` a weight. The mean of `O` under the reweighted measure `W ν / ∫ W dν`
is `∫ O W / ∫ W`. If `W` is `L`-Lipschitz, at the mean of a square integrable `X`, in the sense
`|W - c| ≤ L |X - 𝔼 X|`, then reweighting moves the mean of `O` by at most the standard deviation
of `X` times `‖O‖∞ L / a`:

`|∫ O W / ∫ W - ∫ O| ≤ ‖O‖∞ L √Var X / a`.

* `MeasureTheory.abs_integral_mul_div_integral_sub_integral_le_sqrt_variance`: the covariance form
  `√Var O √Var W / ∫ W`, for square integrable `O`, `W`.
* `MeasureTheory.abs_integral_mul_div_integral_sub_integral_le`: the bound of the book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- **The change of a mean under a reweighting** is the covariance with the weight, divided by the
mean of the weight. -/
theorem integral_mul_div_integral_sub_integral_eq_covariance_div {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {O W : Ω → ℝ} (hO : MemLp O 2 ν)
    (hW : MemLp W 2 ν) (hpos : 0 < ∫ ω, W ω ∂ν) :
    (∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν = cov[O, W; ν] / ∫ ω, W ω ∂ν := by
  rw [covariance_eq_sub hO hW]
  simp only [Pi.mul_apply]
  field_simp

/-- **Reweighting, covariance form:** the reweighted mean of `O` differs from its mean by
`cov(O, W) / ∫ W`, hence by at most `√Var O √Var W / ∫ W`. -/
theorem abs_integral_mul_div_integral_sub_integral_le_sqrt_variance {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {O W : Ω → ℝ} (hO : MemLp O 2 ν)
    (hW : MemLp W 2 ν) (hpos : 0 < ∫ ω, W ω ∂ν) :
    |(∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν| ≤
      √(Var[O; ν]) * √(Var[W; ν]) / ∫ ω, W ω ∂ν := by
  rw [integral_mul_div_integral_sub_integral_eq_covariance_div hO hW hpos, abs_div,
    abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_covariance_le_sqrt_variance_mul_sqrt_variance hO hW)
    hpos.le

/-- **Reweighting by a concentrated weight** (Krzakala--Zdeborová, Lemma 5): for `|O| ≤ C`,
`a ≤ W` and `|W - c| ≤ D` with `W` measurable and `D` square integrable (so `W` is too),
`|∫ O W / ∫ W - ∫ O| ≤ C √(∫ D²) / a`. The dominating function `D` is the only place where the
random variable `X` of the book enters (see `abs_integral_mul_div_integral_sub_integral_le`). -/
theorem abs_integral_mul_div_integral_sub_integral_le_sqrt_integral_sq {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {O W D : Ω → ℝ} {C a c : ℝ}
    (hO : AEStronglyMeasurable O ν) (hOC : ∀ᵐ ω ∂ν, |O ω| ≤ C)
    (hWm : AEStronglyMeasurable W ν) (hD : MemLp D 2 ν) (ha : 0 < a) (hWa : ∀ᵐ ω ∂ν, a ≤ W ω)
    (hWD : ∀ᵐ ω ∂ν, |W ω - c| ≤ D ω) :
    |(∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν| ≤ C * √(∫ ω, D ω ^ 2 ∂ν) / a := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := hOC.exists
    exact (abs_nonneg _).trans hω
  -- square integrability of `W` is a consequence of `|W - c| ≤ D`
  have hWc : MemLp (fun ω => W ω - c) 2 ν := MemLp.of_le hD
    (hWm.sub aestronglyMeasurable_const) (hWD.mono fun ω h => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact h.trans (le_abs_self _))
  have hW : MemLp W 2 ν := by
    refine (hWc.add (memLp_const c)).congr_norm hWm ?_
    filter_upwards with ω
    simp
  have hO2 : MemLp O 2 ν := MemLp.of_bound hO C (hOC.mono fun ω h => by simpa using h)
  have hmean : a ≤ ∫ ω, W ω ∂ν := by
    simpa using integral_mono_ae (integrable_const a) (hW.integrable (by norm_num)) hWa
  have hVarO : √(Var[O; ν]) ≤ C := by
    refine Real.sqrt_le_iff.2 ⟨hC, (variance_le_expectation_sq hO).trans ?_⟩
    have := integral_mono_ae hO2.integrable_sq (integrable_const (C ^ 2)) (hOC.mono fun ω h => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)
    simpa using this
  have hVarW : √(Var[W; ν]) ≤ √(∫ ω, D ω ^ 2 ∂ν) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← variance_sub_const hWm c]
    refine (variance_le_expectation_sq hWc.aestronglyMeasurable).trans
      (integral_mono_ae hWc.integrable_sq hD.integrable_sq (hWD.mono fun ω h => ?_))
    calc (W ω - c) ^ 2 = |W ω - c| ^ 2 := (sq_abs _).symm
      _ ≤ D ω ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  refine (abs_integral_mul_div_integral_sub_integral_le_sqrt_variance hO2 hW
    (ha.trans_le hmean)).trans ?_
  exact div_le_div₀ (by positivity) (mul_le_mul hVarO hVarW (Real.sqrt_nonneg _) hC) ha hmean

/-- **Reweighting by a Lipschitz function of a concentrated variable** (Krzakala--Zdeborová,
Lemma 5, (1.32)): for `|O| ≤ C`, `a ≤ W`, `|W - c| ≤ L |X - 𝔼 X|` and `X`, `W` square integrable,
`|∫ O W / ∫ W - ∫ O| ≤ C L √Var X / a`. -/
theorem abs_integral_mul_div_integral_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {O W X : Ω → ℝ} {C L a c : ℝ}
    (hO : AEStronglyMeasurable O ν) (hOC : ∀ᵐ ω ∂ν, |O ω| ≤ C)
    (hWm : AEStronglyMeasurable W ν) (hX : MemLp X 2 ν) (hL : 0 ≤ L) (ha : 0 < a)
    (hWa : ∀ᵐ ω ∂ν, a ≤ W ω)
    (hWX : ∀ᵐ ω ∂ν, |W ω - c| ≤ L * |X ω - ∫ x, X x ∂ν|) :
    |(∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν| ≤ C * L * √(Var[X; ν]) / a := by
  have hD : MemLp (fun ω => L * |X ω - ∫ x, X x ∂ν|) 2 ν :=
    ((hX.sub (memLp_const _)).abs).const_mul L
  have hint : ∫ ω, (L * |X ω - ∫ x, X x ∂ν|) ^ 2 ∂ν = L ^ 2 * Var[X; ν] := by
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [mul_pow, sq_abs])
  have := abs_integral_mul_div_integral_sub_integral_le_sqrt_integral_sq hO hOC hWm hD ha hWa hWX
  rwa [hint, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL, ← mul_assoc] at this

end MeasureTheory

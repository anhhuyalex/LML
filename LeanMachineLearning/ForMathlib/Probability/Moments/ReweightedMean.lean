/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Analysis.Calculus.SecondOrderExpansion
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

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
* `MeasureTheory.tendsto_mul_reweighted_mean_sub`: if `Y` concentrates at `y` at rate `r`, the
  reweighted mean of `F` by `w (Y)` is `E F + lim r E[(F - E F) Dw(y)(Y - y)] / (w y r)` to first
  order. The perturbative statement is classical; this form with explicit hypotheses is not taken
  from a source.
* `MeasureTheory.tendsto_mul_integral_comp_sub`: the second order delta method for expectations.
* `MeasureTheory.tendsto_mul_reweighted_mean_comp_sub`: its form for a reweighted mean of `g (Y)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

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

section Expansion

variable {κ E : Type*} {l : Filter κ} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : ∀ i, Ω i → E} {y : E} {r : κ → ℝ} {B : ℝ}

omit [NormedSpace ℝ E] in
private lemma integrable_norm_pow_of_memLp_four (i : κ) (h : MemLp (fun ω => Y i ω - y) 4 (P i)) :
    Integrable (fun ω => ‖Y i ω - y‖) (P i) ∧ Integrable (fun ω => ‖Y i ω - y‖ ^ 2) (P i) ∧
      Integrable (fun ω => ‖Y i ω - y‖ ^ 4) (P i) := by
  refine ⟨(h.integrable (by norm_num)).norm,
    (h.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_norm_pow two_ne_zero,
    h.integrable_norm_pow four_ne_zero⟩

omit [NormedSpace ℝ E] in
/-- Under `E‖Y - y‖⁴ = O(r⁻²)` the second moment of `Y - y` is `O(r⁻¹)`. -/
private lemma eventually_integral_norm_sub_sq_le (hr : Tendsto r l atTop)
    (h4 : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B) :
    ∀ᶠ i in l, ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i ≤ (1 + B) / 2 * (r i)⁻¹ := by
  filter_upwards [hB, hr.eventually_gt_atTop 0] with i hi hri
  obtain ⟨-, i2, i4⟩ := integrable_norm_pow_of_memLp_four i (h4 i)
  have h : ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i ≤ ∫ ω, ((r i)⁻¹ + r i * ‖Y i ω - y‖ ^ 4) / 2 ∂P i := by
    refine integral_mono i2 (((integrable_const _).add (i4.const_mul _)).div_const _)
      fun ω => ?_
    have := two_mul_le_add_sq (√(r i))⁻¹ (√(r i) * ‖Y i ω - y‖ ^ 2)
    rw [mul_pow, inv_pow, sq_sqrt hri.le, ← mul_assoc, mul_assoc 2,
      inv_mul_cancel₀ (sqrt_pos.2 hri).ne', mul_one, ← pow_mul] at this
    linarith
  rw [integral_div, integral_add (integrable_const _) (i4.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  refine h.trans ?_
  have : r i * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B * (r i)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hri]
    linarith
  linarith

omit [NormedSpace ℝ E] in
/-- Under `E‖Y - y‖⁴ = O(r⁻²)` the first two absolute moments of `Y - y` tend to `0`. -/
private lemma tendsto_integral_norm_sub (hr : Tendsto r l atTop)
    (h4 : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B) :
    Tendsto (fun i => ∫ ω, ‖Y i ω - y‖ ∂P i) l (𝓝 0) ∧
      Tendsto (fun i => ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i) l (𝓝 0) := by
  have h2 := eventually_integral_norm_sub_sq_le hr h4 hB
  have hT2 : Tendsto (fun i => ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i) l (𝓝 0) :=
    squeeze_zero' (.of_forall fun i => integral_nonneg fun _ => by positivity) h2
      (by simpa using hr.inv_tendsto_atTop.const_mul ((1 + B) / 2))
  refine ⟨?_, hT2⟩
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i =>
    ha.trans_le (integral_nonneg fun _ => norm_nonneg _), fun ε hε => ?_⟩
  filter_upwards [hT2.eventually_lt_const (show (0 : ℝ) < ε ^ 2 by positivity)] with i hi
  obtain ⟨i1, i2, -⟩ := integrable_norm_pow_of_memLp_four i (h4 i)
  have h : ∫ ω, ‖Y i ω - y‖ ∂P i ≤ ∫ ω, (ε + ‖Y i ω - y‖ ^ 2 / ε) / 2 ∂P i := by
    refine integral_mono i1 (((integrable_const _).add (i2.div_const _)).div_const _) fun ω => ?_
    have : 2 * ‖Y i ω - y‖ ≤ ε + ‖Y i ω - y‖ ^ 2 / ε := by
      rw [← sub_nonneg, show ε + ‖Y i ω - y‖ ^ 2 / ε - 2 * ‖Y i ω - y‖
        = (ε - ‖Y i ω - y‖) ^ 2 / ε by field_simp; ring]
      positivity
    linarith
  rw [integral_div, integral_add (integrable_const _) (i2.div_const _), integral_div,
    integral_const, probReal_univ, one_smul] at h
  have : (∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i) / ε < ε := by rwa [div_lt_iff₀ hε, ← sq]
  linarith

/-- A function with a quadratic Taylor remainder has `E w(Y) → w y`. -/
private lemma tendsto_integral_weight {w : E → ℝ} {C : ℝ} (D : E →L[ℝ] ℝ)
    (hr : Tendsto r l atTop) (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B)
    (hW : ∀ i, Integrable (fun ω => w (Y i ω)) (P i))
    (hRb : ∀ i, ∀ᵐ ω ∂P i, |w (Y i ω) - w y - D (Y i ω - y)| ≤ max C 0 * ‖Y i ω - y‖ ^ 2) :
    Tendsto (fun i => ∫ ω, w (Y i ω) ∂P i) l (𝓝 (w y)) := by
  set R : ∀ i, Ω i → ℝ := fun i ω => w (Y i ω) - w y - D (Y i ω - y)
  obtain ⟨h1, h2⟩ := tendsto_integral_norm_sub hr hY hB
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i => ‖D‖ * ∫ ω, ‖Y i ω - y‖ ∂P i
    + max C 0 * ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i) (fun _ => norm_nonneg _) (fun i => ?_)
    (by simpa using (h1.const_mul ‖D‖).add (h2.const_mul (max C 0)))
  obtain ⟨i1, i2, -⟩ := integrable_norm_pow_of_memLp_four i (hY i)
  rw [show (∫ ω, w (Y i ω) ∂P i) - w y = ∫ ω, (w (Y i ω) - w y) ∂P i by
    rw [integral_sub (hW i) (integrable_const _), integral_const,
      probReal_univ, one_smul], ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _))
    ((hRb i).mono fun ω h => ?_)
  rw [show w (Y i ω) - w y = D (Y i ω - y) + R i ω by simp only [R]; ring]
  exact (norm_add_le _ _).trans (add_le_add (D.le_opNorm _) h)

omit [NormedSpace ℝ E] in
/-- A square root variance `O(r^{-1/2})` factor times a quadratic remainder is `o(r⁻¹)`. -/
private lemma tendsto_mul_integral_mul_remainder {G R : ∀ i, Ω i → ℝ} {C A : ℝ}
    (hr : Tendsto r l atTop) (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hG : ∀ i, MemLp (G i) 2 (P i)) (hR : ∀ i, MemLp (R i) 2 (P i))
    (hRb : ∀ i, ∀ᵐ ω ∂P i, |R i ω| ≤ max C 0 * ‖Y i ω - y‖ ^ 2)
    (hA : ∀ᶠ i in l, r i * ∫ ω, G i ω ^ 2 ∂P i ≤ A)
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B) :
    Tendsto (fun i => r i * ∫ ω, G i ω * R i ω ∂P i) l (𝓝 0) := by
  have hR2 : ∀ᶠ i in l, ∫ ω, R i ω ^ 2 ∂P i ≤ max C 0 ^ 2 * B / r i ^ 2 := by
    filter_upwards [hB, hr.eventually_gt_atTop 0] with i hi hri
    obtain ⟨-, -, i4⟩ := integrable_norm_pow_of_memLp_four i (hY i)
    have h : ∫ ω, R i ω ^ 2 ∂P i ≤ ∫ ω, max C 0 ^ 2 * ‖Y i ω - y‖ ^ 4 ∂P i := by
      refine integral_mono_ae (hR i).integrable_sq (i4.const_mul _) ((hRb i).mono fun ω h => ?_)
      calc R i ω ^ 2 = |R i ω| ^ 2 := (sq_abs _).symm
        _ ≤ (max C 0 * ‖Y i ω - y‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by ring
    rw [integral_const_mul] at h
    rw [le_div_iff₀ (by positivity)]
    calc (∫ ω, R i ω ^ 2 ∂P i) * r i ^ 2
        ≤ max C 0 ^ 2 * (∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i) * r i ^ 2 := by gcongr
      _ = max C 0 ^ 2 * (r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i) := by ring
      _ ≤ _ := by gcongr
  have h0 : Tendsto (fun i => (A + max C 0 ^ 2 * B) / 2 * (√(r i))⁻¹) l (𝓝 0) := by
    have h := (tendsto_sqrt_atTop.comp hr).inv_tendsto_atTop
    simpa using tendsto_const_nhds (x := (A + max C 0 ^ 2 * B) / 2).mul h
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hA, hR2, hr.eventually_gt_atTop 0] with i hAi hRi hri
  have hq : 0 < √(r i) := sqrt_pos.2 hri
  have h : ‖∫ ω, G i ω * R i ω ∂P i‖
      ≤ ∫ ω, (G i ω ^ 2 / √(r i) + √(r i) * R i ω ^ 2) / 2 ∂P i := by
    refine norm_integral_le_of_norm_le ((((hG i).integrable_sq.div_const _).add
      ((hR i).integrable_sq.const_mul _)).div_const _) (.of_forall fun ω => ?_)
    have := two_mul_le_add_sq (|G i ω| / √(√(r i))) (√(√(r i)) * |R i ω|)
    rw [div_pow, mul_pow, sq_sqrt hq.le, sq_abs, sq_abs, mul_assoc,
      div_mul_eq_mul_div, ← mul_assoc |G i ω|, mul_comm |G i ω|, mul_assoc,
      mul_div_cancel_left₀ _ (sqrt_pos.2 hq).ne'] at this
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  rw [integral_div, integral_add ((hG i).integrable_sq.div_const _)
    ((hR i).integrable_sq.const_mul _), integral_div, integral_const_mul] at h
  rw [norm_mul, Real.norm_of_nonneg hri.le]
  refine (mul_le_mul_of_nonneg_left h hri.le).trans ?_
  have hrq : r i = √(r i) ^ 2 := (sq_sqrt hri.le).symm
  have h1 : (∫ ω, G i ω ^ 2 ∂P i) ≤ A / √(r i) ^ 2 := by
    rw [← hrq, le_div_iff₀ hri]; linarith
  have h2 : ∫ ω, R i ω ^ 2 ∂P i ≤ max C 0 ^ 2 * B / (√(r i) ^ 2) ^ 2 := by rwa [← hrq]
  calc r i * (((∫ ω, G i ω ^ 2 ∂P i) / √(r i)
        + √(r i) * ∫ ω, R i ω ^ 2 ∂P i) / 2)
      ≤ √(r i) ^ 2 * ((A / √(r i) ^ 2 / √(r i)
        + √(r i) * (max C 0 ^ 2 * B / (√(r i) ^ 2) ^ 2)) / 2) := by
        rw [← hrq]; rw [← hrq] at h1 h2; gcongr
    _ = _ := by field_simp

/-- **First order expansion of a reweighted mean.** Let `Y i` concentrate at `y` with
`E‖Y - y‖⁴ = O(r⁻²)`, let `F i` have mean `f` and variance `O(r⁻¹)`, and let `w` be bounded on a
set carrying `Y i`, `C²` at `y`, with `w y ≠ 0`. If `r E[(F - f) Dw(y)(Y - y)] → c`, then
`r (E[F w(Y)] / E[w(Y)] - f) → c / w y`. -/
theorem tendsto_mul_reweighted_mean_sub [MeasurableSpace E] [BorelSpace E] {F : ∀ i, Ω i → ℝ}
    {w : E → ℝ} {s : Set E} {M f c A : ℝ}
    (hw : ContDiffAt ℝ 2 w y) (hwm : Measurable w) (hwb : ∀ t ∈ s, ‖w t‖ ≤ M) (hwy : w y ≠ 0)
    (hr : Tendsto r l atTop) (hYs : ∀ i, ∀ᵐ ω ∂P i, Y i ω ∈ s)
    (hF : ∀ i, MemLp (F i) 2 (P i)) (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hmean : ∀ i, ∫ ω, F i ω ∂P i = f)
    (hA : ∀ᶠ i in l, r i * ∫ ω, (F i ω - f) ^ 2 ∂P i ≤ A)
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B)
    (hc : Tendsto (fun i => r i * ∫ ω, (F i ω - f) * fderiv ℝ w y (Y i ω - y) ∂P i) l (𝓝 c)) :
    Tendsto (fun i => r i * ((∫ ω, F i ω * w (Y i ω) ∂P i) / (∫ ω, w (Y i ω) ∂P i) - f)) l
      (𝓝 (c / w y)) := by
  obtain ⟨C, hC⟩ := hw.exists_norm_sub_sub_fderiv_le_mul_sq hwb
  set D := fderiv ℝ w y
  set R : ∀ i, Ω i → ℝ := fun i ω => w (Y i ω) - w y - D (Y i ω - y)
  have hYm : ∀ i, AEMeasurable (Y i) (P i) := fun i =>
    (((hY i).aestronglyMeasurable.aemeasurable.add_const y).congr
      (.of_forall fun ω => sub_add_cancel _ _))
  have hW : ∀ i, MemLp (fun ω => w (Y i ω)) 2 (P i) := fun i =>
    MemLp.of_bound (hwm.comp_aemeasurable (hYm i)).aestronglyMeasurable M
      ((hYs i).mono fun ω h => hwb _ h)
  have hDY : ∀ i, MemLp (fun ω => D (Y i ω - y)) 2 (P i) := fun i =>
    D.comp_memLp' ((hY i).mono_exponent (by norm_num))
  have hR : ∀ i, MemLp (R i) 2 (P i) := fun i => ((hW i).sub (memLp_const _)).sub (hDY i)
  have hRb : ∀ i, ∀ᵐ ω ∂P i, |R i ω| ≤ max C 0 * ‖Y i ω - y‖ ^ 2 := fun i =>
    (hYs i).mono fun ω h => (hC _ h).trans (by gcongr; exact le_max_left _ _)
  have hwint := tendsto_integral_weight D hr hY hB (fun i => (hW i).integrable one_le_two) hRb
  have hrem := tendsto_mul_integral_mul_remainder (G := fun i ω => F i ω - f) hr hY
    (fun i => (hF i).sub (memLp_const _)) hR hRb hA hB
  have hlim := (hc.add hrem).div hwint hwy
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hwint.eventually_ne hwy] with i hi
  have hFf : MemLp (fun ω => F i ω - f) 2 (P i) := (hF i).sub (memLp_const _)
  have hsplit : ∫ ω, F i ω * w (Y i ω) ∂P i - f * ∫ ω, w (Y i ω) ∂P i
      = ∫ ω, (F i ω - f) * D (Y i ω - y) ∂P i + ∫ ω, (F i ω - f) * R i ω ∂P i := by
    have i1 : Integrable (fun ω => F i ω * w (Y i ω)) (P i) := (hF i).integrable_mul (hW i)
    have i2 : Integrable (fun ω => (F i ω - f) * D (Y i ω - y)) (P i) := hFf.integrable_mul (hDY i)
    have i3 : Integrable (fun ω => (F i ω - f) * R i ω) (P i) := hFf.integrable_mul (hR i)
    have h0 : ∫ ω, (F i ω - f) * w y ∂P i = 0 := by
      rw [integral_mul_const, integral_sub ((hF i).integrable one_le_two) (integrable_const _),
        hmean, integral_const, probReal_univ, one_smul, sub_self, zero_mul]
    rw [← integral_const_mul, ← integral_sub i1 (((hW i).integrable one_le_two).const_mul _),
      ← integral_add i2 i3, ← sub_zero (∫ ω, _ - _ ∂P i), ← h0,
      ← integral_sub (i1.sub' (((hW i).integrable one_le_two).const_mul _))
        ((hFf.integrable one_le_two).mul_const _)]
    exact integral_congr_ae (.of_forall fun ω => by simp only [R]; ring)
  simp only [Pi.div_apply]
  rw [← mul_add, ← hsplit]
  field_simp

omit [NormedSpace ℝ E] in
/-- The second order remainder of an expectation is negligible at the scale `r`. -/
private lemma tendsto_mul_integral_taylor_remainder
    {R : E → ℝ} {s : Set E} {C : ℝ} (hr : Tendsto r l atTop)
    (hYs : ∀ i, ∀ᵐ ω ∂P i, Y i ω ∈ s) (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B)
    (hsmall : R =o[𝓝 y] fun t => ‖t - y‖ ^ 2) (hC : ∀ t ∈ s, ‖R t‖ ≤ C * ‖t - y‖ ^ 2)
    (h2 : ∀ᶠ i in l, ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i ≤ (1 + B) / 2 * (r i)⁻¹) :
    Tendsto (fun i => r i * ∫ ω, R (Y i ω) ∂P i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set K := max ((1 + B) / 2) 0 with hK
  set ε := η / (2 * (K + 1)) with hε
  have hK0 : 0 ≤ K := le_max_right _ _
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.def hε0)
  set C' := max C 0 / δ ^ 2
  have hbound : ∀ t ∈ s, ‖R t‖ ≤ ε * ‖t - y‖ ^ 2 + C' * ‖t - y‖ ^ 4 := by
    intro t ht
    rcases lt_or_ge (dist t y) δ with h | h
    · have := hball h
      rw [Real.norm_of_nonneg (sq_nonneg ‖t - y‖)] at this
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : δ ^ 2 ≤ ‖t - y‖ ^ 2 := by
        rw [← dist_eq_norm]; exact pow_le_pow_left₀ hδ.le h 2
      refine ((hC t ht).trans ?_).trans (le_add_of_nonneg_left (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc C * ‖t - y‖ ^ 2 * δ ^ 2 ≤ max C 0 * ‖t - y‖ ^ 2 * ‖t - y‖ ^ 2 := by
            gcongr; exact le_max_left _ _
        _ = max C 0 * ‖t - y‖ ^ 4 := by ring
  have htail : ∀ᶠ i in l, C' * max B 0 * (r i)⁻¹ < η / 2 := by
    have h := hr.inv_tendsto_atTop.const_mul (C' * max B 0)
    rw [mul_zero] at h
    exact h.eventually_lt_const (half_pos hη)
  filter_upwards [hB, h2, htail, hr.eventually_gt_atTop 0] with i hi h2i hti hri
  obtain ⟨-, i2, i4⟩ := integrable_norm_pow_of_memLp_four i (hY i)
  have hR : ‖∫ ω, R (Y i ω) ∂P i‖
      ≤ ε * ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i + C' * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul _) (i4.const_mul _)]
    exact norm_integral_le_of_norm_le ((i2.const_mul _).add (i4.const_mul _))
      ((hYs i).mono fun ω h => hbound _ h)
  rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hri.le]
  have hsq : r i * (ε * ∫ ω, ‖Y i ω - y‖ ^ 2 ∂P i) ≤ ε * K := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2i hε0.le) hri.le).trans ?_
    rw [show r i * (ε * ((1 + B) / 2 * (r i)⁻¹)) = ε * ((1 + B) / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε0.le
  have hfour : r i * (C' * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i) ≤ C' * max B 0 * (r i)⁻¹ := by
    rw [show r i * (C' * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i)
      = C' * (r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i) * (r i)⁻¹ by field_simp]
    have : (0 : ℝ) ≤ C' := by positivity
    gcongr
    exact hi.trans (le_max_left _ _)
  have hεK : ε * K < η / 2 := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine (mul_le_mul_of_nonneg_left hR hri.le).trans_lt ?_
  rw [mul_add]
  linarith

/-- **The second order delta method for expectations.** Let `Y i` have mean `y` with
`E‖Y - y‖⁴ = O(r⁻²)` and let `h` grow at most quadratically on a set carrying `Y i` and be `C²`
at `y`. If
`r E[D²h(y)(Y - y, Y - y)] → c`, then `r (E h(Y) - h y) → c / 2`. -/
theorem tendsto_mul_integral_comp_sub [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℝ} {s : Set E} {M c : ℝ} (hh : ContDiffAt ℝ 2 h y) (hhm : Measurable h)
    (hhb : ∀ t ∈ s, ‖h t‖ ≤ M * (1 + ‖t - y‖ ^ 2))
    (hr : Tendsto r l atTop) (hYs : ∀ i, ∀ᵐ ω ∂P i, Y i ω ∈ s)
    (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i)) (hmean : ∀ i, ∫ ω, Y i ω - y ∂P i = 0)
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B)
    (hc : Tendsto (fun i => r i * ∫ ω, fderiv ℝ (fderiv ℝ h) y (Y i ω - y) (Y i ω - y) ∂P i)
      l (𝓝 c)) :
    Tendsto (fun i => r i * ((∫ ω, h (Y i ω) ∂P i) - h y)) l (𝓝 (c / 2)) := by
  obtain ⟨C, hC⟩ := hh.exists_norm_sub_sub_fderiv_le_mul_sq_of_growth hhb
  set D := fderiv ℝ h y
  set H := fderiv ℝ (fderiv ℝ h) y
  set R : E → ℝ := fun t => h t - h y - D (t - y) - 2⁻¹ * H (t - y) (t - y) with hRdef
  have hH : ∀ u : E, ‖H u u‖ ≤ ‖H‖ * ‖u‖ ^ 2 := fun u => by
    rw [sq, ← mul_assoc]; exact H.le_opNorm₂ u u
  have hrem : Tendsto (fun i => r i * ∫ ω, R (Y i ω) ∂P i) l (𝓝 0) := by
    refine tendsto_mul_integral_taylor_remainder (C := C + ‖H‖) hr hYs hY hB
      hh.isLittleO_sub_taylor_two (fun t ht => ?_) (eventually_integral_norm_sub_sq_le hr hY hB)
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, norm_mul]
    refine add_le_add (hC t ht) ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hH _))
    norm_num
  have hlim := hrem.add (hc.div_const 2)
  rw [zero_add] at hlim
  refine hlim.congr fun i => ?_
  have hm : AEStronglyMeasurable (fun ω => Y i ω - y) (P i) := (hY i).aestronglyMeasurable
  have hYm : AEMeasurable (Y i) (P i) :=
    (hm.aemeasurable.add_const y).congr (.of_forall fun ω => sub_add_cancel _ _)
  have ih : Integrable (fun ω => h (Y i ω)) (P i) :=
    (((integrable_const (1 : ℝ)).add (integrable_norm_pow_of_memLp_four i (hY i)).2.1).const_mul
      M).mono' (hhm.comp_aemeasurable hYm).aestronglyMeasurable
      ((hYs i).mono fun ω hω => hhb _ hω)
  have iD : Integrable (fun ω => D (Y i ω - y)) (P i) :=
    D.integrable_comp ((hY i).integrable (by norm_num))
  have iH : Integrable (fun ω => H (Y i ω - y) (Y i ω - y)) (P i) :=
    ((integrable_norm_pow_of_memLp_four i (hY i)).2.1.const_mul ‖H‖).mono'
      (H.aestronglyMeasurable_comp₂ hm hm) (.of_forall fun ω => hH _)
  have hsplit : ∫ ω, R (Y i ω) ∂P i
      = (∫ ω, h (Y i ω) ∂P i) - h y - 2⁻¹ * ∫ ω, H (Y i ω - y) (Y i ω - y) ∂P i := by
    simp only [hRdef]
    rw [integral_sub ((ih.sub' (integrable_const _)).sub' iD) (iH.const_mul _),
      integral_sub (ih.sub' (integrable_const _)) iD, integral_sub ih (integrable_const _),
      D.integral_comp_comm ((hY i).integrable (by norm_num)), hmean, map_zero, sub_zero,
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hsplit]
  ring

/-- The second derivative on the diagonal of `(g - g y) w` at `y`. -/
private lemma fderiv_fderiv_sub_const_mul_apply {g w : E → ℝ} (hg : ContDiffAt ℝ 2 g y)
    (hw : ContDiffAt ℝ 2 w y) (u : E) :
    fderiv ℝ (fderiv ℝ fun t => (g t - g y) * w t) y u u
      = w y * fderiv ℝ (fderiv ℝ g) y u u + 2 * (fderiv ℝ g y u * fderiv ℝ w y u) := by
  have hd : ∀ f : E → ℝ, ContDiffAt ℝ 2 f y → HasFDerivAt f (fderiv ℝ f y) y ∧
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun f hf =>
    ⟨(hf.differentiableAt (by norm_num)).hasFDerivAt,
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt⟩
  have h1 : fderiv ℝ (fun t => (g t - g y) * w t)
      =ᶠ[𝓝 y] fun t => (g t - g y) • fderiv ℝ w t + w t • fderiv ℝ g t := by
    filter_upwards [hg.eventually (by simp), hw.eventually (by simp)] with t htg htw
    exact (((htg.differentiableAt (by norm_num)).hasFDerivAt.sub_const (g y)).mul
      (htw.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h2 := (((hd g hg).1.sub_const (g y)).smul (hd w hw).2).add
    ((hd w hw).1.smul (hd g hg).2)
  rw [h1.fderiv_eq, HasFDerivAt.fderiv (f := fun t => (g t - g y) • fderiv ℝ w t
    + w t • fderiv ℝ g t) h2]
  simp [ContinuousLinearMap.smulRight_apply]
  ring

omit [NormedSpace ℝ E] [∀ i, IsProbabilityMeasure (P i)] in
/-- A centred observable of quadratic growth times a bounded weight has quadratic growth. -/
private lemma norm_sub_mul_le_of_growth {g w : E → ℝ} {s : Set E} {Mg Mw : ℝ}
    (hgb : ∀ t ∈ s, ‖g t‖ ≤ Mg * (1 + ‖t - y‖ ^ 2)) (hwb : ∀ t ∈ s, ‖w t‖ ≤ Mw) (t : E)
    (ht : t ∈ s) (a : ℝ) :
    ‖(g t - a) * w t‖ ≤ (max Mg 0 + ‖a‖) * max Mw 0 * (1 + ‖t - y‖ ^ 2) := by
  have h : ‖g t - a‖ ≤ (max Mg 0 + ‖a‖) * (1 + ‖t - y‖ ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((hgb t ht).trans (by gcongr; exact le_max_left _ _))
      (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  rw [norm_mul, mul_right_comm]
  exact mul_le_mul h ((hwb t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)

/-- **The second order delta method for reweighted means.** Let `Y i` have mean `y` with
`E‖Y - y‖⁴ = O(r⁻²)`, let the weight `w` be bounded and the observable `g` grow at most
quadratically on a set carrying `Y i`, both `C²` at `y`, with `w y ≠ 0`. If `r E[D²g(y)(Y - y, Y -
  y)] → c₁` and
`r E[Dg(y)(Y - y) Dw(y)(Y - y)] → c₂`, then
`r (E[g(Y) w(Y)] / E[w(Y)] - g y) → c₁ / 2 + c₂ / w y`. -/
theorem tendsto_mul_reweighted_mean_comp_sub [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {g w : E → ℝ} {s : Set E} {Mg Mw c₁ c₂ : ℝ} (hg : ContDiffAt ℝ 2 g y)
    (hgm : Measurable g) (hgb : ∀ t ∈ s, ‖g t‖ ≤ Mg * (1 + ‖t - y‖ ^ 2))
    (hw : ContDiffAt ℝ 2 w y)
    (hwm : Measurable w) (hwb : ∀ t ∈ s, ‖w t‖ ≤ Mw) (hwy : w y ≠ 0) (hr : Tendsto r l atTop)
    (hYs : ∀ i, ∀ᵐ ω ∂P i, Y i ω ∈ s) (hY : ∀ i, MemLp (fun ω => Y i ω - y) 4 (P i))
    (hmean : ∀ i, ∫ ω, Y i ω - y ∂P i = 0)
    (hB : ∀ᶠ i in l, r i ^ 2 * ∫ ω, ‖Y i ω - y‖ ^ 4 ∂P i ≤ B)
    (hc₁ : Tendsto (fun i => r i * ∫ ω, fderiv ℝ (fderiv ℝ g) y (Y i ω - y) (Y i ω - y) ∂P i)
      l (𝓝 c₁))
    (hc₂ : Tendsto (fun i => r i * ∫ ω, fderiv ℝ g y (Y i ω - y) * fderiv ℝ w y (Y i ω - y) ∂P i)
      l (𝓝 c₂)) :
    Tendsto (fun i => r i * ((∫ ω, g (Y i ω) * w (Y i ω) ∂P i) / (∫ ω, w (Y i ω) ∂P i) - g y)) l
      (𝓝 (c₁ / 2 + c₂ / w y)) := by
  have hYm : ∀ i, AEMeasurable (Y i) (P i) := fun i =>
    (((hY i).aestronglyMeasurable.aemeasurable.add_const y).congr
      (.of_forall fun ω => sub_add_cancel _ _))
  have hint : ∀ (f : E → ℝ) (M : ℝ), Measurable f → (∀ t ∈ s, ‖f t‖ ≤ M) → ∀ i,
      Integrable (fun ω => f (Y i ω)) (P i) := fun f M hf hfb i =>
    .of_bound (hf.comp_aemeasurable (hYm i)).aestronglyMeasurable M
      ((hYs i).mono fun ω h => hfb _ h)
  have hsum : Tendsto (fun i => r i * ∫ ω, fderiv ℝ (fderiv ℝ fun t => (g t - g y) * w t) y
      (Y i ω - y) (Y i ω - y) ∂P i) l (𝓝 (w y * c₁ + 2 * c₂)) := by
    refine ((hc₁.const_mul (w y)).add (hc₂.const_mul 2)).congr fun i => ?_
    have hm := (hY i).aestronglyMeasurable
    have hD : ∀ f : E →L[ℝ] ℝ, MemLp (fun ω => f (Y i ω - y)) 2 (P i) := fun f =>
      f.comp_memLp' ((hY i).mono_exponent (by norm_num))
    set H := fderiv ℝ (fderiv ℝ g) y
    have iH : Integrable (fun ω => H (Y i ω - y) (Y i ω - y)) (P i) :=
      ((integrable_norm_pow_of_memLp_four i (hY i)).2.1.const_mul ‖H‖).mono'
        (H.aestronglyMeasurable_comp₂ hm hm)
        (.of_forall fun ω => by rw [sq, ← mul_assoc]; exact H.le_opNorm₂ _ _)
    have i2 : Integrable (fun ω => fderiv ℝ g y (Y i ω - y) * fderiv ℝ w y (Y i ω - y)) (P i) :=
      (hD _).integrable_mul (hD _)
    simp_rw [fderiv_fderiv_sub_const_mul_apply hg hw]
    rw [integral_add (iH.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hnum := tendsto_mul_integral_comp_sub (h := fun t => (g t - g y) * w t)
    ((hg.sub contDiffAt_const).mul hw) ((hgm.sub_const _).mul hwm)
    (fun t ht => norm_sub_mul_le_of_growth hgb hwb t ht (g y)) hr hYs hY hmean hB hsum
  obtain ⟨C, hC⟩ := hw.exists_norm_sub_sub_fderiv_le_mul_sq hwb
  have hden := tendsto_integral_weight (C := C) (fderiv ℝ w y) hr hY hB (hint w Mw hwm hwb)
    fun i => (hYs i).mono fun ω h => (hC _ h).trans (by gcongr; exact le_max_left _ _)
  have hlim := hnum.div hden hwy
  rw [show (w y * c₁ + 2 * c₂) / 2 / w y = c₁ / 2 + c₂ / w y by field_simp] at hlim
  refine hlim.congr' ((hden.eventually_ne hwy).mono fun i hi => ?_)
  have h1 : Integrable (fun ω => g (Y i ω) * w (Y i ω)) (P i) := by
    refine (((integrable_const (1 : ℝ)).add
      (integrable_norm_pow_of_memLp_four i (hY i)).2.1).const_mul
      ((max Mg 0 + ‖(0 : ℝ)‖) * max Mw 0)).mono'
      ((hgm.mul hwm).comp_aemeasurable (hYm i)).aestronglyMeasurable ((hYs i).mono fun ω h => ?_)
    simpa only [sub_zero, Pi.add_apply] using norm_sub_mul_le_of_growth hgb hwb _ h 0
  have h2 := (hint w Mw hwm hwb i).const_mul (g y)
  simp only [Pi.div_apply, sub_self, zero_mul, sub_zero]
  simp_rw [sub_mul]
  rw [integral_sub h1 h2, integral_const_mul]
  field_simp


end Expansion

end MeasureTheory

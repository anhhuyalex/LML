/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogConcaveCavityMean
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Violations of the constraints in a Gibbs measure with a steep penalty

Let `μ` be a probability measure and let `U = ∑ k, u k (S k ·)` be an energy with penalties
`u k ≤ 0` that are steep below the levels `τ k`. The sum of the violations `(τ k - S k x)₊` is small
under the Gibbs measure of `U`, because the mean energy is at most `-log Z`. For the sum of the
squares this is not enough, since one constraint could be violated by an amount of order `√N`. This
file shows that a bound on the fourth moments of the violations excludes it: the points with a small
sum of the squares carry at least half of the mass of the Gibbs measure.

## Main results

* `SpinGlasses.half_mul_le_measureReal_sum_violation_sq_le`: from fourth moments to the squares.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- The square of a violation, bounded by its energy and its fourth power. -/
private theorem violation_sq_le {u : ℝ → ℝ} (hu0 : ∀ y, u y ≤ 0) {τ d e T : ℝ} (he : 0 ≤ e)
    (hd : 0 ≤ d) (hT : 0 < T) (hpen : ∀ y, τ - y ≤ d - e * u y) (y : ℝ) :
    max (τ - y) 0 ^ 2 ≤ T * (d - e * u y) + max (τ - y) 0 ^ 4 / T ^ 2 := by
  set a := max (τ - y) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a ≤ d - e * u y := max_le (hpen _)
    (by linarith only [hd, mul_nonneg he (neg_nonneg.2 (hu0 y))])
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha1 hT.le) le_rfl)
  rcases le_total a T with h | h
  · have h2 := mul_le_mul_of_nonneg_right h ha0
    have h3 : 0 ≤ a ^ 4 / T ^ 2 := by positivity
    linarith only [h2, h3]
  · have h3 : a ^ 2 ≤ a ^ 4 / T ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le h 2) (sq_nonneg a)
      linarith only [this]
    have h4 : 0 ≤ T * a := by positivity
    linarith only [h3, h4]

/-- A Gibbs measure with nonpositive energy, multiplied by its partition function, is at most the
reference measure. -/
private theorem integral_exp_mul_tilted_real_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {U : α → ℝ} (hU0 : ∀ x, U x ≤ 0) (hZ : 0 < ∫ x, Real.exp (U x) ∂μ)
    {B : Set α} (hB : MeasurableSet B) :
    (∫ x, Real.exp (U x) ∂μ) * (μ.tilted U).real B ≤ μ.real B := by
  rw [← integral_indicator_one hB, integral_tilted, ← integral_const_mul,
    ← integral_indicator_one hB]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((integrable_const (1 : ℝ)).indicator hB) (ae_of_all _ fun x => ?_)
  · exact mul_nonneg hZ.le (smul_nonneg (div_nonneg (Real.exp_pos _).le hZ.le)
      (indicator_nonneg (fun _ _ => zero_le_one) _))
  · by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
      rw [mul_div_cancel₀ _ hZ.ne']
      exact Real.exp_le_one_iff.2 (hU0 x)
    · simp [indicator_of_notMem hx]

/-- **From fourth moments of the violations to their squares.** Let `U = ∑ k, u k (S k ·)`
with `u k ≤ 0` and `τ k - y ≤ d - e * u k y`, so that a violation larger than `d` costs energy. If
the sum of the fourth powers of the violations has mean at most `Q` under the Gibbs measure of `U`,
and `T (d m + e (-log Z)) + Q / T ^ 2 ≤ η / 2` for the number
`m` of the constraints, then the points at which the sum of the squares of
the violations is at most `η` have measure at least `Z / 2`. -/
theorem half_mul_le_measureReal_sum_violation_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {S : ι → α → ℝ}
    (hS : ∀ k, Measurable (S k)) {u : ι → ℝ → ℝ} (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k y, u k y ≤ 0) {τ : ι → ℝ} {d e Q T η : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) (hT : 0 < T)
    (hη : 0 < η) (hpen : ∀ k y, τ k - y ≤ d - e * u k y)
    (hi4 : ∀ k, Integrable (fun x => max (τ k - S k x) 0 ^ 4) (μ.tilted fun x => ∑ k, u k (S k x)))
    (h4 : ∑ k, ∫ x, max (τ k - S k x) 0 ^ 4 ∂(μ.tilted fun x => ∑ k, u k (S k x)) ≤ Q)
    (hconst : T * (d * Fintype.card ι + e * -Real.log (∫ x, Real.exp (∑ k, u k (S k x)) ∂μ)) +
      Q / T ^ 2 ≤ η / 2) :
    1 / 2 * ∫ x, Real.exp (∑ k, u k (S k x)) ∂μ ≤
      μ.real {x | ∑ k, max (τ k - S k x) 0 ^ 2 ≤ η} := by
  set U : α → ℝ := fun x => ∑ k, u k (S k x) with hU
  have hUm : Measurable U := Finset.measurable_sum _ fun k _ => (hu k).comp (hS k)
  have hU0 (x : α) : U x ≤ 0 := Finset.sum_nonpos fun k _ => hu0 k _
  have hexp : Integrable (fun x => Real.exp (U x)) μ :=
    Integrable.of_bound hUm.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (hU0 x))
  have hprob : IsProbabilityMeasure (μ.tilted U) := isProbabilityMeasure_tilted hexp
  obtain ⟨hiU, hmU⟩ := integral_neg_tilted_le_neg_log (μ := μ) hUm hU0
  set Z := ∫ x, Real.exp (U x) ∂μ with hZ
  have hZ0 : 0 < Z := integral_exp_pos hexp
  set F : α → ℝ := fun x => ∑ k, max (τ k - S k x) 0 ^ 2 with hF
  have hFm : Measurable F := by fun_prop
  have hF0 (x : α) : 0 ≤ F x := by positivity
  set F' : α → ℝ := fun x => T * (d * Fintype.card ι + e * -U x) +
    (∑ k, max (τ k - S k x) 0 ^ 4) / T ^ 2 with hF'
  have hi1 : Integrable (fun x => T * (d * Fintype.card ι + e * -U x)) (μ.tilted U) :=
    ((integrable_const _).add (hiU.const_mul e)).const_mul T
  have hi2 : Integrable (fun x => (∑ k, max (τ k - S k x) 0 ^ 4) / T ^ 2) (μ.tilted U) :=
    (integrable_finsetSum _ fun k _ => hi4 k).div_const _
  have hiF' : Integrable F' (μ.tilted U) := hi1.add hi2
  have hFF' (x : α) : F x ≤ F' x := by
    refine (Finset.sum_le_sum fun k _ =>
      violation_sq_le (hu0 k) he hd hT (hpen k) (S k x)).trans_eq ?_
    simp only [hF', hU, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
    ring
  have hmean : ∫ x, F' x ∂μ.tilted U ≤ η / 2 := by
    refine le_trans ?_ hconst
    simp only [hF', integral_add hi1 hi2, integral_const_mul,
      integral_const_add_of_isProbabilityMeasure _ _ _ (hiU.const_mul e), integral_div,
      integral_finsetSum _ fun k _ => hi4 k]
    gcongr
  -- Markov's inequality under the Gibbs measure
  have hmarkov : (μ.tilted U).real {x | η ≤ F' x} ≤ 1 / 2 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (hF0 x).trans (hFF' x))
      hiF' η
    have h2 : η * (μ.tilted U).real {x | η ≤ F' x} ≤ η * (1 / 2) := by linarith only [h1, hmean]
    exact le_of_mul_le_mul_left h2 hη
  have hgood : 1 / 2 ≤ (μ.tilted U).real {x | F x ≤ η} := by
    have h1 : {x | η ≤ F' x}ᶜ ⊆ {x | F x ≤ η} := fun x hx =>
      (hFF' x).trans (not_le.1 hx).le
    refine le_trans ?_ (measureReal_mono h1)
    rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
    linarith only [hmarkov]
  have hcomp := integral_exp_mul_tilted_real_le hU0 hZ0 (measurableSet_le hFm measurable_const :
    MeasurableSet {x | F x ≤ η})
  linarith only [hcomp, mul_le_mul_of_nonneg_left hgood hZ0.le]

end SpinGlasses

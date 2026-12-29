/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductChernoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ShiftedGaussian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Large and small balls for product measures

Let `w` have `n` independent real coordinates. If the exponential moments of the squares of the
coordinates are bounded, then `|w| ^ 2 ≥ d n` with a probability of at most `exp (-β n)`, for a
large `d`. If the laws of the coordinates have densities of at most `D`, then a ball of radius
`√(θ n)` around any point has a probability of at most `exp (-β n)`, for a small `θ`. The second
bound remains true if only the coordinates in a set of `(1 - ρ) n` indices are counted, and if every
coordinate is replaced by a function of it, for example a truncation, that differs from the
coordinate with a small probability.

## Main results

* `ProbabilityTheory.measureReal_mul_card_le_sum_sq_le`: the complement of a large ball.
* `ProbabilityTheory.exists_forall_measureReal_lt_abs_le_of_integral_exp_sq`: the same for one
  coordinate, uniformly in the law.
* `ProbabilityTheory.integral_exp_neg_mul_sq_sub_le_of_le_smul_volume`: the Laplace transform of
  the squared distance to a point for one coordinate.
* `ProbabilityTheory.exists_forall_measureReal_sum_sq_sub_le_mul_card_le`: small balls.

## References

* M. Rudelson, R. Vershynin, *Small ball probabilities for linear images of high-dimensional
  distributions*, Int. Math. Res. Not. (2015), for bounds of this kind.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- **A product measure outside a large ball.** If `∫ exp (s x ^ 2) ≤ C` for every coordinate, then
the squared length is at least `(β + C) / s` times the dimension with a probability of at most
`exp (-β n)`. -/
theorem measureReal_mul_card_le_sum_sq_le {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {s C : ℝ} (hs : 0 < s)
    (hi : ∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (μ i))
    (hC : ∀ i, ∫ x, Real.exp (s * x ^ 2) ∂μ i ≤ C) (β : ℝ) :
    (Measure.pi μ).real {w | (β + C) / s * Fintype.card ι ≤ ∑ i, w i ^ 2} ≤
      Real.exp (-(β * Fintype.card ι)) := by
  refine (measureReal_mono fun w hw => ?_).trans ((measureReal_le_sum_le_exp_neg_mul_pow
    (f := fun _ x => s * x ^ 2) (I := Finset.univ) (fun i _ => hi i)
    (fun i _ => (hC i).trans ((lt_add_one C).le.trans (Real.add_one_le_exp C)))
    ((β + C) * Fintype.card ι)).trans_eq ?_)
  · rw [mem_ofPred_eq, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw hs.le)
    field_simp
  · rw [Finset.card_univ, ← Real.exp_natCast_mul, ← Real.exp_add]
    ring_nf

/-- If `∫ exp (s x ^ 2) ≤ C`, then `|x| > R` has a small probability for a large `R`, which depends
only on `s` and `C`. -/
theorem exists_forall_measureReal_lt_abs_le_of_integral_exp_sq {s p : ℝ} (C : ℝ) (hs : 0 < s)
    (hp : 0 < p) : ∃ R > 0, ∀ {μ : Measure ℝ} [IsFiniteMeasure μ],
      Integrable (fun x => Real.exp (s * x ^ 2)) μ → ∫ x, Real.exp (s * x ^ 2) ∂μ ≤ C →
        μ.real {x | R < |x|} ≤ p := by
  have hlim : Filter.Tendsto (fun R : ℝ => Real.exp (s * R ^ 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hs)
  obtain ⟨R, hR, hR0⟩ := ((hlim.eventually_ge_atTop (C / p)).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, fun {μ} _ hi hC => ?_⟩
  have h1 := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => (Real.exp_pos _).le) hi
    (Real.exp (s * R ^ 2))).trans hC
  have h2 : μ.real {x | R < |x|} ≤ μ.real {x | Real.exp (s * R ^ 2) ≤ Real.exp (s * x ^ 2)} :=
    measureReal_mono fun x (hx : R < |x|) => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (sq_le_sq.2 ((abs_of_pos hR0).trans_le hx.le)) hs.le)
  refine h2.trans (le_of_mul_le_mul_left ?_ (Real.exp_pos (s * R ^ 2)))
  exact h1.trans ((div_le_iff₀ hp).1 hR)

/-- **The squared distance to a point for one coordinate.** Let the law `μ` have a density of at
most `D`. For every `c` and every function `h`,
`∫ exp (-l (h x - c) ^ 2) ≤ μ {h x ≠ x} + D √(π / l)`. -/
theorem integral_exp_neg_mul_sq_sub_le_of_le_smul_volume {μ : Measure ℝ} [IsFiniteMeasure μ]
    {D : ℝ≥0} (hμ : μ ≤ D • volume) {h : ℝ → ℝ} (hh : Measurable h) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    ∫ x, Real.exp (-l * (h x - c) ^ 2) ∂μ ≤ μ.real {x | h x ≠ x} + D * √(Real.pi / l) := by
  have hA : MeasurableSet {x | h x ≠ x} := (measurableSet_eq_fun hh measurable_id).compl
  have h1 : Integrable (fun x : ℝ => Real.exp (-l * (x - c) ^ 2)) (D • volume) :=
    (integrable_exp_neg_mul_sq_sub hl c).smul_measure_nnreal
  have h2 : Integrable ({x | h x ≠ x}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator hA
  have h3 (x : ℝ) : Real.exp (-l * (h x - c) ^ 2) ≤
      {x | h x ≠ x}.indicator (fun _ => (1 : ℝ)) x + Real.exp (-l * (x - c) ^ 2) := by
    by_cases hx : h x = x
    · simp [hx]
    · rw [indicator_of_mem (show x ∈ {x | h x ≠ x} from hx)]
      exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (h x - c)]))
        (Real.exp_pos _).le
  refine (integral_mono_of_nonneg (.of_forall fun x => (Real.exp_pos _).le)
    (h2.add (h1.mono_measure hμ)) (.of_forall h3)).trans ?_
  rw [integral_add' h2 (h1.mono_measure hμ), integral_indicator_const _ hA, smul_eq_mul, mul_one]
  refine add_le_add_right ((integral_mono_measure hμ (.of_forall fun x => (Real.exp_pos _).le)
    h1).trans_eq ?_) _
  rw [integral_smul_nnreal_measure, integral_exp_neg_mul_sq_sub, NNReal.smul_def, smul_eq_mul]

/-- **Small balls of a product measure.** Let the coordinates be independent, with densities of at
most `D`. For every `β` and every `ρ < 1` there are `p > 0` and `θ > 0` such that the following
holds in every dimension `n`: if each function `h i` satisfies `h i x = x` up to a probability of
`p`, then for every point `c` and every set `I` of at least `(1 - ρ) n` indices the probability of
`∑ i ∈ I, (h i (w i) - c i) ^ 2 ≤ θ n` is at most `exp (-β n)`. -/
theorem exists_forall_measureReal_sum_sq_sub_le_mul_card_le {ρ : ℝ} (D : ℝ≥0) (β : ℝ)
    (hρ : ρ < 1) : ∃ p > 0, ∃ θ > 0, ∀ {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (μ i)] {h : ι → ℝ → ℝ}, (∀ i, μ i ≤ D • volume) →
      (∀ i, Measurable (h i)) → (∀ i, (μ i).real {x | h i x ≠ x} ≤ p) → ∀ (c : ι → ℝ)
      (I : Finset ι), (1 - ρ) * Fintype.card ι ≤ I.card →
        (Measure.pi μ).real {w | ∑ i ∈ I, (h i (w i) - c i) ^ 2 ≤ θ * Fintype.card ι} ≤
          Real.exp (-(β * Fintype.card ι)) := by
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ
  set L : ℝ := (|β| + 1) / (1 - ρ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hlim : Filter.Tendsto (fun l : ℝ => D * √(Real.pi / l)) Filter.atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp
      (Filter.tendsto_id.const_div_atTop Real.pi)).const_mul (D : ℝ)
  obtain ⟨l, hl1, hl⟩ := ((hlim.eventually_le_const (half_pos (Real.exp_pos (-L)))).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨Real.exp (-L) / 2, by positivity, l⁻¹, by positivity, ?_⟩
  intro ι _ μ _ h hμ hh hp c I hI
  have hint (i : ι) : Integrable (fun x => Real.exp (-l * (h i x - c i) ^ 2)) (μ i) :=
    .of_bound (((hh i).sub_const _).pow_const 2 |>.const_mul _).exp.aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (h i x - c i)]))
  refine (measureReal_mono fun w hw => ?_).trans ((measureReal_le_sum_le_exp_neg_mul_pow
    (f := fun i x => -l * (h i x - c i) ^ 2) (I := I) (q := Real.exp (-L)) (fun i _ => hint i)
    (fun i _ => (integral_exp_neg_mul_sq_sub_le_of_le_smul_volume (hμ i) (hh i) hl (c i)).trans
      (by linarith [hp i])) (-Fintype.card ι)).trans ?_)
  · rw [mem_ofPred_eq, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (show _ ≤ _ from hw) hl.le
    rw [mul_inv_cancel_left₀ hl.ne'] at h1
    linarith
  · rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hI hL0
    have h2 : L * ((1 - ρ) * Fintype.card ι) = (|β| + 1) * Fintype.card ι := by
      rw [hL]; field_simp
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self β) (Nat.cast_nonneg (α := ℝ)
      (Fintype.card ι))
    linarith

end ProbabilityTheory

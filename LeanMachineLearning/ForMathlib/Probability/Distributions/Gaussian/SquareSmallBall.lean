/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Probability.Distributions.Gaussian.SmallBall
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small ball bound for the square of a Gaussian

## Main results

* `ProbabilityTheory.measureReal_gaussianReal_sq_le_le_rpow`: `P (g² ≤ t) ≤ (t / v) ^ (1 / 2)`.
* `MeasureTheory.measureReal_pi_setOf_sum_le_le_prod`: a small ball for a sum of nonnegative
  independent terms is contained in a box.
* `ProbabilityTheory.measureReal_pi_gaussianReal_sum_sq_le_le_prod`: the squared norm of `d`
  independent centered Gaussians has small ball exponent `d / 2`.
-/

public section

open MeasureTheory
open scoped NNReal

/-- Under a product measure, the probability that a sum of nonnegative functions of the coordinates
is at most `t` is at most the product of the probabilities that each of them is at most `t`. -/
theorem MeasureTheory.measureReal_pi_setOf_sum_le_le_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsFiniteMeasure (μ i)] {f : ∀ i, α i → ℝ} (hf : ∀ i y, 0 ≤ f i y) (t : ℝ) :
    (Measure.pi μ).real {x | ∑ i, f i (x i) ≤ t} ≤ ∏ i, (μ i).real {y | f i y ≤ t} := by
  have hsub : {x : ∀ i, α i | ∑ i, f i (x i) ≤ t}
      ⊆ Set.univ.pi fun i => {y | f i y ≤ t} := fun x hx i _ =>
    (Finset.single_le_sum (f := fun i => f i (x i)) (fun j _ => hf j (x j))
      (Finset.mem_univ i)).trans hx
  refine (measureReal_mono hsub).trans_eq ?_
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

namespace ProbabilityTheory

/-- **The square of a centered Gaussian satisfies a small ball bound of exponent `1 / 2`**, as
used for negative moments of sample means of squares
(`integrable_rpow_neg_mean_pi_of_measureReal_le`). -/
theorem measureReal_gaussianReal_sq_le_le_rpow {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | x ^ 2 ≤ t} ≤ (t / v) ^ (1 / 2 : ℝ) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have e : {x : ℝ | x ^ 2 ≤ t} = Set.Icc (-√t) (√t) := by
    ext x
    exact Real.sq_le ht
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (TauCeti.Probability.gaussianReal_Icc_neg_le 0 hv √t)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [e, ← Real.sqrt_eq_rpow, measureReal_def]
  refine h.trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hv']
  have := mul_le_mul_of_nonneg_right (Real.two_le_pi) (mul_nonneg ht hv'.le)
  linear_combination this

/-- **The squared norm of independent centered Gaussians** has the small ball bound
`∏ i, (t / v i) ^ (1 / 2)`, which is `(t / v) ^ (d / 2)` for `d` coordinates of variance `v`. -/
theorem measureReal_pi_gaussianReal_sum_sq_le_le_prod {ι : Type*} [Fintype ι] {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun i => gaussianReal 0 (v i)).real {x | ∑ i, x i ^ 2 ≤ t}
      ≤ ∏ i, (t / v i) ^ (1 / 2 : ℝ) :=
  (measureReal_pi_setOf_sum_le_le_prod _ (fun _ y => sq_nonneg y) t).trans
    (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun i _ =>
      measureReal_gaussianReal_sq_le_le_rpow (hv i) ht)

end ProbabilityTheory

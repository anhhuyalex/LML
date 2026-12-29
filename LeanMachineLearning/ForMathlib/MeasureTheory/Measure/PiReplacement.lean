/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity.Finset

/-!
# Replacing the factors of a product measure one at a time

Let `μ` and `ν` be two families of probability measures. The integral of `f` against the product of
the `μ k` is compared with its integral against the product of the `ν k` by changing one factor at a
time. This is the general form of the Lindeberg replacement method: the coordinates are in arbitrary
measurable spaces, and the comparison of the two laws of one coordinate is a hypothesis.

## Main results

* `MeasureTheory.norm_integral_pi_update_sub_le_integral`: the change of the integral when one
  factor is replaced.
* `MeasureTheory.norm_integral_pi_sub_integral_pi_le_sum`: the change of the integral when all
  factors are replaced.

## References

* [R. van Handel, *Probability in High Dimension*, version of December 2016, proof of Theorem 9.2].
* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
-/

public section

open Function

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {X : ι → Type*} [∀ k, MeasurableSpace (X k)]

/-- **Replacing one factor of a product measure.** If, for all values `x` of the other coordinates,
the two laws `μ` and `ν` of the coordinate `k` give averages of `f` which differ by at most `B x`,
then the averages of `f` against the two product measures differ by at most the mean of `B`. -/
theorem norm_integral_pi_update_sub_le_integral (ρ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ρ i)] (k : ι) {μ ν : Measure (X k)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : (∀ i, X i) → E} {B : (∀ i, X i) → ℝ}
    (hB : Integrable B (Measure.pi ρ)) (hfμ : Integrable f (Measure.pi (update ρ k μ)))
    (hfν : Integrable f (Measure.pi (update ρ k ν)))
    (h : ∀ x, Integrable (fun y => f (update x k y)) μ → Integrable (fun y => f (update x k y)) ν →
      ‖(∫ y, f (update x k y) ∂μ) - ∫ y, f (update x k y) ∂ν‖ ≤ B x) :
    ‖(∫ x, f x ∂Measure.pi (update ρ k μ)) - ∫ x, f x ∂Measure.pi (update ρ k ν)‖ ≤
      ∫ x, B x ∂Measure.pi ρ := by
  have iμ := integrable_update_pi_update ρ k μ hfμ
  have iν := integrable_update_pi_update ρ k ν hfν
  rw [integral_pi_update_eq_integral_update ρ k μ hfμ,
    integral_pi_update_eq_integral_update ρ k ν hfν,
    ← integral_sub iμ.integral_prod_left iν.integral_prod_left]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [iμ.prod_right_ae, iν.prod_right_ae] with x hxμ hxν using h x hxμ hxν

/-- **Replacing all factors of a product measure.** Suppose that, for all values `x` of the other
coordinates, the laws `μ k` and `ν k` of the coordinate `k` give averages of `f` which differ by at
most `B k x`, and that the mean of `B k` is at most `K k` for every choice of the laws of the
coordinates from the two families. Then the averages of `f` against the products of the `μ k` and
of the `ν k` differ by at most `∑ₖ K k`. -/
theorem norm_integral_pi_sub_integral_pi_le_sum {μ ν : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {f : (∀ k, X k) → E}
    {B : ι → (∀ k, X k) → ℝ} {K : ι → ℝ}
    (hf : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hB : ∀ k, ∀ s : Finset ι, Integrable (B k) (Measure.pi (s.piecewise μ ν)))
    (hK : ∀ k, ∀ s : Finset ι, ∫ x, B k x ∂Measure.pi (s.piecewise μ ν) ≤ K k)
    (h : ∀ k x, Integrable (fun y => f (update x k y)) (μ k) →
      Integrable (fun y => f (update x k y)) (ν k) →
      ‖(∫ y, f (update x k y) ∂μ k) - ∫ y, f (update x k y) ∂ν k‖ ≤ B k x) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤ ∑ k, K k := by
  suffices key : ∀ s : Finset ι, ‖(∫ x, f x ∂Measure.pi (s.piecewise μ ν)) -
      ∫ x, f x ∂Measure.pi ν‖ ≤ ∑ k ∈ s, K k by simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν) s
    have e1 : (insert k s).piecewise μ ν = update (s.piecewise μ ν) k (μ k) :=
      Finset.piecewise_insert ..
    have e2 : update (s.piecewise μ ν) k (ν k) = s.piecewise μ ν := by
      rw [← Finset.piecewise_eq_of_notMem s μ ν hk, update_eq_self]
    have step := norm_integral_pi_update_sub_le_integral (s.piecewise μ ν) k (hB k s)
      (e1 ▸ hf (insert k s)) (e2.symm ▸ hf s) (h k)
    rw [← e1, e2] at step
    rw [Finset.sum_insert hk]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (step.trans (hK k s)) ih)

end MeasureTheory

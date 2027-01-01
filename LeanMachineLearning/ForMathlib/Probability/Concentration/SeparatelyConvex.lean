/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.SquaredDrops
import LeanMachineLearning.ForMathlib.Probability.ConvexPoincare
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The upper tail of Lipschitz functions that are convex in each variable

Let the independent coordinates have values in sets of diameter at most `D`, in arbitrary normed
spaces. A function which is convex in each variable separately and `L`-Lipschitz for the Euclidean
combination of the norms has a sub-Gaussian upper tail with variance proxy `(D L)²`. The number of
coordinates does not enter.

For functions of real variables that are jointly convex, both tails are bounded in
`ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith`.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_convexOn_update`: the exponential moments.
* `ProbabilityTheory.measureReal_integral_add_le_of_convexOn_update`: the tail bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.10.
-/

open Function MeasureTheory Set
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (P i)] {K : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} {L D : ℝ≥0}

/-- **Exponential moments of separately convex Lipschitz functions.** Let the coordinates have
values in sets `K i` of diameter at most `D`, and let `f` be convex in each variable on the product
of these sets and `L`-Lipschitz there for the Euclidean combination of the norms. Then
`E exp (t (f - E f)) ≤ exp ((D L)² t² / 2)` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) (hfm : Measurable f)
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) ((D * L) ^ 2) 0
      (Measure.pi P) := by
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ univ.pi K :=
    (Measure.ae_pi_of_ae hP).mono fun x hx i _ ↦ hx i
  refine hasSubgammaMGF_sub_integral_pi_of_sum_sq_max_le (v := (D * L) ^ 2) hfm ?_
  filter_upwards [hbox] with x hx
  filter_upwards [hbox] with y hy
  exact mod_cast sum_sq_max_sub_update_le_of_convexOn_update hf L.coe_nonneg D.coe_nonneg hL hx hy
    fun i ↦ hD i _ (hx i (mem_univ i)) _ (hy i (mem_univ i))

/-- **The upper tail of separately convex Lipschitz functions** (Boucheron, Lugosi and Massart,
Theorem 6.10, for real variables with values in `[0, 1]` and `L = 1`): under the assumptions of
`hasSubgammaMGF_sub_integral_pi_of_convexOn_update`, `P (f ≥ E f + t) ≤ exp (-t² / (2 (D L)²))` for
`t ≥ 0`. -/
theorem measureReal_integral_add_le_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) (hfm : Measurable f)
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤
      Real.exp (-t ^ 2 / (2 * (D * L) ^ 2)) := by
  simpa [le_sub_iff_add_le', neg_div] using
    (hasSubgammaMGF_sub_integral_pi_of_convexOn_update hf hfm hP hL hD).measureReal_ge_le ht

end ProbabilityTheory

end

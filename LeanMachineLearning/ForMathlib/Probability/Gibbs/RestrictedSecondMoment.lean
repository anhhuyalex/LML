/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Restricted second moments and random Gibbs measures

Let `E ω` be a random energy on a space `α` with a reference measure `μ`, let
`Z = ∫ exp (E ω a) ∂μ` be the partition function and `G = μ.tilted (E ω)` the Gibbs measure. For a
set `A` of pairs, `(G ⊗ G) A` is a quotient with the denominator `Z²`. If `Z` is unlikely to be
smaller than `z`, then the mean of `(G ⊗ G) A` is small as soon as the second moment of the
partition function, restricted to the pairs in `A`, is small compared to `z²`. This is the second
moment method for the overlap of two samples from the Gibbs measure.

## Main results

* `MeasureTheory.lintegral_tilted_prod_tilted_le`: the bound
  `𝔼 (G ⊗ G) A ≤ P (Z < z) + z⁻² ∫_A 𝔼 exp (E a + E b) d(μ ⊗ μ)`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- **The restricted second moment method for random Gibbs measures.** Let `E : Ω → α → ℝ` be
jointly measurable, `z > 0` and `A` a measurable set of pairs. The mean over `ω` of the probability
of `A` under two independent samples from `μ.tilted (E ω)` is at most the probability that the
partition function `∫ exp (E ω a) ∂μ` is smaller than `z`, plus `z⁻²` times the integral over `A` of
the mean of `exp (E ω a + E ω b)`. The measures `P` and `μ` are s-finite, and nothing has to be
integrable. -/
theorem lintegral_tilted_prod_tilted_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [SFinite P] (μ : Measure α) [SFinite μ] {E : Ω → α → ℝ}
    (hE : Measurable (Function.uncurry E)) {A : Set (α × α)} (hA : MeasurableSet A) {z : ℝ}
    (hz : 0 < z) :
    ∫⁻ ω, ((μ.tilted (E ω)).prod (μ.tilted (E ω))) A ∂P ≤
      P {ω | ∫ a, Real.exp (E ω a) ∂μ < z} + ENNReal.ofReal (z ^ 2)⁻¹ *
        ∫⁻ p in A, ∫⁻ ω, ENNReal.ofReal (Real.exp (E ω p.1 + E ω p.2)) ∂P ∂μ.prod μ := by
  have hZ : Measurable fun ω => ∫ a, Real.exp (E ω a) ∂μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun q : Ω × α => Real.exp (E q.1 q.2))
      hE.exp.stronglyMeasurable).measurable
  have hB : MeasurableSet {ω | ∫ a, Real.exp (E ω a) ∂μ < z} := measurableSet_lt hZ measurable_const
  have hE2 : Measurable fun q : Ω × α × α =>
      ENNReal.ofReal (Real.exp (E q.1 q.2.1 + E q.1 q.2.2)) :=
    ((hE.comp (measurable_fst.prodMk measurable_snd.fst)).add
      (hE.comp (measurable_fst.prodMk measurable_snd.snd))).exp.ennreal_ofReal
  have key (ω : Ω) : ((μ.tilted (E ω)).prod (μ.tilted (E ω))) A ≤
      {ω | ∫ a, Real.exp (E ω a) ∂μ < z}.indicator 1 ω + ENNReal.ofReal (z ^ 2)⁻¹ *
        ∫⁻ p in A, ENNReal.ofReal (Real.exp (E ω p.1 + E ω p.2)) ∂μ.prod μ := by
    have hm : Measurable (E ω) := hE.comp measurable_prodMk_left
    by_cases h : ∫ a, Real.exp (E ω a) ∂μ < z
    · rw [indicator_of_mem (by exact h), Pi.one_apply]
      refine le_add_right ((measure_mono (subset_univ _)).trans ?_)
      rw [← univ_prod_univ, Measure.prod_prod]
      exact mul_le_one prob_le_one prob_le_one
    · rw [indicator_of_notMem (by exact h), zero_add, ← lintegral_const_mul _ (by fun_prop)]
      rw [Measure.tilted, prod_withDensity (by fun_prop) (by fun_prop), withDensity_apply _ hA]
      refine lintegral_mono fun p => ?_
      have hz' := not_lt.1 h
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_div_comm, ← Real.exp_add, ← sq, div_eq_inv_mul]
      gcongr
  refine (lintegral_mono key).trans_eq ?_
  rw [lintegral_add_left (measurable_one.indicator hB), lintegral_indicator_one hB,
    lintegral_const_mul _ hE2.lintegral_prod_right', lintegral_lintegral_swap hE2.aemeasurable]

end MeasureTheory

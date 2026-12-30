/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogConcaveSublevel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.LogConcave

/-!
# The volume of an intersection of half-spaces with a ball

Let `A k` be finitely many linear forms on a Euclidean space. The volume of the set of the points
`x` with `A k x ≥ τ k` for all `k` and `‖x‖² ≤ r` is log-concave in the thresholds `τ` and the
squared radius `r` together. So, if `τ` is a convex combination of `τ'` and `τ''`, the volume for
`τ` is bounded below by the volumes for `τ'` and `τ''`. This compares the volumes for two families
of thresholds, without any order between them.

## Main results

* `MeasureTheory.logConcave_volume_halfspaces_ball`: the joint log-concavity.
* `MeasureTheory.volume_halfspaces_ball_rpow_mul_rpow_le`: the comparison of two families.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Finite κ]

/-- **The volume of an intersection of half-spaces with a ball is log-concave** in the thresholds
and the squared radius together. -/
theorem logConcave_volume_halfspaces_ball (A : κ → E →ₗ[ℝ] ℝ) :
    TauCeti.LogConcave fun p : (κ → ℝ) × ℝ =>
      volume {x : E | (∀ k, p.1 k ≤ A k x) ∧ ‖x‖ ^ 2 ≤ p.2} := by
  have hC : {z : (κ → ℝ) × E | ∀ k, z.1 k ≤ A k z.2} = ⋂ k, {z | z.1 k ≤ A k z.2} := ofPred_forall _
  have hconv : Convex ℝ {z : (κ → ℝ) × E | ∀ k, z.1 k ≤ A k z.2} := by
    intro x hx y hy a b ha hb _ k
    have h1 := mul_le_mul_of_nonneg_left (hx k) ha
    have h2 := mul_le_mul_of_nonneg_left (hy k) hb
    simpa using add_le_add h1 h2
  have hm : MeasurableSet {z : (κ → ℝ) × E | ∀ k, z.1 k ≤ A k z.2} := by
    have hA (k : κ) : Continuous (A k) := (A k).continuous_of_finiteDimensional
    rw [hC]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop)
      ((hA k).measurable.comp measurable_snd)
  have hf : ConvexOn ℝ {z : (κ → ℝ) × E | ∀ k, z.1 k ≤ A k z.2} fun z => ‖z.2‖ ^ 2 :=
    (((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).comp_linearMap
      (LinearMap.snd ℝ (κ → ℝ) E)).subset (subset_univ _) hconv
  exact hf.logConcave_measure_sublevel_prodMk
    (fun _ h0 h1 => TauCeti.hasPrekopaLeindler_volume E h0 h1) hm (by fun_prop)

/-- **Comparison of two families of thresholds.** For `0 < s ≤ 1`, the volume for the thresholds `τ`
is at least the product of the powers `1 - s` and `s` of the volumes for `τ'` and for
`τ' + (τ - τ') / s`. The squared radius is the convex combination of the two squared radii. -/
theorem volume_halfspaces_ball_rpow_mul_rpow_le (A : κ → E →ₗ[ℝ] ℝ) (τ τ' : κ → ℝ) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (r r' : ℝ) :
    volume {x : E | (∀ k, τ' k ≤ A k x) ∧ ‖x‖ ^ 2 ≤ r'} ^ (1 - s) *
        volume {x : E | (∀ k, τ' k + (τ k - τ' k) / s ≤ A k x) ∧ ‖x‖ ^ 2 ≤ r} ^ s ≤
      volume {x : E | (∀ k, τ k ≤ A k x) ∧ ‖x‖ ^ 2 ≤ (1 - s) * r' + s * r} := by
  have h := (logConcave_volume_halfspaces_ball A).rpow_mul_rpow_le (x := (τ', r'))
    (y := (fun k => τ' k + (τ k - τ' k) / s, r)) (sub_nonneg.2 hs1) hs.le (sub_add_cancel 1 s)
  refine h.trans_eq ?_
  have e (k : κ) : (1 - s) * τ' k + s * (τ' k + (τ k - τ' k) / s) = τ k := by
    field_simp
    ring
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]

end MeasureTheory

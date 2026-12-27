/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.CoveringExponent
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# The covering exponent of bounded sets in finite dimension

A subset of a ball of radius `r` in a real normed space of finite dimension `n` has covering numbers
at most `(4 r / ε) ^ n` at the radii `ε` up to its diameter, by Tau Ceti's volumetric bound
`(1 + 2 r / ε) ^ n`. In the terms of Mathlib, it has the covering exponent `n`.

## Main results

* `Metric.hasCoveringExponent_of_subset_closedBall`: bounded sets in finite dimension.
* `Isometry.hasCoveringExponent_of_image`: the covering exponent along an isometry.
* `NNReal.hasCoveringExponent_Iic`: the interval `[0, τ]`, with the constant `2 τ`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 5.13.
-/

public section

open Metric Module Set
open scoped ENNReal NNReal

/-- A set has the covering exponent of its image under an isometry. -/
theorem Isometry.hasCoveringExponent_of_image {T T' : Type*} [EMetricSpace T]
    [PseudoEMetricSpace T'] {f : T → T'} (hf : Isometry f) {A : Set T} {c : ℝ≥0∞} {d : ℝ}
    (h : HasCoveringExponent (f '' A) c d) : HasCoveringExponent A c d where
  ediam_lt_top := hf.ediam_image A ▸ h.ediam_lt_top
  coveringNumber_le ε hε := by
    rw [← hf.coveringNumber_image]
    exact h.coveringNumber_le ε (by rwa [hf.ediam_image])

/-- **Bounded sets in finite dimension** have covering numbers at most `(4 r / ε) ^ n` (van Handel,
Lemma 5.13, for any norm), where `r` is the radius of a ball which contains the set. For `r = 0`
this fails at the radius `0`. -/
theorem Metric.hasCoveringExponent_of_subset_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {x : E} {r : ℝ≥0}
    (hr : 0 < r) (hA : A ⊆ closedBall x r) :
    HasCoveringExponent A ((4 * r) ^ finrank ℝ E) (finrank ℝ E) := by
  have hdiam : ediam A ≤ 2 * r := by
    refine (ediam_mono hA).trans ?_
    rw [← closedEBall_coe]
    exact Metric.ediam_closedEBall_le
  refine ⟨hdiam.trans_lt (by finiteness), fun ε hε ↦ ?_⟩
  refine (TauCeti.coveringNumber_le_of_subset_closedBall hA).trans ?_
  rw [ENNReal.rpow_natCast, ← mul_pow, ← div_eq_mul_inv]
  gcongr
  rcases eq_or_ne ε 0 with rfl | hε0
  · rw [ENNReal.coe_zero, ENNReal.div_zero (a := 4 * r) (by simpa using hr.ne')]
    exact le_top
  have h1 : 1 ≤ 2 * (r : ℝ≥0∞) / ε :=
    (ENNReal.le_div_iff_mul_le (by simp [hε0]) (by simp)).2 (by simpa using hε.trans hdiam)
  calc 1 + 2 * (r : ℝ≥0∞) / ε ≤ 2 * r / ε + 2 * r / ε := by gcongr
    _ = 4 * r / ε := by
      rw [← ENNReal.add_div, ← add_mul]
      norm_num

/-- The interval `[0, τ]` has covering numbers at most `2 τ / ε`. -/
theorem NNReal.hasCoveringExponent_Iic {τ : ℝ≥0} (hτ : 0 < τ) :
    HasCoveringExponent (Iic τ) (2 * τ : ℝ≥0) 1 := by
  have hsub : ((↑) : ℝ≥0 → ℝ) '' Iic τ ⊆ closedBall ((τ / 2 : ℝ≥0) : ℝ) (τ / 2 : ℝ≥0) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (t : ℝ) ≤ τ := ht
    simp only [mem_closedBall, Real.dist_eq, abs_le, NNReal.coe_div, NNReal.coe_ofNat]
    constructor <;> linarith [t.coe_nonneg]
  have h := hasCoveringExponent_of_subset_closedBall (half_pos hτ) hsub
  rw [finrank_self, pow_one, Nat.cast_one] at h
  convert NNReal.isometry_coe.hasCoveringExponent_of_image h using 1
  rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
  congr 1
  ring

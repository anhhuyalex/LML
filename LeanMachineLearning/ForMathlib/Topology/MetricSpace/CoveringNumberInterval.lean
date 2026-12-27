/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Covering numbers of an interval

For `a < b` and `ε > 0` the interval `[a, b]` has covering number `⌈(b - a) / (2 ε)⌉`, both with
centres in the interval and with centres anywhere on the line.

## Main results

* `Real.externalCoveringNumber_Icc`, `Real.coveringNumber_Icc`: the exact covering numbers.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.5(b).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Real

variable {a b : ℝ} {ε : ℝ≥0}

/-- The lower bound: `n` intervals of length `2 ε` cover at most the length `2 n ε`. -/
private lemma ceil_le_externalCoveringNumber_Icc (hε : 0 < ε) :
    (⌈(b - a) / (2 * ε)⌉₊ : ℕ∞) ≤ externalCoveringNumber ε (Icc a b) := by
  refine le_iInf₂ fun C hC ↦ ?_
  by_cases hfin : C.Finite
  swap
  · exact le_top.trans_eq (Set.Infinite.encard_eq hfin).symm
  have hsub : Icc a b ⊆ ⋃ c ∈ hfin.toFinset, closedBall c ε := fun x hx ↦ by
    obtain ⟨c, hc, hxc⟩ := hC hx
    refine mem_iUnion₂.2 ⟨c, hfin.mem_toFinset.2 hc, ?_⟩
    have h : edist x c ≤ ε := hxc
    rwa [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h
  have hvol : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal (hfin.toFinset.card * (2 * ε)) := by
    rw [← Real.volume_Icc]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
    simp [ENNReal.ofReal_mul]
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le, Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol

/-- The upper bound, by the midpoints of `n` intervals of equal length. -/
private lemma coveringNumber_Icc_le (hab : a < b) (hε : 0 < ε) :
    coveringNumber ε (Icc a b) ≤ (⌈(b - a) / (2 * ε)⌉₊ : ℕ∞) := by
  set n := ⌈(b - a) / (2 * ε)⌉₊ with hn
  have hL : 0 < b - a := sub_pos.2 hab
  have hn0 : 0 < n := Nat.ceil_pos.2 (by positivity)
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hstep : (b - a) / (2 * n) ≤ ε := by
    have := Nat.le_ceil ((b - a) / (2 * ε))
    rw [← hn, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcard : (range fun i : Fin n ↦ a + (2 * i + 1) * ((b - a) / (2 * n))).encard ≤ n := by
    rw [← image_univ]
    exact (encard_image_le _ _).trans_eq (by simp)
  refine le_trans (IsCover.coveringNumber_le_encard ?_ fun x hx ↦ ?_) hcard
  · rintro _ ⟨i, rfl⟩
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h1 : (2 * n) * ((b - a) / (2 * n)) = b - a := by field_simp
    have h2 : 0 ≤ (b - a) / (2 * n) := by positivity
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], by nlinarith⟩
  · obtain ⟨i, hi, h1, h2⟩ : ∃ i < n, (i : ℝ) ≤ (x - a) / (2 * ((b - a) / (2 * n))) ∧
        (x - a) / (2 * ((b - a) / (2 * n))) ≤ i + 1 := by
      have ht0 : 0 ≤ (x - a) / (2 * ((b - a) / (2 * n))) :=
        div_nonneg (sub_nonneg.2 hx.1) (by positivity)
      have htn : (x - a) / (2 * ((b - a) / (2 * n))) ≤ n := by
        rw [div_le_iff₀ (by positivity)]
        have : (n : ℝ) * (2 * ((b - a) / (2 * n))) = b - a := by field_simp
        linarith [hx.2]
      rcases htn.lt_or_eq with hlt | heq
      · exact ⟨_, (Nat.floor_lt ht0).2 hlt, Nat.floor_le ht0, (Nat.lt_floor_add_one _).le⟩
      · refine ⟨n - 1, Nat.sub_lt hn0 zero_lt_one, ?_, ?_⟩ <;> rw [heq, Nat.cast_pred hn0] <;> simp
    have hh : 0 < 2 * ((b - a) / (2 * n)) := by positivity
    rw [le_div_iff₀ hh] at h1
    rw [div_le_iff₀ hh] at h2
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ?_⟩
    change edist x (a + (2 * (i : ℝ) + 1) * ((b - a) / (2 * n))) ≤ ε
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- **The external covering number of an interval**: `⌈(b - a) / (2 ε)⌉`. -/
theorem externalCoveringNumber_Icc (hab : a < b) (hε : 0 < ε) :
    externalCoveringNumber ε (Icc a b) = ⌈(b - a) / (2 * ε)⌉₊ :=
  le_antisymm ((externalCoveringNumber_le_coveringNumber _ _).trans (coveringNumber_Icc_le hab hε))
    (ceil_le_externalCoveringNumber_Icc hε)

/-- **The covering number of an interval** by centres in the interval: `⌈(b - a) / (2 ε)⌉`. -/
theorem coveringNumber_Icc (hab : a < b) (hε : 0 < ε) :
    coveringNumber ε (Icc a b) = ⌈(b - a) / (2 * ε)⌉₊ :=
  le_antisymm (coveringNumber_Icc_le hab hε)
    ((ceil_le_externalCoveringNumber_Icc hε).trans (externalCoveringNumber_le_coveringNumber _ _))

end Real

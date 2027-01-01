/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Star shaping

For a bounded function `x` and a scale `L` on a set, let `ψ r` be the supremum of `a * x s` over the
factors `a ∈ [0, 1]` and the points `s` with `a * L s ≤ r`. The function `ψ` is nondecreasing and
`ψ r / r` is nonincreasing, for every `x` and `L`.

* `iSup_starShaped_le_of_le`, `iSup_starShaped_div_le_of_le`: the two monotonicity statements.
* `iSup_starShaped_eq`: the supremum over the factor is computed.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.27.
-/

public section

open Set

variable {T : Type*} {x L : T → ℝ} {B : ℝ}

/-- The values `a * x s` with `a ∈ [0, 1]` and `a * L s ≤ r` are bounded above for a bounded `x`. -/
theorem bddAbove_range_starShaped (hB : ∀ s, |x s| ≤ B) (r : ℝ) :
    BddAbove (range fun p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r} ↦
      p.val.2 * x p.val.1) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨⟨s, a⟩, ha, h⟩, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self (x s)).trans (hB s)) ha.1
  nlinarith [ha.1, ha.2, (abs_nonneg (x s)).trans (hB s)]

/-- The supremum of `a * x s` over `a ∈ [0, 1]` and `s` with `a * L s ≤ r` is nondecreasing in `r`.
-/
theorem iSup_starShaped_le_of_le [Nonempty T] (hB : ∀ s, |x s| ≤ B) {r r' : ℝ} (hr : 0 ≤ r)
    (h : r ≤ r') :
    (⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r}, p.val.2 * x p.val.1) ≤
      ⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r'}, p.val.2 * x p.val.1 := by
  have : Nonempty {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r} :=
    ⟨⟨(Classical.arbitrary T, 0), by simp, by simpa using hr⟩⟩
  exact ciSup_le fun p ↦ le_ciSup (bddAbove_range_starShaped hB r')
    ⟨p.val, p.property.1, p.property.2.trans h⟩

/-- **Star shaping**: the supremum of `a * x s` over `a ∈ [0, 1]` and `s` with `a * L s ≤ r`,
divided by `r`, is nonincreasing in `r > 0`. Every point of scale `r'` is shrunk by the factor
`r / r'`. -/
theorem iSup_starShaped_div_le_of_le [Nonempty T] (hB : ∀ s, |x s| ≤ B) {r r' : ℝ} (hr : 0 < r)
    (h : r ≤ r') :
    (⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r'}, p.val.2 * x p.val.1) / r' ≤
      (⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r}, p.val.2 * x p.val.1) / r := by
  have hr' := hr.trans_le h
  have : Nonempty {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r'} :=
    ⟨⟨(Classical.arbitrary T, 0), by simp, by simpa using hr'.le⟩⟩
  rw [div_le_iff₀ hr']
  refine ciSup_le fun ⟨⟨s, a⟩, ha, hL⟩ ↦ ?_
  have hq : r / r' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr').2 h⟩
  have hmem : r / r' * a ∈ Icc (0 : ℝ) 1 ∧ r / r' * a * L s ≤ r := by
    refine ⟨⟨mul_nonneg hq.1 ha.1, (mul_le_of_le_one_left ha.1 hq.2).trans ha.2⟩, ?_⟩
    calc r / r' * a * L s = r / r' * (a * L s) := mul_assoc _ _ _
      _ ≤ r / r' * r' := mul_le_mul_of_nonneg_left hL hq.1
      _ = r := div_mul_cancel₀ _ hr'.ne'
  have h1 := le_ciSup (bddAbove_range_starShaped (L := L) hB r) ⟨(s, r / r' * a), hmem⟩
  calc a * x s = r / r' * a * x s / r * r' := by field_simp
    _ ≤ _ := by gcongr

/-- For each `s` the best factor `a` is the largest one allowed if `x s ≥ 0`, and `0` otherwise. -/
theorem iSup_starShaped_eq [Nonempty T] (hB : ∀ s, |x s| ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    (⨆ p : {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r}, p.val.2 * x p.val.1) =
      ⨆ s, (if L s ≤ r then 1 else r / L s) * max (x s) 0 := by
  have : Nonempty {p : T × ℝ // p.2 ∈ Icc 0 1 ∧ p.2 * L p.1 ≤ r} :=
    ⟨⟨(Classical.arbitrary T, 0), by simp, by simpa using hr⟩⟩
  have hc (s : T) : (if L s ≤ r then 1 else r / L s) ∈ Icc (0 : ℝ) 1 ∧
      (if L s ≤ r then 1 else r / L s) * L s ≤ r := by
    split_ifs with h
    · simpa using h
    · have h1 : 0 < L s := hr.trans_lt (not_le.1 h)
      exact ⟨⟨by positivity, (div_le_one h1).2 (not_le.1 h).le⟩, (div_mul_cancel₀ _ h1.ne').le⟩
  have hbdd : BddAbove (range fun s ↦ (if L s ≤ r then 1 else r / L s) * max (x s) 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (mul_le_of_le_one_left (le_max_right _ _) (hc s).1.2).trans
      (max_le ((le_abs_self _).trans (hB s)) ((abs_nonneg _).trans (hB s)))
  refine le_antisymm (ciSup_le fun ⟨⟨s, a⟩, ha, hL⟩ ↦ ?_) (ciSup_le fun s ↦ ?_)
  · refine le_trans ?_ (le_ciSup hbdd s)
    have hac : a ≤ if L s ≤ r then 1 else r / L s := by
      split_ifs with h
      · exact ha.2
      · exact (le_div_iff₀ (hr.trans_lt (not_le.1 h))).2 hL
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1).trans
      (mul_le_mul_of_nonneg_right hac (le_max_right _ _))
  · rcases le_total (x s) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      simpa using le_ciSup (bddAbove_range_starShaped (L := L) hB r)
        ⟨(s, 0), by simp, by simpa using hr⟩
    · rw [max_eq_left h]
      exact le_ciSup (bddAbove_range_starShaped (L := L) hB r) ⟨(s, _), hc s⟩

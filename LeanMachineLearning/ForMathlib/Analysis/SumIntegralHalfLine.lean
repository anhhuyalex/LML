/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Series and integrals over a half-line, without monotonicity

Mathlib compares `∑ f i` with `∫ g` on a bounded interval as soon as `f i` bounds `g` on the cell
`[i, i + 1)` from one side (`sum_Ico_le_integral_of_le`, `integral_le_sum_Ico_of_le`), and it treats
series and half-lines for antitone functions. This file passes to the limit in the general
comparison. The case of interest is a function that changes by at most a constant factor `D` on each
cell: then the series and the integral agree up to the factor `D`, and one is finite exactly when
the other is.

## Main results

* `integrableOn_Ioi_of_le_summable`, `integral_Ioi_le_tsum_of_le`: a summable upper bound on the
  cells.
* `summable_of_le_integrableOn_Ioi`, `tsum_le_integral_Ioi_of_le`: an integrable upper bound.
* `summable_iff_integrableOn_Ioi_of_cell_ratio_le`, `integral_Ioi_le_mul_tsum_of_cell_ratio_le`,
  `tsum_le_mul_integral_Ioi_of_cell_ratio_le`: functions with bounded ratios on the cells.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

variable {a b : ℕ} {f : ℕ → ℝ} {g : ℝ → ℝ}

/-- Mathlib's `sum_Ico_le_integral_of_le` for a sequence `f : ℕ → ℝ` instead of the values of a
function on `ℝ`. -/
theorem sum_Ico_le_intervalIntegral_of_le (hab : a ≤ b)
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ico (i : ℝ) (i + 1), f i ≤ g x)
    (hg : IntegrableOn g (Ico (a : ℝ) b)) :
    ∑ i ∈ Finset.Ico a b, f i ≤ ∫ x in (a : ℝ)..b, g x := by
  simpa using sum_Ico_le_integral_of_le (f := fun x => f ⌊x⌋₊) hab
    (fun i hi x hx => by simpa using h i hi x (by simpa using hx)) hg

/-- Mathlib's `integral_le_sum_Ico_of_le` for a sequence `f : ℕ → ℝ` instead of the values of a
function on `ℝ`. -/
theorem intervalIntegral_le_sum_Ico_of_le (hab : a ≤ b)
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ico (i : ℝ) (i + 1), g x ≤ f i)
    (hg : IntegrableOn g (Ico (a : ℝ) b)) :
    ∫ x in (a : ℝ)..b, g x ≤ ∑ i ∈ Finset.Ico a b, f i := by
  simpa using integral_le_sum_Ico_of_le (f := fun x => f ⌊x⌋₊) hab
    (fun i hi x hx => by simpa using h i hi x (by simpa using hx)) hg

/-- A nonnegative measurable function on `(a, ∞)` that is at most `f i` on each cell `[i, i + 1)`,
with `f` summable, is integrable. -/
theorem integrableOn_Ioi_of_le_summable
    (h : ∀ i ≥ a, ∀ x ∈ Ico (i : ℝ) (i + 1), g x ≤ f i) (hg0 : ∀ x ≥ (a : ℝ), 0 ≤ g x)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ici (a : ℝ)))) (hf : Summable f) :
    IntegrableOn g (Ioi (a : ℝ)) := by
  have hf0 : ∀ i ≥ a, 0 ≤ f i := fun i hi =>
    (hg0 i (by exact_mod_cast hi)).trans (h i hi i ⟨le_rfl, by linarith⟩)
  have hfa : Summable fun k => f (k + a) := (summable_nat_add_iff a).2 hf
  have hle : ∀ x ≥ (a : ℝ), g x ≤ ∑' k, f (k + a) := fun x hx => by
    have hfl : a ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hx
    refine (h ⌊x⌋₊ hfl x ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩).trans ?_
    have := hfa.le_tsum (⌊x⌋₊ - a) fun j _ => hf0 _ (by omega)
    rwa [Nat.sub_add_cancel hfl] at this
  have hint : ∀ n : ℕ, a ≤ n → IntegrableOn g (Ico (a : ℝ) n) := fun n _ => by
    refine .of_bound (C := ∑' k, f (k + a)) (by simp)
      (hgm.mono_measure (Measure.restrict_mono_set volume Ico_subset_Ici_self)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_of_nonneg (hg0 x hx.1)]
    exact hle x hx.1
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop)
    (b := fun n : ℕ => ((n + a : ℕ) : ℝ)) (∑' k, f (k + a)) a
    (fun n => (hint (n + a) (by omega)).congr_set_ae Ico_ae_eq_Ioc.symm)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat a)) (Eventually.of_forall fun n => ?_)
  have hn : (a : ℝ) ≤ ((n + a : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a n
  calc ∫ x in (a : ℝ)..((n + a : ℕ) : ℝ), ‖g x‖
      = ∫ x in (a : ℝ)..((n + a : ℕ) : ℝ), g x := intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hn] at hx
        exact Real.norm_of_nonneg (hg0 x hx.1)
    _ ≤ ∑ i ∈ Finset.Ico a (n + a), f i :=
        intervalIntegral_le_sum_Ico_of_le (Nat.le_add_left a n) (fun i hi => h i hi.1)
          (hint _ (by omega))
    _ = ∑ k ∈ Finset.range n, f (k + a) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∑' k, f (k + a) := hfa.sum_le_tsum _ fun k _ => hf0 _ (by omega)

/-- If `g` is integrable on `(a, ∞)` and at most `f i` on each cell `[i, i + 1)`, `i ≥ a`, with `f`
summable, then the integral of `g` is at most the sum of `f`. -/
theorem integral_Ioi_le_tsum_of_le
    (h : ∀ i ≥ a, ∀ x ∈ Ico (i : ℝ) (i + 1), g x ≤ f i) (hg : IntegrableOn g (Ioi (a : ℝ)))
    (hf : Summable f) : ∫ x in Ioi (a : ℝ), g x ≤ ∑' k, f (k + a) := by
  have hfa : Summable fun k => f (k + a) := (summable_nat_add_iff a).2 hf
  refine le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi (a : ℝ) hg
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat a))) hfa.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => ?_)
  have hint : IntegrableOn g (Ico (a : ℝ) ((n + a : ℕ) : ℝ)) :=
    (hg.mono_set Ioc_subset_Ioi_self).congr_set_ae Ico_ae_eq_Ioc
  have := intervalIntegral_le_sum_Ico_of_le (Nat.le_add_left a n)
    (fun i hi => h i hi.1) hint
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at this
  simpa [add_comm] using this

/-- If `0 ≤ f i ≤ g` on each cell `[i, i + 1)`, `i ≥ a`, and `g` is integrable on `(a, ∞)`, then `f`
is summable. -/
theorem summable_of_le_integrableOn_Ioi
    (h : ∀ i ≥ a, ∀ x ∈ Ico (i : ℝ) (i + 1), f i ≤ g x) (hf0 : ∀ i ≥ a, 0 ≤ f i)
    (hg : IntegrableOn g (Ioi (a : ℝ))) : Summable f := by
  have hg0 : ∀ x ≥ (a : ℝ), 0 ≤ g x := fun x hx => by
    have hfl : a ≤ ⌊x⌋₊ := Nat.le_floor hx
    exact (hf0 _ hfl).trans (h ⌊x⌋₊ hfl x
      ⟨Nat.floor_le ((Nat.cast_nonneg a).trans hx), Nat.lt_floor_add_one x⟩)
  refine (summable_nat_add_iff a).1 (summable_of_sum_range_le (c := ∫ x in Ioi (a : ℝ), g x)
    (fun k => hf0 _ (by omega)) fun n => ?_)
  have hn : (a : ℝ) ≤ ((n + a : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a n
  have hint : IntegrableOn g (Ico (a : ℝ) ((n + a : ℕ) : ℝ)) :=
    (hg.mono_set Ioc_subset_Ioi_self).congr_set_ae Ico_ae_eq_Ioc
  calc ∑ k ∈ Finset.range n, f (k + a) = ∑ i ∈ Finset.Ico a (n + a), f i := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∫ x in (a : ℝ)..((n + a : ℕ) : ℝ), g x :=
        sum_Ico_le_intervalIntegral_of_le (Nat.le_add_left a n) (fun i hi => h i hi.1) hint
    _ ≤ ∫ x in Ioi (a : ℝ), g x := by
        rw [intervalIntegral.integral_of_le hn]
        refine setIntegral_mono_set hg ?_ (Eventually.of_forall fun x hx => hx.1)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hg0 x (le_of_lt hx)

/-- If `0 ≤ f i ≤ g` on each cell `[i, i + 1)`, `i ≥ a`, and `g` is integrable on `(a, ∞)`, then the
sum of `f` is at most the integral of `g`. -/
theorem tsum_le_integral_Ioi_of_le
    (h : ∀ i ≥ a, ∀ x ∈ Ico (i : ℝ) (i + 1), f i ≤ g x) (hf0 : ∀ i ≥ a, 0 ≤ f i)
    (hg : IntegrableOn g (Ioi (a : ℝ))) : ∑' k, f (k + a) ≤ ∫ x in Ioi (a : ℝ), g x := by
  have hf := summable_of_le_integrableOn_Ioi h hf0 hg
  have := integral_Ioi_le_tsum_of_le (f := -f) (g := -g)
    (fun i hi x hx => neg_le_neg (h i hi x hx)) hg.neg hf.neg
  simpa [integral_neg, tsum_neg] using this

section CellRatio

variable {D : ℝ}

/-- **Integral test without monotonicity.** If `g ≥ 0` changes by at most the factor `D` on each
cell `[i, i + 1)`, `i ≥ a`, then `∑ g i` converges exactly when `g` is integrable on `(a, ∞)`. -/
theorem summable_iff_integrableOn_Ioi_of_cell_ratio_le (hg0 : ∀ x ≥ (a : ℝ), 0 ≤ g x)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ici (a : ℝ))))
    (hup : ∀ i : ℕ, a ≤ i → ∀ x ∈ Ico (i : ℝ) (i + 1), g x ≤ D * g i)
    (hlow : ∀ i : ℕ, a ≤ i → ∀ x ∈ Ico (i : ℝ) (i + 1), g i ≤ D * g x) :
    (Summable fun i : ℕ => g i) ↔ IntegrableOn g (Ioi (a : ℝ)) :=
  ⟨fun hs => integrableOn_Ioi_of_le_summable hup hg0 hgm (hs.mul_left D),
    fun hi => summable_of_le_integrableOn_Ioi hlow
      (fun i hai => hg0 i (by exact_mod_cast hai)) (hi.const_mul D)⟩

/-- If `g ≥ 0` satisfies `g x ≤ D g i` for `x ∈ [i, i + 1)`, `i ≥ a`, then `∫ g ≤ D ∑ g i` over
`(a, ∞)`, provided that the series converges. -/
theorem integral_Ioi_le_mul_tsum_of_cell_ratio_le (hg0 : ∀ x ≥ (a : ℝ), 0 ≤ g x)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ici (a : ℝ))))
    (hup : ∀ i : ℕ, a ≤ i → ∀ x ∈ Ico (i : ℝ) (i + 1), g x ≤ D * g i)
    (hs : Summable fun i : ℕ => g i) :
    ∫ x in Ioi (a : ℝ), g x ≤ D * ∑' k : ℕ, g ((k + a : ℕ) : ℝ) := by
  rw [← tsum_mul_left]
  exact integral_Ioi_le_tsum_of_le hup
    (integrableOn_Ioi_of_le_summable hup hg0 hgm (hs.mul_left D)) (hs.mul_left D)

/-- If `g ≥ 0` satisfies `g i ≤ D g x` for `x ∈ [i, i + 1)`, `i ≥ a`, and `g` is integrable on
`(a, ∞)`, then `∑ g i ≤ D ∫ g`. -/
theorem tsum_le_mul_integral_Ioi_of_cell_ratio_le (hg0 : ∀ x ≥ (a : ℝ), 0 ≤ g x)
    (hlow : ∀ i : ℕ, a ≤ i → ∀ x ∈ Ico (i : ℝ) (i + 1), g i ≤ D * g x)
    (hg : IntegrableOn g (Ioi (a : ℝ))) :
    ∑' k : ℕ, g ((k + a : ℕ) : ℝ) ≤ D * ∫ x in Ioi (a : ℝ), g x := by
  rw [← integral_const_mul]
  exact tsum_le_integral_Ioi_of_le hlow (fun i hi => hg0 i (by exact_mod_cast hi))
    (hg.const_mul D)

end CellRatio

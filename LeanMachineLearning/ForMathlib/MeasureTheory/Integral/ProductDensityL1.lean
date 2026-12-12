/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinsetTelescope

/-!
# The `L¹` distance between two product densities

For nonnegative integrable densities `a i, b i` on a finite family of σ-finite measure spaces,
the `L¹` distance of the product densities `∏ i, a i (x i)` and `∏ i, b i (x i)` for the product
measure is at most the sum over `j` of the `L¹` distances of `a j` and `b j`, weighted by the
integrals of the other factors (`MeasureTheory.integral_abs_prod_sub_prod_le`). For probability
densities all the weights are `1` (`MeasureTheory.integral_abs_prod_sub_prod_le_sum`): this is
Talagrand's (6.164), proved by replacing one density at a time (the telescoping
`Finset.sum_filter_lt_sub_filter_le`) and Fubini for products
(`MeasureTheory.integral_fintype_prod_eq_prod`).
-/

@[expose] public section

open Finset MeasureTheory

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)}
  [∀ i, SigmaFinite (μ i)]

/-- **The `L¹` distance between two product densities.** For nonnegative integrable `a i, b i`,
`∫ |∏ a i (x i) - ∏ b i (x i)| ≤ ∑ j, (∏_{m < j} ∫ b m) (∏_{m > j} ∫ a m) ∫ |a j - b j|`:
replace one density at a time, `b` before and `a` after the index `j`. -/
theorem integral_abs_prod_sub_prod_le {a b : ∀ i, E i → ℝ} (ha0 : ∀ i x, 0 ≤ a i x)
    (hb0 : ∀ i x, 0 ≤ b i x) (ha : ∀ i, Integrable (a i) (μ i))
    (hb : ∀ i, Integrable (b i) (μ i)) :
    ∫ x, |∏ i, a i (x i) - ∏ i, b i (x i)| ∂Measure.pi μ ≤
      ∑ j, (∏ m ∈ univ.filter (· < j), ∫ y, b m y ∂μ m) *
        (∏ m ∈ univ.filter (j < ·), ∫ y, a m y ∂μ m) * ∫ y, |a j y - b j y| ∂μ j := by
  let g : ι → (∀ m, E m → ℝ) := fun j m => if m < j then b m else if m = j then
    fun y => |a m y - b m y| else a m
  have hg0 : ∀ j m y, 0 ≤ g j m y := fun j m y => by
    simp only [g]; split_ifs
    · exact hb0 _ _
    · exact abs_nonneg _
    · exact ha0 _ _
  have hgi : ∀ j m, Integrable (g j m) (μ m) := fun j m => by
    simp only [g]; split_ifs with h1 h2
    · exact hb m
    · subst h2; exact ((ha m).sub (hb m)).abs
    · exact ha m
  have hpt : ∀ x : ∀ i, E i, |∏ i, a i (x i) - ∏ i, b i (x i)| ≤ ∑ j, ∏ m, g j m (x m) := fun x => by
    let G : Finset ι → ℝ := fun S => ∏ m, if m ∈ S then b m (x m) else a m (x m)
    have htel := Finset.sum_filter_lt_sub_filter_le G univ
    have hG0 : G ∅ = ∏ i, a i (x i) := by simp [G]
    have hGu : G univ = ∏ i, b i (x i) := by simp [G]
    rw [hG0, hGu] at htel
    rw [← htel]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    let c : ι → ℝ := fun m => if m < j then b m (x m) else a m (x m)
    have hc0 : ∀ m, 0 ≤ c m := fun m => by
      simp only [c]; split_ifs
      · exact hb0 _ _
      · exact ha0 _ _
    have e1 : G {x ∈ univ | x < j} = a j (x j) * ∏ m ∈ univ.erase j, c m := by
      have : G {x ∈ univ | x < j} = ∏ m, c m := prod_congr rfl fun m _ => by simp [c]
      rw [this, ← mul_prod_erase univ c (mem_univ j)]
      simp [c]
    have e2 : G {x ∈ univ | x ≤ j} = b j (x j) * ∏ m ∈ univ.erase j, c m := by
      rw [show G {x ∈ univ | x ≤ j} = ∏ m, if m ≤ j then b m (x m) else a m (x m) from
        prod_congr rfl fun m _ => by simp,
        ← mul_prod_erase univ (fun m => if m ≤ j then b m (x m) else a m (x m)) (mem_univ j)]
      simp only [le_refl, ite_true]
      congr 1
      refine prod_congr rfl fun m hm => ?_
      have hmj : m ≠ j := ne_of_mem_erase hm
      simp only [c, le_iff_lt_or_eq, hmj, or_false]
    have e3 : ∏ m, g j m (x m) = |a j (x j) - b j (x j)| * ∏ m ∈ univ.erase j, c m := by
      rw [← mul_prod_erase univ (fun m => g j m (x m)) (mem_univ j)]
      congr 1
      · simp [g]
      · refine prod_congr rfl fun m hm => ?_
        have hmj : m ≠ j := ne_of_mem_erase hm
        simp only [g, c, hmj, ite_false]
        split_ifs <;> rfl
    rw [e1, e2, e3, ← sub_mul, abs_mul, abs_of_nonneg (prod_nonneg fun m _ => hc0 m)]
  have hint : ∀ j, ∫ x, ∏ m, g j m (x m) ∂Measure.pi μ =
      (∏ m ∈ univ.filter (· < j), ∫ y, b m y ∂μ m) *
        (∏ m ∈ univ.filter (j < ·), ∫ y, a m y ∂μ m) * ∫ y, |a j y - b j y| ∂μ j := fun j => by
    rw [integral_fintype_prod_eq_prod (fun m => g j m),
      ← mul_prod_erase univ (fun m => ∫ y, g j m y ∂μ m) (mem_univ j)]
    have hsplit : univ.erase j = univ.filter (· < j) ∪ univ.filter (j < ·) := by
      ext m
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
    have hdisj : Disjoint (univ.filter (· < j)) (univ.filter (j < ·)) := by
      rw [disjoint_filter]
      exact fun m _ h1 h2 => absurd h1 (not_lt.2 h2.le)
    rw [hsplit, prod_union hdisj]
    have e1 : ∏ m ∈ univ.filter (· < j), ∫ y, g j m y ∂μ m =
        ∏ m ∈ univ.filter (· < j), ∫ y, b m y ∂μ m := prod_congr rfl fun m hm => by
      simp [g, (mem_filter.1 hm).2]
    have e2 : ∏ m ∈ univ.filter (j < ·), ∫ y, g j m y ∂μ m =
        ∏ m ∈ univ.filter (j < ·), ∫ y, a m y ∂μ m := prod_congr rfl fun m hm => by
      have h := (mem_filter.1 hm).2
      simp [g, h.not_gt, h.ne']
    rw [e1, e2]
    simp only [g, lt_irrefl, ite_false, ite_true]
    ring
  calc ∫ x, |∏ i, a i (x i) - ∏ i, b i (x i)| ∂Measure.pi μ
      ≤ ∫ x, ∑ j, ∏ m, g j m (x m) ∂Measure.pi μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_finsetSum _ fun j _ => Integrable.fintype_prod_dep (hgi j))
          (ae_of_all _ hpt)
    _ = _ := by
        rw [integral_finsetSum _ fun j _ => Integrable.fintype_prod_dep (hgi j)]
        exact sum_congr rfl fun j _ => hint j

/-- **Talagrand (6.164).** For probability densities, the `L¹` distance of the product densities is
at most the sum of the `L¹` distances of the factors:
`∫ |∏ a i (x i) - ∏ b i (x i)| ≤ ∑ j, ∫ |a j - b j|`. -/
theorem integral_abs_prod_sub_prod_le_sum {a b : ∀ i, E i → ℝ} (ha0 : ∀ i x, 0 ≤ a i x)
    (hb0 : ∀ i x, 0 ≤ b i x) (ha : ∀ i, Integrable (a i) (μ i))
    (hb : ∀ i, Integrable (b i) (μ i)) (ha1 : ∀ i, ∫ y, a i y ∂μ i = 1)
    (hb1 : ∀ i, ∫ y, b i y ∂μ i = 1) :
    ∫ x, |∏ i, a i (x i) - ∏ i, b i (x i)| ∂Measure.pi μ ≤ ∑ j, ∫ y, |a j y - b j y| ∂μ j := by
  refine (integral_abs_prod_sub_prod_le ha0 hb0 ha hb).trans
    (le_of_eq (sum_congr rfl fun j _ => ?_))
  simp [hb1, ha1]

end MeasureTheory

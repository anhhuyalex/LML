/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The `L¹` distance between two product densities

For nonnegative integrable densities `a i, b i` on a finite family of σ-finite measure spaces,
the `L¹` distance of the product densities `∏ i, a i (x i)` and `∏ i, b i (x i)` for the product
measure is at most the sum over `j` of the `L¹` distances of `a j` and `b j`, weighted by the
integrals of the other factors (`MeasureTheory.integral_abs_prod_sub_prod_le`). For probability
densities all the weights are `1` (`MeasureTheory.integral_abs_prod_sub_prod_le_sum`): this is
Talagrand's (6.164), proved by replacing one density at a time (`Finset.prod_sub_ordered`) and
Fubini for products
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
  have hgi (j m) : Integrable (g j m) (μ m) := by
    simp only [g]; split_ifs with h1 h2
    · exact hb m
    · subst h2; exact ((ha m).sub (hb m)).abs
    · exact ha m
  -- a product over all indices, split at the index `j`
  have hsplit (j : ι) (f : ι → ℝ) :
      ∏ m, f m = (∏ m with m < j, f m) * (∏ m with j < m, f m) * f j := by
    have hdisj : Disjoint (univ.filter (· < j)) (univ.filter (j < ·)) :=
      disjoint_filter.2 fun m _ h1 h2 => absurd h1 (not_lt.2 h2.le)
    rw [← prod_erase_mul univ f (mem_univ j), ← prod_union hdisj]
    congr 2
    ext m
    simp [lt_or_lt_iff_ne]
  have hgp (j : ι) (F : ∀ m, (E m → ℝ) → ℝ) : ∏ m, F m (g j m) =
      (∏ m with m < j, F m (b m)) * (∏ m with j < m, F m (a m)) *
        F j fun y => |a j y - b j y| := by
    rw [hsplit j]
    congr 1
    · congr 1 <;> refine prod_congr rfl fun m hm => ?_ <;> have h := (mem_filter.1 hm).2
      · simp only [g, ite_eq_left h]
      · simp only [g, ite_eq_right h.not_gt, ite_eq_right h.ne']
    · simp only [g, lt_irrefl, ite_false, ite_true]
  have hpt (x : ∀ i, E i) : |∏ i, a i (x i) - ∏ i, b i (x i)| ≤ ∑ j, ∏ m, g j m (x m) := by
    have h := prod_sub_ordered univ (fun i => a i (x i)) fun i => a i (x i) - b i (x i)
    simp only [sub_sub_cancel] at h
    rw [h, sub_sub_cancel]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
    rw [hgp j fun m f => f (x m)]
    simp only [abs_mul, abs_of_nonneg (prod_nonneg fun m _ => hb0 m (x m)),
      abs_of_nonneg (prod_nonneg fun m _ => ha0 m (x m))]
    ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_finsetSum _ fun j _ => Integrable.fintype_prod_dep (hgi j))
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_finsetSum _ fun j _ => Integrable.fintype_prod_dep (hgi j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_fintype_prod_eq_prod fun m => g j m]
  exact hgp j fun m f => ∫ y, f y ∂μ m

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

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrals against two nearby probability densities

Two elementary `L¹` estimates behind the contraction of Talagrand's Section 6.6. The first,
`abs_integral_mul_sub_integral_mul_le_of_integral_eq`, bounds the difference of the averages of a
function `g` for two probability densities `X, Y` by the oscillation of `g` times `∫ |Y - X|`.
The second,
`integral_abs_div_integral_sub_div_integral_le`, says that normalizing two nonnegative functions
that are relatively `κ`-close to each other gives two probability densities at `L¹` distance at
most `2 κ`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Two densities with equal integrals.** Let `X` and `Y` be integrable functions with the
same integral (two probability densities with respect to `μ`), and `g` a function that stays within
`δ` of a constant `c`. Then `|∫ g Y - ∫ g X| ≤ δ ∫ |Y - X|`: subtract `c` (which does not change
the difference, since `∫ (Y - X) = 0`) and bound `|g - c| ≤ δ`. -/
theorem abs_integral_mul_sub_integral_mul_le_of_integral_eq {g X Y : α → ℝ} {c δ : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgc : ∀ x, |g x - c| ≤ δ) (hX : Integrable X μ)
    (hY : Integrable Y μ) (hXY : ∫ x, X x ∂μ = ∫ x, Y x ∂μ) :
    |∫ x, g x * Y x ∂μ - ∫ x, g x * X x ∂μ| ≤ δ * ∫ x, |Y x - X x| ∂μ := by
  have hb : ∀ x, ‖g x‖ ≤ |c| + δ := fun x => by
    rw [Real.norm_eq_abs]
    have := hgc x
    calc |g x| = |(g x - c) + c| := by ring_nf
      _ ≤ |g x - c| + |c| := abs_add_le _ _
      _ ≤ δ + |c| := by linarith
      _ = |c| + δ := add_comm _ _
  have hgX : Integrable (fun x => g x * X x) μ := hX.bdd_mul hg (ae_of_all _ hb)
  have hgY : Integrable (fun x => g x * Y x) μ := hY.bdd_mul hg (ae_of_all _ hb)
  have hgc' : AEStronglyMeasurable (fun x => g x - c) μ := hg.sub aestronglyMeasurable_const
  have hd : Integrable (fun x => (g x - c) * (Y x - X x)) μ :=
    (hY.sub hX).bdd_mul hgc' (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hgc x)
  have h0 : ∫ x, (Y x - X x) ∂μ = 0 := by
    rw [integral_sub hY hX, hXY, sub_self]
  have hsub : Integrable (fun x => g x * Y x - g x * X x) μ := hgY.sub hgX
  have hcm : Integrable (fun x => c * (Y x - X x)) μ := (hY.sub hX).const_mul c
  have h1 : ∫ x, g x * Y x ∂μ - ∫ x, g x * X x ∂μ = ∫ x, (g x - c) * (Y x - X x) ∂μ := by
    rw [← integral_sub hgY hgX]
    have : ∫ x, (g x - c) * (Y x - X x) ∂μ =
        ∫ x, ((g x * Y x - g x * X x) - c * (Y x - X x)) ∂μ := by
      congr 1; ext x; ring
    rw [this, integral_sub hsub hcm, integral_const_mul, h0, mul_zero, sub_zero]
  rw [h1]
  calc |∫ x, (g x - c) * (Y x - X x) ∂μ| = ‖∫ x, (g x - c) * (Y x - X x) ∂μ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, δ * |Y x - X x| ∂μ := by
      refine norm_integral_le_of_norm_le ((hY.sub hX).abs.const_mul δ) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgc x) (abs_nonneg _)
    _ = δ * ∫ x, |Y x - X x| ∂μ := integral_const_mul _ _

/-- **Normalized ratios of two nonnegative functions, in terms of the `L¹` distance.** Let
`Z, Z'` be integrable with positive integrals and `Z ≥ 0`. Then the two normalized functions
`Z / ∫ Z` and `Z' / ∫ Z'` satisfy
`∫ |Z / ∫ Z - Z' / ∫ Z'| ≤ 2 ∫ |Z - Z'| / ∫ Z'`. The two terms of the splitting
`Z / c - Z' / c' = (Z - Z') / c' + (Z / c) (c' - c) / c'` contribute `∫ |Z - Z'| / c'` each, as
`|c' - c| ≤ ∫ |Z - Z'|`. -/
theorem integral_abs_div_integral_sub_div_integral_le_div {Z Z' : α → ℝ}
    (hZ : Integrable Z μ) (hZ' : Integrable Z' μ) (hZ0 : ∀ x, 0 ≤ Z x)
    (hc : 0 < ∫ x, Z x ∂μ) (hc' : 0 < ∫ x, Z' x ∂μ) :
    ∫ x, |Z x / ∫ y, Z y ∂μ - Z' x / ∫ y, Z' y ∂μ| ∂μ ≤
      2 * (∫ x, |Z x - Z' x| ∂μ) / ∫ y, Z' y ∂μ := by
  set c := ∫ x, Z x ∂μ with hcdef
  set c' := ∫ x, Z' x ∂μ with hc'def
  have hdiff : Integrable (fun x => Z x - Z' x) μ := hZ.sub hZ'
  have hcc : |c' - c| ≤ ∫ x, |Z x - Z' x| ∂μ := by
    have : c' - c = -∫ x, (Z x - Z' x) ∂μ := by
      rw [integral_sub hZ hZ']; ring
    rw [this, abs_neg]
    exact abs_integral_le_integral_abs
  have hpt : ∀ x, |Z x / c - Z' x / c'| ≤ |Z x - Z' x| / c' + (Z x / c) * (|c' - c| / c') := by
    intro x
    have e : Z x / c - Z' x / c' = (Z x - Z' x) / c' + (Z x / c) * ((c' - c) / c') := by
      field_simp; ring
    rw [e]
    have h1 : |(Z x - Z' x) / c'| = |Z x - Z' x| / c' := by rw [abs_div, abs_of_pos hc']
    have h2 : |Z x / c * ((c' - c) / c')| = Z x / c * (|c' - c| / c') := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (hZ0 x) hc.le), abs_div, abs_of_pos hc']
    exact (abs_add_le _ _).trans (le_of_eq (by rw [h1, h2]))
  have hI1 : Integrable (fun x => |Z x - Z' x| / c') μ := hdiff.abs.div_const _
  have hI2 : Integrable (fun x => (Z x / c) * (|c' - c| / c')) μ :=
    (hZ.div_const c).mul_const _
  have hI0 : Integrable (fun x => |Z x / c - Z' x / c'|) μ :=
    ((hZ.div_const c).sub (hZ'.div_const c')).abs
  calc ∫ x, |Z x / c - Z' x / c'| ∂μ
      ≤ ∫ x, (|Z x - Z' x| / c' + (Z x / c) * (|c' - c| / c')) ∂μ :=
        integral_mono hI0 (hI1.add hI2) hpt
    _ = (∫ x, |Z x - Z' x| ∂μ) / c' + (∫ x, Z x ∂μ) / c * (|c' - c| / c') := by
        rw [integral_add hI1 hI2, integral_div, integral_mul_const, integral_div]
    _ = (∫ x, |Z x - Z' x| ∂μ) / c' + |c' - c| / c' := by
        rw [← hcdef, div_self hc.ne', one_mul]
    _ ≤ (∫ x, |Z x - Z' x| ∂μ) / c' + (∫ x, |Z x - Z' x| ∂μ) / c' := by gcongr
    _ = 2 * (∫ x, |Z x - Z' x| ∂μ) / c' := by ring

/-- **Normalized ratios of two nonnegative functions.** Let `Z, Z'` be integrable with positive
integrals, `Z ≥ 0`, and `|Z - Z'| ≤ κ Z'` pointwise. Then the two normalized functions
`Z / ∫ Z` and `Z' / ∫ Z'` are `2 κ` apart in `L¹(μ)`:
`∫ |Z / ∫ Z - Z' / ∫ Z'| ≤ 2 κ`. The two terms of the splitting
`Z / c - Z' / c' = (Z - Z') / c' + (Z / c) (c' - c) / c'` contribute `κ` each (this is the
splitting I + II of the proof of Talagrand's Lemma 6.6.2). -/
theorem integral_abs_div_integral_sub_div_integral_le {Z Z' : α → ℝ} {κ : ℝ}
    (hZ : Integrable Z μ) (hZ' : Integrable Z' μ) (hZ0 : ∀ x, 0 ≤ Z x)
    (hc : 0 < ∫ x, Z x ∂μ) (hc' : 0 < ∫ x, Z' x ∂μ) (hκ : ∀ x, |Z x - Z' x| ≤ κ * Z' x) :
    ∫ x, |Z x / ∫ y, Z y ∂μ - Z' x / ∫ y, Z' y ∂μ| ∂μ ≤ 2 * κ := by
  refine (integral_abs_div_integral_sub_div_integral_le_div hZ hZ' hZ0 hc hc').trans ?_
  have hint : ∫ x, |Z x - Z' x| ∂μ ≤ κ * ∫ x, Z' x ∂μ :=
    calc ∫ x, |Z x - Z' x| ∂μ ≤ ∫ x, κ * Z' x ∂μ :=
          integral_mono (hZ.sub hZ').abs (hZ'.const_mul κ) hκ
      _ = κ * ∫ x, Z' x ∂μ := integral_const_mul _ _
  rw [div_le_iff₀ hc']
  nlinarith

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.HalfLine
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.FixedPoints.Topology

/-!
# The positive fixed point of a bounded concave map of the half-line

A concave map `T : [0, ∞) → [0, J]` with `T 0 > 0` has a positive fixed point which attracts every
nonnegative start:

* `ConcaveOn.exists_isFixedPt_of_mapsTo_Icc`: the fixed point `u ∈ (0, J]`, the contraction
  `|T y - u| ≤ (1 - r) |y - u|` for `y ≥ 0`, and the convergence `T^[n] b → u` for `b ≥ 0`.

Cavity equations of ferromagnets in a positive field have this form, see
`Real.exists_isFixedPt_regularCavity`.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **The positive fixed point of a bounded concave map of the half-line.** Let `T` be concave on
`[0, ∞)` with values in `[0, J]` there and `T 0 > 0`. Then `T` has a fixed point `u ∈ (0, J]`, it
contracts towards `u` with a factor `1 - r < 1` on `[0, ∞)`, and its iterates converge to `u` from
every `b ≥ 0`.

Informal proof: `T` is increasing, so its iterates from `0` increase to a fixed point `u`. By
concavity the slope of the chord from `u` to `y ≥ 0` is at most the one from `u` to `0`, which is
`1 - T 0 / u ≤ 1 - T 0 / J`. -/
theorem ConcaveOn.exists_isFixedPt_of_mapsTo_Icc {T : ℝ → ℝ} {J : ℝ} (hT : ConcaveOn ℝ (Ici 0) T)
    (hmem : ∀ y, 0 ≤ y → T y ∈ Icc 0 J) (hT0 : 0 < T 0) :
    ∃ u ∈ Ioc 0 J, T u = u ∧
      (∃ r ∈ Ioc (0 : ℝ) 1, ∀ y, 0 ≤ y → |T y - u| ≤ (1 - r) * |y - u|) ∧
      ∀ b, 0 ≤ b → Tendsto (fun n => T^[n] b) atTop (𝓝 u) := by
  have hJ : 0 < J := hT0.trans_le (hmem 0 le_rfl).2
  have hmono : MonotoneOn T (Ici 0) := hT.monotoneOn_of_frequently_ge
    ((eventually_ge_atTop 0).mono fun y hy => ⟨hy, (hmem y hy).1⟩).frequently
  have hiter {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ T^[n] b := by
    induction n with
    | zero => exact hb
    | succ n ih => simpa only [Function.iterate_succ_apply'] using (hmem _ ih).1
  -- the iterates from `0` increase to the fixed point
  have hseq : Monotone fun n => T^[n] 0 := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact hT0.le
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T (n + 1)]
      exact hmono (hiter le_rfl n) (hiter le_rfl _) ih
  have hle (n : ℕ) : T^[n] 0 ≤ J := (hseq n.le_succ).trans (by
    simpa only [Function.iterate_succ_apply'] using (hmem _ (hiter le_rfl n)).2)
  have hbdd : BddAbove (range fun n => T^[n] 0) := ⟨J, forall_mem_range.2 hle⟩
  obtain ⟨u, hlim⟩ : ∃ u, Tendsto (fun n => T^[n] 0) atTop (𝓝 u) :=
    ⟨_, tendsto_atTop_ciSup hseq hbdd⟩
  have hu0 : 0 < u := hT0.trans_le (hseq.ge_of_tendsto hlim 1)
  have huJ : u ≤ J := le_of_tendsto' hlim hle
  have hfix : T u = u := isFixedPt_of_tendsto_iterate hlim
    (hT.continuousOn_interior.continuousAt (by simpa using Ioi_mem_nhds hu0))
  -- concavity gives the contraction towards `u`
  have hr1 : T 0 / J ≤ 1 := (div_le_one hJ).2 (hmem 0 le_rfl).2
  have hcontr (y : ℝ) (hy : 0 ≤ y) : |T y - u| ≤ (1 - T 0 / J) * |y - u| := by
    rcases eq_or_ne y u with rfl | hne
    · simp [hfix]
    have h0 : slope T u y ≤ 1 - T 0 / J :=
      (hT.slope_anti (x := u) hu0.le ⟨self_mem_Ici, hu0.ne⟩ ⟨hy, hne⟩ hy).trans <| by
        have h1 : slope T u 0 = 1 - T 0 / u := by
          rw [slope_def_field, hfix]
          field_simp [hu0.ne']
          ring
        rw [h1]
        exact sub_le_sub_left (div_le_div_of_nonneg_left hT0.le hu0 huJ) 1
    have hnonneg : 0 ≤ slope T u y := hmono.slope_nonneg hu0.le hy
    have heq : T y - u = slope T u y * (y - u) := by
      rw [slope_def_field, hfix, div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
    rw [heq, abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  refine ⟨u, ⟨hu0, huJ⟩, hfix, ⟨T 0 / J, ⟨div_pos hT0 hJ, hr1⟩, hcontr⟩, fun b hb => ?_⟩
  have hgeom (n : ℕ) : |T^[n] b - u| ≤ (1 - T 0 / J) ^ n * |b - u| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hcontr _ (hiter hb n)).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hr1))
  have h0 : Tendsto (fun n => (1 - T 0 / J) ^ n * |b - u|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hr1)
      (sub_lt_self 1 (div_pos hT0 hJ))).mul_const |b - u|
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm hgeom h0)

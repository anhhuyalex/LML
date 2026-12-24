/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import TauCeti.Analysis.Calculus.Deriv.PositivePart
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# A smoothing of the positive part, and soft thresholding

The function `u ↦ (max (u + ε) 0 ^ 2 - max (u - ε) 0 ^ 2) / (4 ε)` is a differentiable
approximation of `u ↦ max u 0`, with a monotone Lipschitz derivative with values in `[0, 1]`.
Soft thresholding is a difference of two positive parts and is `1`-Lipschitz.

## Main results

* `Real.abs_smoothedPosPart_sub_max_le`, `Real.hasDerivAt_smoothedPosPart`,
  `Real.lipschitzWith_smoothedPosPartDeriv`: the smoothing and its derivative.
* `TauCeti.softThreshold_eq_max_sub_max`, `TauCeti.lipschitzWith_softThreshold`.

## References

The smoothing is the elementary quadratic mollification of the positive part; it is in none of the
source texts of this library.
-/

@[expose] public section

noncomputable section

namespace Real

/-- A smoothing of the positive part at the scale `ε`. -/
local notation "𝐏[" ε ", " u "]" => (max (u + ε) 0 ^ 2 - max (u - ε) 0 ^ 2) / (4 * ε)

/-- The smoothed positive part is uniformly `ε / 4`-close to the positive part. -/
theorem abs_smoothedPosPart_sub_max_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |𝐏[ε, u] - max u 0| ≤ ε / 4 := by
  have h4 : (0 : ℝ) < 4 * ε := by positivity
  rw [div_sub' h4.ne', abs_div, abs_of_pos h4, div_le_iff₀ h4, abs_le]
  have e1 : ε / 4 * (4 * ε) = ε ^ 2 := by ring
  rcases le_total u (-ε) with h1 | h1
  · rw [max_eq_right (by linarith : u + ε ≤ 0), max_eq_right (by linarith : u - ε ≤ 0),
      max_eq_right (by linarith : u ≤ 0), e1]
    constructor <;> nlinarith
  rcases le_total ε u with h2 | h2
  · rw [max_eq_left (by linarith : 0 ≤ u + ε), max_eq_left (by linarith : 0 ≤ u - ε),
      max_eq_left (by linarith : 0 ≤ u), e1]
    constructor <;> nlinarith
  rw [max_eq_left (by linarith : 0 ≤ u + ε), max_eq_right (by linarith : u - ε ≤ 0), e1]
  rcases le_total u 0 with h3 | h3
  · rw [max_eq_right h3]
    constructor <;> nlinarith
  · rw [max_eq_left h3]
    constructor <;> nlinarith

/-- The derivative of the smoothed positive part. -/
local notation "𝐏'[" ε ", " u "]" => (max (u + ε) 0 - max (u - ε) 0) / (2 * ε)

/-- The smoothed positive part is differentiable. -/
theorem hasDerivAt_smoothedPosPart {ε : ℝ} (hε : ε ≠ 0) (u : ℝ) :
    HasDerivAt (fun u => 𝐏[ε, u]) 𝐏'[ε, u] u := by
  have h (c : ℝ) : HasDerivAt (fun u => max (u + c) 0 ^ 2) (2 * max (u + c) 0) u := by
    simpa using (TauCeti.hasDerivAt_max_zero_pow (n := 2) (by norm_num) (u + c)).comp_add_const u c
  have h' := ((h ε).sub (h (-ε))).div_const (4 * ε)
  simp only [← sub_eq_add_neg] at h'
  refine h'.congr_deriv ?_
  field_simp
  ring

/-- The derivative of the smoothed positive part is monotone. -/
theorem monotone_smoothedPosPartDeriv {ε : ℝ} (hε : 0 < ε) : Monotone fun u => 𝐏'[ε, u] := by
  intro u v huv
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [max_def]
  split_ifs <;> linarith

/-- The derivative of the smoothed positive part is nonnegative. -/
theorem smoothedPosPartDeriv_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ 𝐏'[ε, u] :=
  div_nonneg (sub_nonneg.2 (max_le_max (by linarith) le_rfl)) (by positivity)

/-- The derivatives of the smoothed positive part at `u` and `-u` add up to `1`. -/
theorem smoothedPosPartDeriv_add_neg {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    𝐏'[ε, u] + 𝐏'[ε, -u] = 1 := by
  have h (c : ℝ) : max (-u + c) 0 = max (u - c) 0 - (u - c) := by
    rw [show -u + c = -(u - c) by ring]
    rcases le_total (u - c) 0 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h, zero_sub]
    · rw [max_eq_right (by linarith), max_eq_left h, sub_self]
  rw [sub_eq_add_neg (-u), h ε, h (-ε), sub_neg_eq_add, ← add_div,
    div_eq_one_iff_eq (by positivity)]
  ring

/-- The derivative of the smoothed positive part is Lipschitz. -/
theorem lipschitzWith_smoothedPosPartDeriv {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (1 / ε).toNNReal fun u => 𝐏'[ε, u] := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ε), div_le_iff₀ (by positivity)]
  have h (c : ℝ) : |max (u + c) 0 - max (v + c) 0| ≤ |u - v| := by
    simpa using abs_max_sub_max_le_abs (u + c) (v + c) 0
  have e1 : 1 / ε * |u - v| * (2 * ε) = |u - v| + |u - v| := by
    field_simp
    ring
  rw [e1]
  have h2 := h (-ε)
  simp only [← sub_eq_add_neg] at h2
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add (h ε) h2))
  ring

end Real

namespace TauCeti

/-- Soft thresholding is the difference of two positive parts. -/
theorem softThreshold_eq_max_sub_max {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    TauCeti.softThreshold lam x = max (x - lam) 0 - max (-x - lam) 0 := by
  rcases le_total lam x with h | h
  · rw [TauCeti.softThreshold_of_le hlam h, max_eq_left (by linarith),
      max_eq_right (by linarith), sub_zero]
  rcases le_total x (-lam) with h' | h'
  · rw [TauCeti.softThreshold_of_le_neg hlam h', max_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [TauCeti.softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), max_eq_right (by linarith),
    max_eq_right (by linarith), sub_zero]

/-- Soft thresholding at a nonnegative level is `1`-Lipschitz. -/
theorem lipschitzWith_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith 1 (softThreshold lam) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, softThreshold_eq_max_sub_max hlam,
    softThreshold_eq_max_sub_max hlam]
  rcases le_total x y with h | h
  · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h), abs_le]
    simp only [max_def]
    constructor <;> split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
    simp only [max_def]
    constructor <;> split_ifs <;> linarith

end TauCeti

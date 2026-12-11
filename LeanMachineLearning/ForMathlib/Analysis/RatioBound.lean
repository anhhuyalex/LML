/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Ratio comparison lemma

This file formalizes the elementary ratio bound (Talagrand, Lemma 1.7.14):
if `|A'| ≤ B'` and `1 ≤ B`, then `|A' / B' - A / B| ≤ |A - A'| + |B - B'|`,
together with elementary quotient bounds in a linearly ordered field, among them the tangent-line
bound `two_div_sub_div_sq_le_inv : 2/D - y/D² ≤ 1/y` and `sq_div_le_sq_of_one_le :
(x/d)² ≤ x²` for `d ≥ 1`.
-/

@[expose] public section

/-- A numerator bound and a positive lower bound on the absolute denominator bound a
quotient. The denominator itself may be negative. -/
theorem abs_div_le_div_of_le_abs {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x D b δ : K}
    (hδ : 0 < δ) (hD : δ ≤ |D|) (hx : |x| ≤ b) : |x / D| ≤ b / δ := by
  rw [abs_div]
  exact div_le_div₀ ((abs_nonneg _).trans hx) hx hδ hD

/-- A square root denominator bounded below by `√δ` for `δ ≤ s`. -/
theorem abs_div_sqrt_le_abs_div_sqrt (x s δ : ℝ) (hδ : 0 < δ) (hs : δ ≤ s) :
    |x / Real.sqrt s| ≤ |x| / Real.sqrt δ := by
  refine abs_div_le_div_of_le_abs (Real.sqrt_pos.2 hδ) ?_ le_rfl
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hs

/-- The tangent-line bound for `y ↦ 1/y` at `D`: `2/D - y/D² ≤ 1/y` for `y > 0`, since the
difference is `(y - D)² / (y D²)`. (For `D = 0` the left side is the junk value `0`.) -/
theorem two_div_sub_div_sq_le_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {y : K} (hy : 0 < y) (D : K) : 2 / D - y / D ^ 2 ≤ y⁻¹ := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp [hy.le]
  have h : y⁻¹ - (2 / D - y / D ^ 2) = (y - D) ^ 2 / (y * D ^ 2) := by
    field_simp; ring
  rw [← sub_nonneg, h]; positivity

/-- Dividing by a number at least `1` does not increase a square. -/
theorem sq_div_le_sq_of_one_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x d : K} (hd : 1 ≤ d) : (x / d) ^ 2 ≤ x ^ 2 := by
  rw [div_pow]
  exact div_le_self (sq_nonneg x) (one_le_pow₀ hd)

/-- Dividing by a coefficient bounded below by `3/4` costs at most a factor `4/3`. -/
theorem abs_div_le_four_thirds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x D b : K} (hD : 3 / 4 ≤ D) (hx : |x| ≤ b) :
    |x / D| ≤ 4 / 3 * b :=
  (abs_div_le_div_of_le_abs (by norm_num) (hD.trans (le_abs_self D)) hx).trans_eq (by ring)

/-- A contraction coefficient in `[0,r]`, with `r<1`, gives a positive denominator
and a uniform bound for `a/(1-κ*a)` whenever `a` belongs to `[0,1]`. -/
theorem one_sub_mul_div_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {κ a r : K} (hκ0 : 0 ≤ κ) (hκr : κ ≤ r)
    (ha : a ∈ Set.Icc (0 : K) 1) (hr : r < 1) :
    1 - r ≤ 1 - κ * a ∧ 0 ≤ a / (1 - κ * a) ∧ a / (1 - κ * a) ≤ 1 / (1 - r) := by
  have hd : 1 - r ≤ 1 - κ * a := by
    nlinarith [mul_le_mul_of_nonneg_left ha.2 hκ0]
  have hp : 0 < 1 - r := by linarith
  have hD : 0 < 1 - κ * a := hp.trans_le hd
  refine ⟨hd, div_nonneg ha.1 hD.le, ?_⟩
  exact (div_le_div_of_nonneg_left ha.1 hp hd).trans
    (div_le_div_of_nonneg_right ha.2 hp.le)

/-- **Talagrand Lemma 1.7.14 (Ratio comparison lemma).**
If `|A'| ≤ B'` and `1 ≤ B`, then `|A' / B' - A / B| ≤ |A - A'| + |B - B'|`.
As in the book, `B' > 0` is not assumed: `|A'| ≤ B'` gives `B' ≥ 0`, and when `B' = 0` also
`A' = 0`, so the left side is `|A / B| ≤ |A|`. Valid in any linearly ordered field. -/
theorem abs_div_sub_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A A' B B' : K} (hA' : |A'| ≤ B') (hB : 1 ≤ B) :
    |A' / B' - A / B| ≤ |A - A'| + |B - B'| := by
  have hB_pos : 0 < B := by linarith
  have hB_ne : B ≠ 0 := hB_pos.ne'
  rcases ((abs_nonneg A').trans hA').eq_or_lt with hB'0 | hB'
  · obtain rfl : A' = 0 := abs_nonpos_iff.1 (hB'0 ▸ hA')
    subst hB'0
    rw [div_zero, zero_sub, abs_neg, sub_zero, sub_zero, abs_div, abs_of_pos hB_pos]
    exact (div_le_self (abs_nonneg A) hB).trans (le_add_of_nonneg_right hB_pos.le)
  have hB'_ne : B' ≠ 0 := hB'.ne'
  have h_id : A' / B' - A / B = (A' / B') * ((B - B') / B) + (A' - A) / B := by
    field_simp
    ring
  rw [h_id]
  refine (abs_add_le _ _).trans ?_
  have h_id2 : |(A' / B') * ((B - B') / B)| = (|A'| / B') * (|B - B'| / B) := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hB', abs_of_pos hB_pos]
  have h_id3 : |(A' - A) / B| = |A' - A| / B := by
    rw [abs_div, abs_of_pos hB_pos]
  rw [h_id2, h_id3]
  have h_ratio : |A'| / B' ≤ 1 := (div_le_one₀ hB').mpr hA'
  have h_term1 : (|A'| / B') * (|B - B'| / B) ≤ |B - B'| := by
    calc (|A'| / B') * (|B - B'| / B)
      _ ≤ 1 * (|B - B'| / B) := mul_le_mul_of_nonneg_right h_ratio (by positivity)
      _ = |B - B'| / B := one_mul _
      _ ≤ |B - B'| := div_le_self (abs_nonneg _) hB
  have h_term2 : |A' - A| / B ≤ |A - A'| := by
    rw [abs_sub_comm A' A]
    exact div_le_self (abs_nonneg _) hB
  linarith

/-- A generalized ratio comparison bound:
if `0 < B'`, `0 < B` and `|A / B| ≤ C`, then
`|A' / B' - A / B| ≤ (B')⁻¹ * (|A' - A| + C * |B' - B|)`. Valid in any linearly ordered field. -/
theorem abs_div_sub_div_le_of_denom_ge {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A A' B B' C : K}
    (hB' : 0 < B') (hB : 0 < B) (hAB : |A / B| ≤ C) :
    |A' / B' - A / B| ≤ (B')⁻¹ * (|A' - A| + C * |B' - B|) := by
  have hB_ne : B ≠ 0 := hB.ne'
  have hB'_ne : B' ≠ 0 := hB'.ne'
  have h_id : A' / B' - A / B = (A' - A) / B' - (A / B) * ((B' - B) / B') := by
    field_simp
    ring
  rw [h_id]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div, abs_mul, abs_of_pos hB']
  have h1 : |A| / |B| * (|B' - B| / B') ≤ C * (|B' - B| / B') := by
    rw [← abs_div]
    exact mul_le_mul_of_nonneg_right hAB (by positivity)
  calc |A' - A| / B' + |A| / |B| * (|B' - B| / B')
    _ ≤ |A' - A| / B' + C * (|B' - B| / B') := add_le_add_right h1 (|A' - A| / B')
    _ = (B')⁻¹ * (|A' - A| + C * |B' - B|) := by
      have : |A' - A| / B' + C * (|B' - B| / B') = (|A' - A| + C * |B' - B|) / B' := by ring
      rw [this, div_eq_inv_mul]

/-- **Ratio comparison with a nonnegative numerator-controlled quotient.** If `|A'| ≤ B'`, `0 ≤ B`
and `B' = 0` whenever `B = 0`, then `|A' / B' - A / B| ≤ |(A - A') / B| + |(B - B') / B|`.
Unlike `abs_div_sub_div_le`, the denominator `B` is only nonnegative (for a Gibbs ratio
`⟨f'⟩ / ⟨f⟩` of unnormalized integrals, `B = ⟨f⟩` can be any nonnegative number). -/
theorem abs_div_sub_div_le_abs_div_add_abs_div {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A A' B B' : K} (hB : 0 ≤ B) (hA' : |A'| ≤ B')
    (h0 : B = 0 → B' = 0) :
    |A' / B' - A / B| ≤ |(A - A') / B| + |(B - B') / B| := by
  rcases hB.eq_or_lt with hB0 | hBpos
  · have := h0 hB0.symm
    subst this
    obtain rfl : A' = 0 := abs_nonpos_iff.1 (by simpa using hA')
    simp [← hB0]
  rcases ((abs_nonneg A').trans hA').eq_or_lt with hB'0 | hB'
  · obtain rfl : A' = 0 := abs_nonpos_iff.1 (hB'0 ▸ hA')
    subst hB'0
    rw [div_zero, zero_sub, abs_neg, abs_div, abs_div, sub_zero, sub_zero,
      abs_of_pos hBpos, div_self hBpos.ne', abs_one]
    simp only [le_add_iff_nonneg_right, zero_le_one]
  have h_id : A' / B' - A / B = (A' / B') * ((B - B') / B) + (A' - A) / B := by
    field_simp
    ring
  rw [h_id]
  refine (abs_add_le _ _).trans ?_
  have h_ratio : |A' / B'| ≤ 1 := by
    rw [abs_div, abs_of_pos hB']
    exact (div_le_one₀ hB').mpr hA'
  rw [abs_mul, ← neg_sub A A', neg_div, abs_neg]
  have := mul_le_of_le_one_left (abs_nonneg ((B - B') / B)) h_ratio
  linarith

/-- **Ratio comparison for a vector numerator.** If `‖v‖ ≤ c` and `c = 0` whenever `a = 0`
(`a ≥ 0`), then `‖c⁻¹ • v - a⁻¹ • u‖ ≤ ‖a⁻¹ • (u - v)‖ + |(a - c) / a|`. It is the case `E = ℝ` of
`abs_div_sub_div_le_abs_div_add_abs_div` for a numerator valued in any real normed space; the
denominators are real (`⟨f⟩`, as for the Gibbs ratio `⟨f'⟩ / ⟨f⟩` of a vector observable). -/
theorem norm_inv_smul_sub_inv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {a c : ℝ} (ha : 0 ≤ a) (hv : ‖v‖ ≤ c) (h0 : a = 0 → c = 0) :
    ‖c⁻¹ • v - a⁻¹ • u‖ ≤ ‖a⁻¹ • (u - v)‖ + |(a - c) / a| := by
  rcases ha.eq_or_lt with ha0 | hapos
  · have hc := h0 ha0.symm
    subst hc
    have hv0 : v = 0 := norm_le_zero_iff.1 hv
    simp [← ha0, hv0]
  rcases ((norm_nonneg v).trans hv).eq_or_lt with hc0 | hcpos
  · have hv0 : v = 0 := norm_le_zero_iff.1 (hc0 ▸ hv)
    subst hv0
    rw [← hc0]
    simp only [inv_zero, smul_zero, zero_sub, norm_neg, sub_zero, norm_smul]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hco : c⁻¹ = a⁻¹ + (a - c) / a * c⁻¹ := by
    field_simp
    ring
  have hid : c⁻¹ • v - a⁻¹ • u = a⁻¹ • (v - u) + ((a - c) / a * c⁻¹) • v := by
    rw [show c⁻¹ • v = (a⁻¹ + (a - c) / a * c⁻¹) • v from by rw [← hco]]
    module
  rw [hid, ← norm_neg (a⁻¹ • (u - v)), ← smul_neg, neg_sub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hcpos), mul_assoc]
  calc |(a - c) / a| * (c⁻¹ * ‖v‖) ≤ |(a - c) / a| * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← div_eq_inv_mul]
        exact (div_le_one hcpos).2 hv
    _ = _ := mul_one _

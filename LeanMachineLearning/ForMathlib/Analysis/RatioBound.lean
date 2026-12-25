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

/-- Dividing by a number at least `A⁻¹` costs at most a factor `A`. -/
theorem abs_div_le_mul_of_inv_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x D A b : K} (hA : 0 < A) (hD : A⁻¹ ≤ D) (hx : |x| ≤ b) :
    |x / D| ≤ A * b :=
  (abs_div_le_div_of_le_abs (inv_pos.2 hA) (hD.trans (le_abs_self D)) hx).trans_eq (by
    rw [div_inv_eq_mul, mul_comm])

/-- Dividing an approximate equation `D x ≈ n y` by a number `D` that is at least `A⁻¹`. -/
theorem abs_sub_div_mul_le_of_inv_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A D b : K} (x y n : K) (hA : 0 < A) (hD : A⁻¹ ≤ D) (h : |D * x - n * y| ≤ b) :
    |x - n / D * y| ≤ A * b := by
  have hD0 : D ≠ 0 := ((inv_pos.2 hA).trans_le hD).ne'
  have he : x - n / D * y = (D * x - n * y) / D := by field_simp
  exact he ▸ abs_div_le_mul_of_inv_le hA hD h

/-- Dividing a number of `[0, 1]` by a number at least `A⁻¹` gives a number of `[0, A]`. -/
theorem div_mem_Icc_of_inv_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a D A : K} (hA : 0 < A) (hD : A⁻¹ ≤ D) (ha : a ∈ Set.Icc (0 : K) 1) :
    a / D ∈ Set.Icc 0 A :=
  ⟨div_nonneg ha.1 ((inv_pos.2 hA).le.trans hD), (le_abs_self _).trans
    ((abs_div_le_mul_of_inv_le hA hD ((abs_of_nonneg ha.1).trans_le ha.2)).trans_eq (mul_one A))⟩

/-- **Stability of `a / (1 - b a)`.** If `a, a' ∈ [0, 1]` and both denominators are at least `A⁻¹`,
then `a / (1 - b a)` and `a' / (1 - b' a')` differ by at most `A² (|a - a'| + |b - b'|)`. -/
theorem abs_div_one_sub_mul_sub_div_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a a' b b' A : K} (hA : 0 < A) (ha : a ∈ Set.Icc (0 : K) 1)
    (ha' : a' ∈ Set.Icc (0 : K) 1) (hD : A⁻¹ ≤ 1 - b * a) (hD' : A⁻¹ ≤ 1 - b' * a') :
    |a / (1 - b * a) - a' / (1 - b' * a')| ≤ A ^ 2 * (|a - a'| + |b - b'|) := by
  have hA' := inv_pos.2 hA
  have h0 := hA'.trans_le hD
  have h0' := hA'.trans_le hD'
  rw [div_sub_div _ _ h0.ne' h0'.ne']
  refine abs_div_le_mul_of_inv_le (by positivity) (by rw [sq, mul_inv]; gcongr) ?_
  rw [show a * (1 - b' * a') - (1 - b * a) * a' = (a - a') + a * a' * (b - b') by ring]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_nonneg (mul_nonneg ha.1 ha'.1)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left ha'.1 ha.2).trans ha'.2)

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
Unlike in `abs_div_sub_div_le_abs_sub_add_abs_sub`, the denominator `B` is only nonnegative (for
a Gibbs ratio `⟨f'⟩ / ⟨f⟩` of unnormalized integrals, `B = ⟨f⟩` can be any nonnegative number). -/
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

/-- **Talagrand Lemma 1.7.14 (Ratio comparison lemma).**
If `|A'| ≤ B'` and `1 ≤ B`, then `|A' / B' - A / B| ≤ |A - A'| + |B - B'|`.
As in the book, `B' > 0` is not assumed: `|A'| ≤ B'` gives `B' ≥ 0`, and when `B' = 0` also
`A' = 0`, so the left side is `|A / B| ≤ |A|`. Valid in any linearly ordered field. -/
theorem abs_div_sub_div_le_abs_sub_add_abs_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A A' B B' : K} (hA' : |A'| ≤ B') (hB : 1 ≤ B) :
    |A' / B' - A / B| ≤ |A - A'| + |B - B'| := by
  have hB0 : 0 < B := one_pos.trans_le hB
  refine (abs_div_sub_div_le_abs_div_add_abs_div hB0.le hA' fun h => absurd h hB0.ne').trans ?_
  rw [abs_div, abs_div, abs_of_pos hB0]
  exact add_le_add (div_le_self (abs_nonneg _) hB) (div_le_self (abs_nonneg _) hB)

/-- **Ratio comparison for a vector numerator.** If `‖v‖ ≤ c` and `c = 0` whenever `a = 0`
(`a ≥ 0`), then `‖c⁻¹ • v - a⁻¹ • u‖ ≤ ‖a⁻¹ • (u - v)‖ + |(a - c) / a|`. It is the case `E = ℝ` of
`abs_div_sub_div_le_abs_div_add_abs_div` for a numerator valued in any real normed space; the
denominators are real (`⟨f⟩`, as for the Gibbs ratio `⟨f'⟩ / ⟨f⟩` of a vector observable). -/
theorem norm_inv_smul_sub_inv_smul_le_norm_add_abs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E} {a c : ℝ} (ha : 0 ≤ a) (hv : ‖v‖ ≤ c) (h0 : a = 0 → c = 0) :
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

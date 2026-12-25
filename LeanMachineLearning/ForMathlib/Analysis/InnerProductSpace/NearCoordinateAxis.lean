/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A vector with small off-diagonal mass lies near a coordinate axis

Talagrand, Lemma 4.3.11, (4.94)--(4.101), the deterministic part. Let `z ∈ ℝ^κ`, `m > 0` and
`0 < ξ ≤ 1`. If `(‖z‖² - m²)² + (‖z‖⁴ - ∑ zₖ⁴) ≤ ξ² m⁴ / 16`, then `z` is within `ξ m` of one of the
points `± m eₖ`. Note `‖z‖⁴ - ∑ zₖ⁴ = ∑_{k ≠ l} zₖ² zₗ²`.
-/

@[expose] public section

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `‖z - c eₖ‖² = ‖z‖² - zₖ² + (zₖ - c)²`. -/
theorem EuclideanSpace.norm_sq_sub_smul_single (z : EuclideanSpace ℝ κ) (k : κ) (c : ℝ) :
    ‖z - c • EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = ‖z‖ ^ 2 - z k ^ 2 + (z k - c) ^ 2 := by
  have h : ∀ l, ‖(z - c • EuclideanSpace.single k (1 : ℝ)) l‖ ^ 2 =
      z l ^ 2 - (if l = k then z k ^ 2 else 0) + (if l = k then (z k - c) ^ 2 else 0) := by
    intro l
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  rw [EuclideanSpace.norm_sq_eq z, EuclideanSpace.norm_sq_eq, sum_congr rfl fun l _ => h l]
  simp [sum_add_distrib, sum_sub_distrib]

/-- If `|n² - m²| ≤ c m²` with `n ≥ 0` and `m > 0`, then `|n - m| ≤ c m`. -/
theorem abs_sub_le_of_abs_sq_sub_sq_le {n m c : ℝ} (hm : 0 < m) (hn : 0 ≤ n)
    (h : |n ^ 2 - m ^ 2| ≤ c * m ^ 2) : |n - m| ≤ c * m := by
  refine le_of_mul_le_mul_right ?_ hm
  calc |n - m| * m ≤ |n - m| * (n + m) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) (abs_nonneg _)
    _ = |n ^ 2 - m ^ 2| := by
        rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hn hm), mul_comm]
    _ ≤ c * m * m := by rwa [mul_assoc, ← sq]

/-- The numerical core of (4.97)--(4.101): if `|n² - m²| ≤ ξ m² / 4` and `n² - s² ≤ ξ² m² / 12`
with `0 ≤ s ≤ n`, then `(n² - s²) + (s - m)² < (ξ m)²`. -/
private theorem sq_sub_sq_add_sq_sub_lt {n s m ξ : ℝ} (hm : 0 < m) (hξ0 : 0 < ξ)
    (hs0 : 0 ≤ s) (hsn : s ≤ n) (hA : |n ^ 2 - m ^ 2| ≤ ξ * m ^ 2 / 4)
    (hd : n ^ 2 - s ^ 2 ≤ ξ ^ 2 * m ^ 2 / 12) : (n ^ 2 - s ^ 2) + (s - m) ^ 2 < (ξ * m) ^ 2 := by
  have hξm : 0 < ξ * m := mul_pos hξ0 hm
  have hns : n - s ≤ ξ * m / 3 := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq (b := ξ * m / 3) ?_ (by positivity))
    have := mul_nonneg hs0 (sub_nonneg.2 hsn)
    linarith [sq_nonneg (ξ * m)]
  have hnm := abs_sub_le_of_abs_sq_sub_sq_le hm (hs0.trans hsn) (c := ξ / 4) (by linarith)
  have hnm' := abs_le.1 hnm
  have hsm : (s - m) ^ 2 ≤ (7 * ξ * m / 12) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith [mul_pos hξm hξm]

/-- **Talagrand, Lemma 4.3.11, deterministic part, (4.94)--(4.101).** If the off-diagonal mass
`‖z‖⁴ - ∑ zₖ⁴` and `(‖z‖² - m²)²` are together at most `ξ² m⁴ / 16`, then `z` is within `ξ m`
of `m eₖ` or of `-m eₖ` for some coordinate `k`. -/
theorem EuclideanSpace.exists_norm_sub_smul_single_lt {z : EuclideanSpace ℝ κ} {m ξ : ℝ}
    (hm : 0 < m) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (h : (‖z‖ ^ 2 - m ^ 2) ^ 2 + (‖z‖ ^ 4 - ∑ k, z k ^ 4) ≤ ξ ^ 2 * m ^ 4 / 16) :
    ∃ k, ‖z - m • EuclideanSpace.single k (1 : ℝ)‖ < ξ * m ∨
      ‖z + m • EuclideanSpace.single k (1 : ℝ)‖ < ξ * m := by
  have hN2 : ‖z‖ ^ 2 = ∑ l, z l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun l _ => by rw [Real.norm_eq_abs, sq_abs]
  have hm4 : 0 < m ^ 4 := by positivity
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1
  have : Nonempty κ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : ‖z‖ ^ 2 = 0 := by rw [hN2]; exact sum_eq_zero fun l => isEmptyElim l
    have h4 : ∑ k, z k ^ 4 = 0 := sum_eq_zero fun l => isEmptyElim l
    rw [h4, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, h0] at h
    linarith [mul_le_mul_of_nonneg_right hξ2 hm4.le]
  obtain ⟨k, -, hk⟩ := exists_max_image (univ : Finset κ) (fun l => z l ^ 2) univ_nonempty
  have hmax : ∀ l, z l ^ 2 ≤ z k ^ 2 := fun l => hk l (mem_univ l)
  set n := ‖z‖ with hn
  have h4 : ∑ l, z l ^ 4 ≤ z k ^ 2 * n ^ 2 := by
    rw [hN2, mul_sum]
    exact sum_le_sum fun l _ => by
      rw [show z l ^ 4 = z l ^ 2 * z l ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hmax l) (sq_nonneg _)
  have hzk : z k ^ 2 ≤ n ^ 2 := by
    rw [hN2]
    exact single_le_sum (f := fun l => z l ^ 2) (fun l _ => sq_nonneg _) (mem_univ k)
  have hbnn : 0 ≤ n ^ 2 * (n ^ 2 - z k ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hA : (n ^ 2 - m ^ 2) ^ 2 ≤ (ξ * m ^ 2 / 4) ^ 2 := by linarith
  have hA' := abs_le_of_sq_le_sq hA (by positivity)
  have hn2 : 3 * m ^ 2 / 4 ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hξ1 (sq_nonneg m)
    linarith [(abs_le.1 hA').1]
  have hd : n ^ 2 - z k ^ 2 ≤ ξ ^ 2 * m ^ 2 / 12 := by
    have hpos : 0 < 3 * m ^ 2 / 4 := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith [mul_nonneg (sub_nonneg.2 hn2) (sub_nonneg.2 hzk), sq_nonneg (n ^ 2 - m ^ 2)]
  have hsn : |z k| ≤ n := abs_le_of_sq_le_sq (by simpa using hzk) (norm_nonneg z)
  have hdist : ∀ c : ℝ, (z k - c) ^ 2 = (|z k| - m) ^ 2 →
      ‖z - c • EuclideanSpace.single k (1 : ℝ)‖ < ξ * m := fun c hc => by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [EuclideanSpace.norm_sq_sub_smul_single, hc]
    have := sq_sub_sq_add_sq_sub_lt hm hξ0 (abs_nonneg _) hsn hA' (by rwa [sq_abs])
    rwa [sq_abs] at this
  refine ⟨k, ?_⟩
  rcases le_or_gt 0 (z k) with hz | hz
  · exact Or.inl (hdist m (by rw [abs_of_nonneg hz]))
  · refine Or.inr ?_
    have := hdist (-m) (by rw [abs_of_neg hz]; ring)
    rwa [neg_smul, sub_neg_eq_add] at this

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mixed second difference of a function of two variables

If `∂₁ F` is Lipschitz in the second variable, the mixed second difference
`F x' y' - F x y' - F x' y + F x y` is bounded by the product of the two increments. Applied to
`F x y = ψ (x + y)` this is the bound `|ψ (s + a + b) - ψ (s + a) - ψ (s + b) + ψ s| ≤ M |a| |b|`
for `ψ'` which is `M`-Lipschitz; it is the second-order remainder of a function of a sum of
independent variables.
-/

@[expose] public section

open Set

/-- **The mixed second difference** of `F` on `s × t` is at most `M |x' - x| |y' - y|` if
`∂₁ F x y` exists and is `M`-Lipschitz in `y`. -/
theorem abs_sub_sub_sub_add_le_of_hasDerivAt {s t : Set ℝ} (hs : Convex ℝ s)
    {F F₁ : ℝ → ℝ → ℝ} {M : ℝ} (hF : ∀ x ∈ s, ∀ y ∈ t, HasDerivAt (fun x => F x y) (F₁ x y) x)
    (hM : ∀ x ∈ s, ∀ y ∈ t, ∀ y' ∈ t, |F₁ x y' - F₁ x y| ≤ M * |y' - y|) {x x' y y' : ℝ}
    (hx : x ∈ s) (hx' : x' ∈ s) (hy : y ∈ t) (hy' : y' ∈ t) :
    |F x' y' - F x y' - F x' y + F x y| ≤ M * |x' - x| * |y' - y| := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => F z y' - F z y) (f' := fun z => F₁ z y' - F₁ z y) (C := M * |y' - y|)
    (fun z hz => ((hF z hz y' hy').sub (hF z hz y hy)).hasDerivWithinAt)
    (fun z hz => by simpa [Real.norm_eq_abs] using hM z hz y hy y' hy') hx hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |F x' y' - F x y' - F x' y + F x y|
      = |(F x' y' - F x' y) - (F x y' - F x y)| := by ring_nf
    _ ≤ M * |y' - y| * |x' - x| := h
    _ = M * |x' - x| * |y' - y| := by ring

open Finset

/-- **The remainder of a function of a sum**: if `ψ` has mixed second differences bounded by
`M |a| |b|`, then `ψ (s + ∑ d i)` differs from `ψ s + ∑ (ψ (s + d k) - ψ s)` by at most
`M ∑ k, |∑ i < k, d i| |d k|`. -/
theorem abs_sub_sub_sum_le_of_second_difference {ψ : ℝ → ℝ} {M : ℝ}
    (h : ∀ s a b, |ψ (s + a + b) - ψ (s + a) - ψ (s + b) + ψ s| ≤ M * |a| * |b|) (s : ℝ)
    (d : ℕ → ℝ) (n : ℕ) :
    |ψ (s + ∑ i ∈ range n, d i) - ψ s - ∑ k ∈ range n, (ψ (s + d k) - ψ s)| ≤
      M * ∑ k ∈ range n, |∑ i ∈ range k, d i| * |d k| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add]
    have h1 := h s (∑ i ∈ range n, d i) (d n)
    rw [← add_assoc]
    calc |ψ (s + ∑ i ∈ range n, d i + d n) - ψ s - (∑ k ∈ range n, (ψ (s + d k) - ψ s) +
          (ψ (s + d n) - ψ s))|
        = |(ψ (s + ∑ i ∈ range n, d i) - ψ s - ∑ k ∈ range n, (ψ (s + d k) - ψ s)) +
          (ψ (s + ∑ i ∈ range n, d i + d n) - ψ (s + ∑ i ∈ range n, d i) - ψ (s + d n) +
            ψ s)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih (h1.trans_eq (by ring)))

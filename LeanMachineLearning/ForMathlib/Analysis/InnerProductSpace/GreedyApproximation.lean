/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Greedy approximation in an inner product space

Let `H 0, H 1, …` be arbitrary sets in an inner product space. Every vector `h` has an approximation
by a linear combination of `n ≤ ε⁻²` vectors, one from each of the sets `H 0, …, H (n - 1)`, such
that the error is almost orthogonal to all the vectors of the next set `H n`. The number of terms
does not depend on `h` or on the sets. This is the source of the weak regularity lemma for graphs
and functions of two variables.

The approximation is constructed step by step: if a vector of the next set has a large inner product
with the error, then a multiple of this vector is subtracted, and the square of the norm of the
error decreases by at least `ε² ‖h‖²`.

## Main results

* `exists_sum_smul_forall_norm_inner_sub_le`: the approximation.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Lemma A.1.
* [L. Lovász, B. Szegedy, *Szemerédi's lemma for the analyst*, GAFA 17, 2007].
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If a vector `y` has the inner product at least `ε ‖y‖` with `r`, then a multiple of `y` can be
subtracted from `r` such that the square of the norm decreases by `ε²`. -/
theorem exists_norm_sub_smul_sq_le {y r : E} {ε : ℝ} (hε : 0 ≤ ε) (h : ε * ‖y‖ < ‖⟪y, r⟫_𝕜‖) :
    ∃ c : 𝕜, ‖r - c • y‖ ^ 2 ≤ ‖r‖ ^ 2 - ε ^ 2 := by
  have hy : 0 < ‖y‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp at h
  refine ⟨⟪y, r⟫_𝕜 / (‖y‖ : 𝕜) ^ 2, ?_⟩
  have e : ‖r - (⟪y, r⟫_𝕜 / (‖y‖ : 𝕜) ^ 2) • y‖ ^ 2 = ‖r‖ ^ 2 - (‖⟪y, r⟫_𝕜‖ / ‖y‖) ^ 2 := by
    have h1 : ⟪r, (⟪y, r⟫_𝕜 / (‖y‖ : 𝕜) ^ 2) • y⟫_𝕜 = ((‖⟪y, r⟫_𝕜‖ ^ 2 / ‖y‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_smul_right, ← inner_conj_symm r y, div_mul_eq_mul_div, RCLike.mul_conj]
      push_cast
      rfl
    have h2 : ‖(⟪y, r⟫_𝕜 / (‖y‖ : 𝕜) ^ 2) • y‖ = ‖⟪y, r⟫_𝕜‖ / ‖y‖ := by
      simp only [norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_of_pos hy]
      field_simp
    rw [@norm_sub_sq 𝕜, h1, h2, RCLike.ofReal_re]
    ring
  rw [e]
  have := pow_le_pow_left₀ hε ((le_div_iff₀ hy).2 h.le) 2
  linarith

/-- **Greedy approximation** (Panchenko, Lemma A.1). Let `H n` be arbitrary subsets of an inner
product space. For every vector `h` and every `ε > 0` there are `n ≤ ε⁻²`, vectors `x i ∈ H i` and
coefficients `c i` for `i < n` such that the error `h - ∑ i < n, c i • x i` satisfies
`‖⟪y, error⟫‖ ≤ ε ‖y‖ ‖h‖` for all `y ∈ H n`. -/
theorem exists_sum_smul_forall_norm_inner_sub_le (H : ℕ → Set E) (h : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → E) (c : ℕ → 𝕜), n * ε ^ 2 ≤ 1 ∧ (∀ i < n, x i ∈ H i) ∧
      ∀ y ∈ H n, ‖⟪y, h - ∑ i ∈ range n, c i • x i⟫_𝕜‖ ≤ ε * ‖y‖ * ‖h‖ := by
  by_contra! hcon
  have hh : 0 < ‖h‖ := by
    rw [norm_pos_iff]
    rintro rfl
    obtain ⟨y, -, hy⟩ := hcon 0 0 0 (by simp) (by simp)
    simp at hy
  have key : ∀ n : ℕ, ∃ (x : ℕ → E) (c : ℕ → 𝕜), (∀ i < n, x i ∈ H i) ∧
      ‖h - ∑ i ∈ range n, c i • x i‖ ^ 2 ≤ (1 - n * ε ^ 2) * ‖h‖ ^ 2 := fun n => by
    induction n with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨x, c, hx, hc⟩ := ih
      have hn : n * ε ^ 2 ≤ 1 := by
        have := (sq_nonneg _).trans hc
        nlinarith [pow_pos hh 2]
      obtain ⟨y, hy, hlt⟩ := hcon n x c hn hx
      obtain ⟨d, hd⟩ := exists_norm_sub_smul_sq_le (𝕜 := 𝕜) (ε := ε * ‖h‖) (by positivity)
        ((by ring : ε * ‖h‖ * ‖y‖ = ε * ‖y‖ * ‖h‖).trans_lt hlt)
      refine ⟨Function.update x n y, Function.update c n d, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]
          exact hx i h
        · rwa [Function.update_self]
      · have hsum : ∑ i ∈ range (n + 1), Function.update c n d i • Function.update x n y i =
            ∑ i ∈ range n, c i • x i + d • y := by
          rw [sum_range_succ, Function.update_self, Function.update_self]
          refine congrArg (· + d • y) (sum_congr rfl fun i hi => ?_)
          have hi := (mem_range.1 hi).ne
          rw [Function.update_of_ne hi, Function.update_of_ne hi]
        rw [hsum, ← sub_sub]
        refine hd.trans ?_
        push_cast
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (ε ^ 2)⁻¹
  obtain ⟨x, c, -, hc⟩ := key n
  have h1 : 1 < n * ε ^ 2 := by rwa [inv_lt_iff_one_lt_mul₀ (by positivity)] at hn
  have := (sq_nonneg _).trans hc
  nlinarith [pow_pos hh 2]

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The sup-inf value of a potential from a monotone family of sum rules

Let `F` be a number such that for every slope `r` there is a point `x r` with
`F = A (x r) - r * x r + B r`. If `A` is convex and `x` is monotone, then
`F = sup_r inf_x (A x - r * x + B r)`: at the slope where `x r` passes the minimizer of
`x ↦ A x - r * x`, the point `x r` is the minimizer. No property of `B` except continuity is used,
so the potential need not be concave in `r`, and its sup-inf value need not be a saddle value.

The results below are for slopes on a finite grid and values up to an error, and `x` need not be
continuous. In the adaptive interpolation method they give the upper bound without a path with two
adaptive slopes.

## Main results

* `exists_forall_le_add_of_monotone_family`: a slope `r k` of the grid with
  `F ≤ A y - r k * y + b k + η + β` for all `y`.
* `abs_sub_iSup_iInf_le`: from the two bounds to the distance from `⨆ r, ⨅ x, Ψ r x`.
* `abs_iSup_sub_iSup_le`, `abs_iSup_iInf_sub_iSup_iInf_le`: suprema and sup-inf values are
  `1`-Lipschitz in the uniform distance.
-/

@[expose] public section

open Set

/-- **The upper bound of a monotone family of sum rules.** Let `a` be a slope of supporting lines
of `A` on a set `S` of nonnegative numbers, and let `r 0 ≤ r 1 ≤ … ≤ r m` be slopes which start
below `a` and end above `a`. If `F` equals `A (x k) - r k * x k + b k` up to `η` for nondecreasing
points `x k ∈ S`, and if `b` increases by at most `β` in a step, then for some `k` the number `F`
is at most `A y - r k * y + b k + η + β` for all `y ∈ S`. -/
theorem exists_forall_le_add_of_monotone_family {S : Set ℝ} (hS : ∀ y ∈ S, 0 ≤ y) {A a : ℝ → ℝ}
    (hA : ∀ x ∈ S, ∀ y ∈ S, A x + a x * (y - x) ≤ A y) {m : ℕ} {r x b : ℕ → ℝ} {F η β : ℝ}
    (hβ : 0 ≤ β) (hxS : ∀ k ≤ m, x k ∈ S) (hx : ∀ k < m, x k ≤ x (k + 1))
    (hr : ∀ k < m, r k ≤ r (k + 1)) (hb : ∀ k < m, b (k + 1) ≤ b k + β)
    (h0 : r 0 ≤ a (x 0)) (hm : a (x m) ≤ r m)
    (hF : ∀ k ≤ m, |F - (A (x k) - r k * x k + b k)| ≤ η) :
    ∃ k ≤ m, ∀ y ∈ S, F ≤ A y - r k * y + b k + η + β := by
  have hle (k : ℕ) (hk : k ≤ m) := (abs_le.1 (hF k hk)).2
  -- to the right of `x k` the bound follows from `r k ≤ a (x k)`, to the left from `a (x l) ≤ r l`
  have hright (k : ℕ) (hk : k ≤ m) (h : r k ≤ a (x k)) (y : ℝ) (hy : y ∈ S) (hxy : x k ≤ y) :
      F ≤ A y - r k * y + b k + η := by
    linarith [hA _ (hxS k hk) y hy, mul_le_mul_of_nonneg_right h (sub_nonneg.2 hxy), hle k hk]
  have hleft (k : ℕ) (hk : k ≤ m) (h : a (x k) ≤ r k) (y : ℝ) (hy : y ∈ S) (hxy : y ≤ x k) :
      F ≤ A y - r k * y + b k + η := by
    linarith [hA _ (hxS k hk) y hy, mul_le_mul_of_nonneg_right h (sub_nonneg.2 hxy), hle k hk]
  by_cases h : ∃ k < m, r k ≤ a (x k) ∧ a (x (k + 1)) ≤ r (k + 1)
  · obtain ⟨k, hk, h1, h2⟩ := h
    refine ⟨k, hk.le, fun y hy => ?_⟩
    rcases le_total (x k) y with hxy | hxy
    · linarith [hright k hk.le h1 y hy hxy]
    · linarith [hleft (k + 1) hk h2 y hy (hxy.trans (hx k hk)), hb k hk,
        mul_le_mul_of_nonneg_right (hr k hk) (hS y hy)]
  · push Not at h
    have hall (k : ℕ) (hk : k ≤ m) : r k ≤ a (x k) := by
      induction k with
      | zero => exact h0
      | succ k ih => exact (h k hk (ih (Nat.le_of_succ_le hk))).le
    refine ⟨m, le_rfl, fun y hy => ?_⟩
    rcases le_total (x m) y with hxy | hxy
    · linarith [hright m le_rfl (hall m le_rfl) y hy hxy]
    · linarith [hleft m le_rfl hm y hy hxy]

/-- **From two bounds to the sup-inf value.** If for every `r` some `x` has `Ψ r x ≤ F + ε`, and
for some `r` all `x` have `F ≤ Ψ r x + ε`, then `F` differs from `⨆ r, ⨅ x, Ψ r x` by at most
`ε`. -/
theorem abs_sub_iSup_iInf_le {α β : Type*} {Ψ : α → β → ℝ}
    (hΨ : ∀ r, BddBelow (range (Ψ r))) {F ε : ℝ} (hlow : ∀ r, ∃ x, Ψ r x ≤ F + ε)
    (hup : ∃ r, ∀ x, F ≤ Ψ r x + ε) : |F - ⨆ r, ⨅ x, Ψ r x| ≤ ε := by
  have h (r : α) : ⨅ x, Ψ r x ≤ F + ε := by
    obtain ⟨x, hx⟩ := hlow r
    exact (ciInf_le (hΨ r) x).trans hx
  obtain ⟨r, hr⟩ := hup
  have : Nonempty α := ⟨r⟩
  have : Nonempty β := ⟨(hlow r).choose⟩
  have h1 : F - ε ≤ ⨅ x, Ψ r x := le_ciInf fun x => by linarith [hr x]
  have h2 := le_ciSup (f := fun r => ⨅ x, Ψ r x) ⟨F + ε, forall_mem_range.2 h⟩ r
  exact abs_le.2 ⟨by linarith [ciSup_le h], by linarith [h1.trans h2]⟩

/-- Two families of reals that differ by at most `ε` have suprema that differ by at most `ε`. No
bound is assumed: the suprema of unbounded families are both `0`. -/
theorem abs_iSup_sub_iSup_le {α : Type*} [Nonempty α] {f g : α → ℝ} {ε : ℝ}
    (h : ∀ a, |f a - g a| ≤ ε) : |(⨆ a, f a) - ⨆ a, g a| ≤ ε := by
  have key {f g : α → ℝ} (h : ∀ a, |f a - g a| ≤ ε) (hf : BddAbove (range f)) :
      (⨆ a, g a) ≤ (⨆ a, f a) + ε := ciSup_le fun a => by
    linarith [le_ciSup hf a, (abs_le.1 (h a)).1]
  have h' (a : α) : |g a - f a| ≤ ε := abs_sub_comm (f a) (g a) ▸ h a
  have hbdd {f g : α → ℝ} (h : ∀ a, |f a - g a| ≤ ε) : BddAbove (range f) → BddAbove (range g) :=
    fun ⟨M, hM⟩ => ⟨M + ε, forall_mem_range.2 fun a => by
      linarith [hM (mem_range_self a), (abs_le.1 (h a)).1]⟩
  by_cases hf : BddAbove (range f)
  · exact abs_le.2 ⟨by linarith [key h hf], by linarith [key h' (hbdd h hf)]⟩
  · rw [Real.iSup_of_not_bddAbove hf, Real.iSup_of_not_bddAbove fun hg => hf (hbdd h' hg), sub_zero,
      abs_zero]
    exact (abs_nonneg _).trans (h (Classical.arbitrary α))

/-- Two functions that differ by at most `ε` have sup-inf values that differ by at most `ε`. -/
theorem abs_iSup_iInf_sub_iSup_iInf_le {α β : Type*} [Nonempty α] [Nonempty β] {Φ Ψ : α → β → ℝ}
    {ε : ℝ} (h : ∀ a b, |Φ a b - Ψ a b| ≤ ε) :
    |(⨆ a, ⨅ b, Φ a b) - ⨆ a, ⨅ b, Ψ a b| ≤ ε := by
  refine abs_iSup_sub_iSup_le fun a => ?_
  have h1 := abs_iSup_sub_iSup_le (f := fun b => -1 * Φ a b) (g := fun b => -1 * Ψ a b) (ε := ε)
    fun b => by
      rw [← mul_sub, abs_mul, abs_neg, abs_one, one_mul]
      exact h a b
  rw [← Real.mul_iInf_of_nonpos (by norm_num), ← Real.mul_iInf_of_nonpos (by norm_num),
    ← mul_sub, abs_mul] at h1
  simpa using h1

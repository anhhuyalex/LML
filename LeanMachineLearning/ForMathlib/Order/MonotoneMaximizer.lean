/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# A monotone choice of maximizers

Let `K` be a compact set of real numbers and let `Γ` be continuous on `K`. For each `v` the function
`t ↦ t v - Γ t` has a maximizer on `K`. Every choice of maximizers is nondecreasing in `v`, because
the product `t v` has increasing differences. No convexity of `Γ` is necessary.

## Main results

* `IsMaxOn.le_of_mul_sub`: maximizers for `v < w` are ordered.
* `IsCompact.exists_monotone_forall_mul_sub_le`: a nondecreasing choice of maximizers.
-/

@[expose] public section

open Set

variable {K : Set ℝ} {Γ : ℝ → ℝ} {s t v w : ℝ}

/-- If `s` maximizes `t v - Γ t` over `K`, if `t` maximizes `t w - Γ t` over `K`, and if `v < w`,
then `s ≤ t`. -/
theorem IsMaxOn.le_of_mul_sub (hs : IsMaxOn (fun t => t * v - Γ t) K s)
    (ht : IsMaxOn (fun t => t * w - Γ t) K t) (hsK : s ∈ K) (htK : t ∈ K) (h : v < w) : s ≤ t := by
  have h1 := isMaxOn_iff.1 hs t htK
  have h2 := isMaxOn_iff.1 ht s hsK
  by_contra h3
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (not_le.1 h3))]

/-- **A monotone choice of maximizers.** If `Γ` is continuous on a nonempty compact set `K`, then
there is a nondecreasing function `H` such that `H v` maximizes `t v - Γ t` over `t ∈ K`. -/
theorem IsCompact.exists_monotone_forall_mul_sub_le (hK : IsCompact K) (hne : K.Nonempty)
    (hΓ : ContinuousOn Γ K) :
    ∃ H : ℝ → ℝ, Monotone H ∧ ∀ v, H v ∈ K ∧ ∀ t ∈ K, t * v - Γ t ≤ H v * v - Γ (H v) := by
  have h (v : ℝ) : ∃ t ∈ K, IsMaxOn (fun t => t * v - Γ t) K t :=
    hK.exists_isMaxOn hne (by fun_prop)
  choose H hH hmax using h
  refine ⟨H, fun v w hvw => ?_, fun v => ⟨hH v, isMaxOn_iff.1 (hmax v)⟩⟩
  rcases hvw.eq_or_lt with rfl | hvw
  · exact le_rfl
  · exact (hmax v).le_of_mul_sub (hmax w) (hH v) (hH w) hvw

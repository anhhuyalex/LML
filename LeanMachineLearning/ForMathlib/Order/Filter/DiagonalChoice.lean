/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find

/-!
# A diagonal choice

Let `P 0, P 1, …` be properties of points `x` in sets `A n`. If, for every `K`, all large `n` have a
point in `A n` with the first `K` properties, then one sequence of points `x n` has, for every `k`,
the property `P k` for all large `n` (`Filter.exists_forall_eventually_atTop`).
-/

public section

namespace Filter

/-- **Diagonal choice.** If for every `K` and all large `n` there is a point `x ∈ A n` with the
properties `P k` for all `k < K`, then there are points `x n ∈ A n` such that, for every `k`, the
point `x n` has the property `P k` for all large `n`. -/
theorem exists_forall_eventually_atTop {A : ℕ → Type*} [∀ n, Nonempty (A n)]
    {P : ℕ → ∀ n, A n → Prop} (h : ∀ K, ∀ᶠ n in atTop, ∃ x, ∀ k < K, P k n x) :
    ∃ x : ∀ n, A n, ∀ k, ∀ᶠ n in atTop, P k n (x n) := by
  classical
  have h0 : ∀ n, ∃ x, ∀ k < Nat.findGreatest (fun K => ∃ x, ∀ k < K, P k n x) n, P k n x :=
    fun n => Nat.findGreatest_spec (P := fun K => ∃ x, ∀ k < K, P k n x) (Nat.zero_le n)
      ⟨Classical.arbitrary _, by simp⟩
  choose x hx using h0
  refine ⟨x, fun k => ?_⟩
  filter_upwards [h (k + 1), eventually_ge_atTop (k + 1)] with n h1 h2
  exact hx n k (Nat.le_findGreatest h2 h1)

end Filter

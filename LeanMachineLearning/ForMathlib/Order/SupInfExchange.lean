/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Two orders of a supremum and an infimum

Let `K a b` be a function of two variables. This file compares `sup_a inf_b K a b` with
`sup_b inf_a K a b`. In both expressions the supremum is outside, and the variables change their
roles. So this is not a minimax theorem, and no saddle point is needed. The two values agree if
every `a` minimizes `K · b` for some `b`, and every `b` minimizes `K a ·` for some `a`.

The main example is `K r q = F r + G q - r q`. Then the first condition says that `F` has a
supporting line with the slope `q` at the point `r`, and the second condition is the same for `G`.
Formulas of this kind give the free entropy of inference problems.

## Main results

* `ciSup_ciInf_eq_ciSup_ciInf_of_forall_exists`: the two orders agree.
* `ciSup_ciInf_eq_ciSup_apply`: the value is the supremum of `K a (f a)`, where `a` minimizes
  `K · (f a)`.
* `EReal.coe_ciSup_ciInf_eq_iSup_iInf_of_forall_exists`: the same for a real function, with the
  second value in the extended real numbers. There some of the infima may be `-∞`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Lemma 21 and Corollary 8, for two convex, nondecreasing Lipschitz functions.
-/

public section

open Set

/-- **Two orders of a supremum and an infimum.** Suppose that every `a` minimizes `K · b` for some
`b`, and that every `b` minimizes `K a ·` for some `a`. If all rows and columns of `K` are bounded
below, then `⨆ a, ⨅ b, K a b = ⨆ b, ⨅ a, K a b`. -/
theorem ciSup_ciInf_eq_ciSup_ciInf_of_forall_exists {α β L : Type*}
    [ConditionallyCompleteLinearOrder L] {K : α → β → L} (h₁ : ∀ a, BddBelow (range (K a)))
    (h₂ : ∀ b, BddBelow (range fun a => K a b)) (hα : ∀ a, ∃ b, ∀ a', K a b ≤ K a' b)
    (hβ : ∀ b, ∃ a, ∀ b', K a b ≤ K a b') : ⨆ a, ⨅ b, K a b = ⨆ b, ⨅ a, K a b := by
  refine csSup_eq_csSup_of_forall_exists_le (forall_mem_range.2 fun a => ?_)
    (forall_mem_range.2 fun b => ?_)
  · obtain ⟨b, hb⟩ := hα a
    have : Nonempty α := ⟨a⟩
    exact ⟨_, mem_range_self b, (ciInf_le (h₁ a) b).trans (le_ciInf hb)⟩
  · obtain ⟨a, ha⟩ := hβ b
    have : Nonempty β := ⟨b⟩
    exact ⟨_, mem_range_self a, (ciInf_le (h₂ b) a).trans (le_ciInf ha)⟩

/-- **A supremum of infima is a supremum along the responses.** Let `f a` be such that `a` minimizes
`K · (f a)`, and let `g b` be such that `b` minimizes `K (g b) ·`. If the rows of `K` are bounded
below, then `⨆ a, ⨅ b, K a b = ⨆ a, K a (f a)`. The point `f a` need not minimize `K a ·`. -/
theorem ciSup_ciInf_eq_ciSup_apply {α β L : Type*} [ConditionallyCompleteLinearOrder L]
    {K : α → β → L} {f : α → β} {g : β → α} (h₁ : ∀ a, BddBelow (range (K a)))
    (hf : ∀ a a', K a (f a) ≤ K a' (f a)) (hg : ∀ b b', K (g b) b ≤ K (g b) b') :
    ⨆ a, ⨅ b, K a b = ⨆ a, K a (f a) := by
  refine csSup_eq_csSup_of_forall_exists_le (forall_mem_range.2 fun a => ?_)
    (forall_mem_range.2 fun a => ?_)
  · exact ⟨_, mem_range_self a, ciInf_le (h₁ a) _⟩
  · have : Nonempty β := ⟨f a⟩
    exact ⟨_, mem_range_self (g (f a)), (hf a _).trans (le_ciInf (hg _))⟩

/-- **Two orders of a supremum and an infimum of a real function.** Suppose that every `a` minimizes
`K · b` for some `b`, and that every `b` minimizes `K a ·` for some `a`. Let the rows of `K` be
bounded below, and let one row be bounded above. Then `⨆ a, ⨅ b, K a b` is finite, and it is equal
to `⨆ b, ⨅ a, K a b` in the extended real numbers. The columns need not be bounded below. -/
theorem EReal.coe_ciSup_ciInf_eq_iSup_iInf_of_forall_exists {α β : Type*} {K : α → β → ℝ}
    (h₁ : ∀ a, BddBelow (range (K a))) {a₀ : α} (h₀ : BddAbove (range (K a₀)))
    (hα : ∀ a, ∃ b, ∀ a', K a b ≤ K a' b) (hβ : ∀ b, ∃ a, ∀ b', K a b ≤ K a b') :
    ((⨆ a, ⨅ b, K a b : ℝ) : EReal) = ⨆ b, ⨅ a, (K a b : EReal) := by
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨(hα a₀).choose⟩
  have hm : Monotone ((↑) : ℝ → EReal) := EReal.coe_strictMono.monotone
  obtain ⟨M, hM⟩ := h₀
  have hb : BddAbove (range fun a => ⨅ b, K a b) := by
    refine ⟨M, forall_mem_range.2 fun a => ?_⟩
    obtain ⟨b, hb⟩ := hα a
    exact (ciInf_le (h₁ a) b).trans ((hb a₀).trans (hM (mem_range_self b)))
  rw [hm.map_ciSup_of_continuousAt continuous_coe_real_ereal.continuousAt hb]
  simp only [fun a => hm.map_ciInf_of_continuousAt continuous_coe_real_ereal.continuousAt (h₁ a)]
  exact ciSup_ciInf_eq_ciSup_ciInf_of_forall_exists (fun _ => OrderBot.bddBelow _)
    (fun _ => OrderBot.bddBelow _) (fun a => by simpa only [EReal.coe_le_coe_iff] using hα a)
    fun b => by simpa only [EReal.coe_le_coe_iff] using hβ b

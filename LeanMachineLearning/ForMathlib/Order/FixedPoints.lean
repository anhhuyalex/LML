/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Set

/-!
# Fixed points of maps that are monotone on an interval

* `MonotoneOn.exists_mem_Icc_isFixedPt`: a map that is monotone on `[a, b]`, with `a ≤ f a` and
  `f b ≤ b`, has a fixed point in `[a, b]`. This is Tarski's argument in a conditionally complete
  lattice: the supremum of `{x ∈ [a, b] | x ≤ f x}` is fixed. Unlike Mathlib's
  `exists_mem_Icc_isFixedPt`, no continuity and no linear order are needed, so it applies to
  families of real numbers ordered pointwise.
-/

@[expose] public section

open Function Set

/-- **Tarski's fixed point theorem on an interval.** A map that is monotone on `[a, b]` of a
conditionally complete lattice, with `a ≤ f a` and `f b ≤ b`, fixes the supremum of the points
`x ∈ [a, b]` with `x ≤ f x`. -/
theorem MonotoneOn.exists_mem_Icc_isFixedPt {α : Type*} [ConditionallyCompleteLattice α]
    {f : α → α} {a b : α} (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) (ha : a ≤ f a)
    (hb : f b ≤ b) : ∃ c ∈ Icc a b, IsFixedPt f c := by
  set S := {x ∈ Icc a b | x ≤ f x}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hc : sSup S ∈ Icc a b := ⟨le_csSup hbdd haS, csSup_le ⟨a, haS⟩ fun x hx => hx.1.2⟩
  have hfc : f (sSup S) ∈ Icc a b :=
    ⟨ha.trans (hf ⟨le_rfl, hab⟩ hc hc.1), (hf hc ⟨hab, le_rfl⟩ hc.2).trans hb⟩
  have hle : sSup S ≤ f (sSup S) :=
    csSup_le ⟨a, haS⟩ fun x hx => hx.2.trans (hf hx.1 hc (le_csSup hbdd hx))
  exact ⟨sSup S, hc, le_antisymm (le_csSup hbdd ⟨hfc, hf hc hfc hle⟩) hle⟩

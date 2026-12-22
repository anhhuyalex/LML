/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.ContinuousOn

/-!
# Iterates of a map that is monotone on an interval

* `MonotoneOn.exists_tendsto_iterate_of_le_apply`: if `f` is monotone and continuous on `[a, b]`,
  maps `[a, b]` into itself, and `x ≤ f x`, then `f^[t] x` increases to the *least* fixed point of
  `f` in `[x, b]`.
* `MonotoneOn.exists_tendsto_iterate_of_apply_le`: the mirror statement: if `f x ≤ x`, the iterates
  decrease to the greatest fixed point in `[a, x]`.

These are the two halves of the "state evolution" argument of Krzakala--Zdeborová, Sections 2.3
and 9.3: iterating a monotone map from either side of a fixed point converges monotonically.

## Main results

* `MonotoneOn.exists_tendsto_iterate_of_le_apply`
* `MonotoneOn.exists_tendsto_iterate_of_apply_le`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Exercise 2.3 and Section 9.3.
-/

@[expose] public section

open Function Set Filter Topology

namespace MonotoneOn

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  {f : α → α} {a b x : α}

/-- **Increasing iterates of a monotone map converge to its least fixed point above the start.** -/
theorem exists_tendsto_iterate_of_le_apply (hf : MonotoneOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx : x ∈ Icc a b)
    (hfx : x ≤ f x) :
    ∃ L ∈ Icc x b, IsFixedPt f L ∧ (∀ p ∈ Icc x b, IsFixedPt f p → L ≤ p) ∧
      Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 L) := by
  have hmem : ∀ t : ℕ, f^[t] x ∈ Icc a b := fun t => by
    induction t with
    | zero => exact hx
    | succ t ih => simpa only [iterate_succ_apply'] using hmaps ih
  have hmono : Monotone fun t : ℕ => f^[t] x := by
    refine monotone_nat_of_le_succ fun t => ?_
    induction t with
    | zero => simpa using hfx
    | succ t ih =>
      simp only [iterate_succ_apply'] at ih ⊢
      exact hf (hmem t) (hmem (t + 1)) ih
  have hbdd : BddAbove (range fun t : ℕ => f^[t] x) := ⟨b, by
    rintro _ ⟨t, rfl⟩
    exact (hmem t).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hLmem : (⨆ t : ℕ, f^[t] x) ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hfix : IsFixedPt f (⨆ t : ℕ, f^[t] x) := by
    have h1 : Tendsto (fun t : ℕ => f (f^[t] x)) atTop (𝓝 (f (⨆ t : ℕ, f^[t] x))) :=
      (hc _ hLmem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hmem⟩)
    have h2 : Tendsto (fun t : ℕ => f (f^[t] x)) atTop (𝓝 (⨆ t : ℕ, f^[t] x)) := by
      simpa only [← iterate_succ_apply', Function.comp_def] using
        (tendsto_add_atTop_iff_nat 1).2 hlim
    exact tendsto_nhds_unique h1 h2
  refine ⟨_, ⟨le_ciSup hbdd 0, hLmem.2⟩, hfix, fun p hp hpfix => ?_, hlim⟩
  refine le_of_tendsto' hlim fun t => ?_
  induction t with
  | zero => exact hp.1
  | succ t ih =>
    rw [iterate_succ_apply', ← hpfix.eq]
    exact hf (hmem t) ⟨hx.1.trans hp.1, hp.2⟩ ih

/-- **Decreasing iterates of a monotone map converge to its greatest fixed point below the
start.** -/
theorem exists_tendsto_iterate_of_apply_le (hf : MonotoneOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx : x ∈ Icc a b)
    (hfx : f x ≤ x) :
    ∃ L ∈ Icc a x, IsFixedPt f L ∧ (∀ p ∈ Icc a x, IsFixedPt f p → p ≤ L) ∧
      Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 L) :=
  by
  have hmem : ∀ y : αᵒᵈ, y ∈ Icc (OrderDual.toDual b) (OrderDual.toDual a) ↔
      OrderDual.ofDual y ∈ Icc a b := fun y => and_comm
  obtain ⟨L, hL, hfix, hleast, hlim⟩ := exists_tendsto_iterate_of_le_apply
    (α := αᵒᵈ) (f := fun y => OrderDual.toDual (f (OrderDual.ofDual y)))
    (a := OrderDual.toDual b) (b := OrderDual.toDual a) (x := OrderDual.toDual x)
    (fun y hy z hz hyz => hf ((hmem z).1 hz) ((hmem y).1 hy) hyz)
    (fun y hy => (hc _ ((hmem y).1 hy)).comp
      (continuousWithinAt_id) (fun z hz => (hmem z).1 hz))
    (fun y hy => (hmem _).2 (hmaps ((hmem y).1 hy))) ((hmem _).2 hx) hfx
  refine ⟨OrderDual.ofDual L, ⟨hL.2, hL.1⟩, hfix, fun p hp hpfix => ?_, ?_⟩
  · exact hleast (OrderDual.toDual p) ⟨hp.2, hp.1⟩ hpfix
  · have hit : ∀ t : ℕ, (fun y : αᵒᵈ => OrderDual.toDual (f (OrderDual.ofDual y)))^[t]
        (OrderDual.toDual x) = OrderDual.toDual (f^[t] x) := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
    simp only [hit] at hlim
    exact hlim

end MonotoneOn

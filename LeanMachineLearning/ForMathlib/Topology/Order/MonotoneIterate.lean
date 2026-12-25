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
and 9.3: iterating a monotone map from either side of a fixed point converges monotonically. The
space is a conditionally complete lattice in which bounded monotone sequences converge, for example
`ℝ` or `Fin n → ℝ` with the coordinatewise order.

## Main results

* `MonotoneOn.exists_tendsto_iterate_of_le_apply`
* `MonotoneOn.exists_tendsto_iterate_of_apply_le`
* `MonotoneOn.tendsto_iterate_of_unique_fixedPoint`: convergence to a unique fixed point.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Exercise 2.3 and Section 9.3.
-/

@[expose] public section

open Function Set Filter Topology

namespace MonotoneOn

variable {α : Type*} [ConditionallyCompleteLattice α] [TopologicalSpace α]
  [OrderClosedTopology α] {f : α → α} {a b x : α}

/-- **Increasing iterates of a monotone map converge to its least fixed point above the start.** -/
theorem exists_tendsto_iterate_of_le_apply [SupConvergenceClass α] (hf : MonotoneOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx : x ∈ Icc a b)
    (hfx : x ≤ f x) :
    ∃ L ∈ Icc x b, IsFixedPt f L ∧ (∀ p ∈ Icc x b, IsFixedPt f p → L ≤ p) ∧
      Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 L) := by
  have hmem (t : ℕ) : f^[t] x ∈ Icc a b := hmaps.iterate t hx
  have hmono : Monotone fun t : ℕ => f^[t] x := by
    refine monotone_nat_of_le_succ fun t => ?_
    induction t with
    | zero => simpa using hfx
    | succ t ih =>
      simp only [iterate_succ_apply'] at ih ⊢
      exact hf (hmem t) (hmem (t + 1)) ih
  have hbdd : BddAbove (range fun t : ℕ => f^[t] x) := ⟨b, forall_mem_range.2 fun t => (hmem t).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hLmem := isClosed_Icc.mem_of_tendsto hlim (.of_forall hmem)
  have hfix : IsFixedPt f (⨆ t : ℕ, f^[t] x) := by
    refine tendsto_nhds_unique ((hc _ hLmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hmem⟩)) ?_
    simpa only [← iterate_succ_apply', comp_def] using (tendsto_add_atTop_iff_nat 1).2 hlim
  refine ⟨_, ⟨le_ciSup hbdd 0, hLmem.2⟩, hfix, fun p hp hpfix => le_of_tendsto' hlim fun t => ?_,
    hlim⟩
  induction t with
  | zero => exact hp.1
  | succ t ih =>
    rw [iterate_succ_apply', ← hpfix.eq]
    exact hf (hmem t) ⟨hx.1.trans hp.1, hp.2⟩ ih

/-- **Decreasing iterates of a monotone map converge to its greatest fixed point below the
start.** -/
theorem exists_tendsto_iterate_of_apply_le [InfConvergenceClass α] (hf : MonotoneOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx : x ∈ Icc a b)
    (hfx : f x ≤ x) :
    ∃ L ∈ Icc a x, IsFixedPt f L ∧ (∀ p ∈ Icc a x, IsFixedPt f p → p ≤ L) ∧
      Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 L) := by
  have hI : (Icc (OrderDual.toDual b) (OrderDual.toDual a) : Set αᵒᵈ) = Icc a b :=
    Set.ext fun _ => and_comm
  obtain ⟨L, hL, hfix, hleast, hlim⟩ := exists_tendsto_iterate_of_le_apply (α := αᵒᵈ) (f := f)
    (a := OrderDual.toDual b) (b := OrderDual.toDual a) (x := OrderDual.toDual x)
    (by rw [hI]; exact hf.dual) (by rw [hI]; exact hc) (by rw [hI]; exact hmaps)
    (by rw [hI]; exact hx) hfx
  exact ⟨L, ⟨hL.2, hL.1⟩, hfix, fun p hp hpfix => hleast p ⟨hp.2, hp.1⟩ hpfix, hlim⟩

/-- **Iterates of a monotone map converge to the unique fixed point**, provided the first step
points towards it. -/
theorem tendsto_iterate_of_unique_fixedPoint {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {f : α → α} {p x : α}
    (hf : MonotoneOn f (uIcc x p)) (hc : ContinuousOn f (uIcc x p)) (hp : IsFixedPt f p)
    (huniq : ∀ y ∈ uIcc x p, IsFixedPt f y → y = p) (hle : x ≤ p → x ≤ f x)
    (hge : p ≤ x → f x ≤ x) : Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 p) := by
  rcases le_total x p with h | h
  · rw [uIcc_of_le h] at hf hc huniq
    have hmaps : MapsTo f (Icc x p) (Icc x p) := fun y hy =>
      ⟨(hle h).trans (hf (left_mem_Icc.2 h) hy hy.1),
        (hf hy (right_mem_Icc.2 h) hy.2).trans_eq hp.eq⟩
    obtain ⟨L, hL, hfix, -, hlim⟩ :=
      exists_tendsto_iterate_of_le_apply hf hc hmaps (left_mem_Icc.2 h) (hle h)
    rwa [huniq L hL hfix] at hlim
  · rw [uIcc_of_ge h] at hf hc huniq
    have hmaps : MapsTo f (Icc p x) (Icc p x) := fun y hy =>
      ⟨hp.eq.symm.trans_le (hf (left_mem_Icc.2 h) hy hy.1),
        (hf hy (right_mem_Icc.2 h) hy.2).trans (hge h)⟩
    obtain ⟨L, hL, hfix, -, hlim⟩ :=
      exists_tendsto_iterate_of_apply_le hf hc hmaps (right_mem_Icc.2 h) (hge h)
    rwa [huniq L hL hfix] at hlim

end MonotoneOn

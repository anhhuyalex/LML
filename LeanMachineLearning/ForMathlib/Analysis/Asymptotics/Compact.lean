/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic bounds on compact sets

A bound `f = O(g)` near every point of a compact set holds on the whole set with one constant. For
continuous functions only the zeros of `g` have to be checked.

## Main results

* `Asymptotics.isBigO_principal_of_forall_nhdsWithin`: the local-to-global principle.
* `ContinuousOn.isBigO_principal_of_forall_eq_zero`: the version for continuous functions. For
  example, a continuous function on a compact interval with a single zero `a` and a nonzero
  derivative at `a` is bounded below by a multiple of `|x - a|`.
-/

public section

open Filter Topology Asymptotics

variable {X E F : Type*} [TopologicalSpace X] {s : Set X}

/-- **Local bounds on a compact set are global.** If `f = O(g)` near every point of a compact set
`s`, then `‖f x‖ ≤ c ‖g x‖` on `s` with a single constant `c`. -/
theorem Asymptotics.isBigO_principal_of_forall_nhdsWithin [Norm E] [SeminormedAddCommGroup F]
    {f : X → E} {g : X → F} (hs : IsCompact s) (h : ∀ x ∈ s, f =O[𝓝[s] x] g) : f =O[𝓟 s] g := by
  refine hs.induction_on (p := fun t => f =O[𝓟 t] g) (by simp) (fun t u htu hu => ?_)
    (fun t u ht hu => ?_) fun x hx => ?_
  · exact hu.mono (principal_mono.2 htu)
  · rw [← sup_principal]
    exact ht.sup hu
  · obtain ⟨c, hc⟩ := (h x hx).bound
    exact ⟨_, hc, .of_bound c (mem_principal_self _)⟩

/-- **A continuous function on a compact set is controlled by its behaviour at the zeros.** Let `f`
and `g` be continuous on a compact set `s`. If `f = O(g)` near every zero of `g` in `s`, then
`‖f x‖ ≤ c ‖g x‖` on `s` with a single constant `c`. -/
theorem ContinuousOn.isBigO_principal_of_forall_eq_zero [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] {f : X → E} {g : X → F} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hs : IsCompact s) (h : ∀ x ∈ s, g x = 0 → f =O[𝓝[s] x] g) : f =O[𝓟 s] g := by
  refine isBigO_principal_of_forall_nhdsWithin hs fun x hx => ?_
  by_cases h0 : g x = 0
  · exact h x hx h0
  · have h1 : ∀ᶠ y in 𝓝[s] x, ‖g x‖ / 2 ≤ ‖g y‖ :=
      (hg x hx).norm.eventually_const_le (half_lt_self (norm_pos_iff.2 h0))
    exact ((hf x hx).isBigO_one ℝ).trans ((isBigO_const_left_iff_pos_le_norm one_ne_zero).2
      ⟨_, half_pos (norm_pos_iff.2 h0), h1⟩)

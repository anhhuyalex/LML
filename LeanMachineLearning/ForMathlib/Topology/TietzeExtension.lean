/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.TietzeExtension

/-!
# Tietze extension of a function that is bounded and continuous on a closed set

Mathlib states the extension theorem for functions defined on the subtype of a closed set. The
version here is for a function on the whole space that is continuous only on the set.

## Main declarations

* `ContinuousOn.exists_boundedContinuousFunction_eqOn`.
-/

@[expose] public section

open Set
open scoped BoundedContinuousFunction

/-- A real function that is bounded and continuous on a closed set agrees on this set with a
bounded continuous function (Tietze). -/
theorem ContinuousOn.exists_boundedContinuousFunction_eqOn {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {s : Set X} (hs : IsClosed s) {f : X → ℝ} (hf : ContinuousOn f s) {M : ℝ}
    (hM : ∀ x ∈ s, |f x| ≤ M) : ∃ g : X →ᵇ ℝ, EqOn g f s := by
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hf.domRestrict M
      fun x => hM x x.2) hs
  exact ⟨g, fun x hx => congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩⟩

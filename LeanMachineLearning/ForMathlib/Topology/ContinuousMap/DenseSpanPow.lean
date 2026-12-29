/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Powers of an injective function have a dense span

Let `f` be an injective continuous real function on a compact space `X`. By the theorem of Stone and
Weierstrass, the functions `1, f, f ^ 2, …` have a dense span in `C(X, ℝ)`. For the identity on
`[a, b]` this is the theorem of Weierstrass. For `f = exp` it gives the functions `exp (n x)`.

## Main results

* `ContinuousMap.dense_span_range_pow_of_injective`
-/

public section

open Set

/-- **The powers of an injective continuous function on a compact space have a dense span.** -/
theorem ContinuousMap.dense_span_range_pow_of_injective {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : C(X, ℝ)} (hf : Function.Injective f) :
    Dense (Submodule.span ℝ (range fun n : ℕ => f ^ n) : Set C(X, ℝ)) := by
  have h1 : (Algebra.adjoin ℝ {f}).SeparatesPoints := fun x y hxy =>
    ⟨f, ⟨f, Algebra.self_mem_adjoin_singleton ℝ f, rfl⟩, hf.ne hxy⟩
  have h2 := Subalgebra.dense_iff_topologicalClosure_eq_top.2
    (subalgebra_topologicalClosure_eq_top_of_separatesPoints _ h1)
  rwa [← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure,
    Submonoid.coe_powers] at h2

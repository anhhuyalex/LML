/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concavity of a nonpositive quadratic form

For a bilinear map `B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜` over a linearly ordered field `𝕜` with `B v v ≤ 0` for
every `v`, the function `z ↦ B z z` is concave on the whole space. The identity behind it is
`B (a x + b y) (a x + b y) - a B x x - b B y y = - a b B (x - y) (x - y)` for `a + b = 1`, which
needs no symmetry of `B` and holds over any commutative ring.

In Talagrand's Section 4.5 (proof of Proposition 4.5.6) this gives the concavity of
`λ U_{1,2} - κ / 2 (‖z¹‖² + ‖z²‖²)` for `λ ≤ κ`.
-/

@[expose] public section

namespace LinearMap

variable {E : Type*} [AddCommGroup E]

/-- The quadratic identity `B (a x + b y) (a x + b y) = a B x x + b B y y - a b B (x - y) (x - y)`
for `a + b = 1`, for a bilinear form over any commutative ring. -/
theorem apply_add_smul_self_eq {R : Type*} [CommRing R] [Module R E] (B : E →ₗ[R] E →ₗ[R] R)
    (x y : E) {a b : R} (hab : a + b = 1) :
    B (a • x + b • y) (a • x + b • y) = a * B x x + b * B y y - a * b * B (x - y) (x - y) := by
  obtain rfl : b = 1 - a := by rw [← hab]; ring
  simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  ring

/-- **A nonpositive quadratic form is concave:** if `B v v ≤ 0` for every `v`, then
`z ↦ B z z` is concave on the whole space. Valid over any linearly ordered field `𝕜`. -/
theorem concaveOn_apply_self_of_nonpos {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (hB : ∀ v, B v v ≤ 0) :
    ConcaveOn 𝕜 Set.univ fun z => B z z := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [apply_add_smul_self_eq B x y hab]
  nlinarith [hB (x - y), mul_nonneg ha hb]

end LinearMap

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The real inner product of a Euclidean space as a dot product

* `EuclideanSpace.real_inner_eq_dotProduct`: `⟪u, v⟫ = u ⬝ᵥ v` in `EuclideanSpace ℝ ι`. Mathlib has
  `EuclideanSpace.inner_eq_star_dotProduct` for all `RCLike` fields, with the factors in the other
  order.
-/

public section

open scoped RealInnerProductSpace

/-- The real inner product on `EuclideanSpace ℝ ι` is the dot product of the underlying functions.
Not a simp lemma: it would rewrite every real inner product on `EuclideanSpace`. -/
theorem EuclideanSpace.real_inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

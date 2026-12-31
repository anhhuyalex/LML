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
* `EuclideanSpace.real_inner_eq_sum`: the same as a sum over the coordinates.
* `EuclideanSpace.real_inner_eq_sum_castSucc_add`: the last of `n + 1` coordinates is separate.
-/

public section

open scoped RealInnerProductSpace

/-- The real inner product on `EuclideanSpace ℝ ι` is the dot product of the underlying functions.
Not a simp lemma: it would rewrite every real inner product on `EuclideanSpace`. -/
theorem EuclideanSpace.real_inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The real inner product on `EuclideanSpace ℝ ι` is the sum of the products of the coordinates. -/
theorem EuclideanSpace.real_inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = ∑ i, u i * v i :=
  EuclideanSpace.real_inner_eq_dotProduct u v

/-- The real inner product of vectors with `n + 1` coordinates, with the last coordinate
separate. -/
theorem EuclideanSpace.real_inner_eq_sum_castSucc_add {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪u, v⟫ = (∑ i : Fin n, u i.castSucc * v i.castSucc) + u (Fin.last n) * v (Fin.last n) := by
  rw [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_castSucc]

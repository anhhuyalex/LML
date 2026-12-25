/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Linear maps on doubly indexed families

## Main results

* `LinearMap.apply_eq_sum_sum_single`: a linear map on `A → B → R` is determined by its values on
  the families with a single entry `1`.
-/

public section

namespace LinearMap

variable {R M A B G : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [FunLike G (A → B → R) M] [LinearMapClass G R (A → B → R) M]

/-- A linear map on `A → B → R` expanded in the entries of its argument. -/
theorem apply_eq_sum_sum_single (L : G) (u : A → B → R) :
    L u = ∑ a, ∑ b, u a b • L (Pi.single a (Pi.single b 1)) := by
  have hu : u = ∑ a, ∑ b, u a b • Pi.single a (Pi.single b (1 : R)) := by
    ext a b
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [hu]
  simp [map_sum]

end LinearMap

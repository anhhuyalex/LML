/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators

/-!
# Products and sums of a `dite` supported on a subtype

* `Fintype.prod_dite_eq_prod_subtype`, `Fintype.sum_dite_eq_sum_subtype`: a product (sum) over a
  finite type of `if h : P a then g ⟨a, h⟩ else 1` (`else 0`) is the product (sum) of `g` over the
  subtype `{a // P a}`. This is how a function on a subtype is extended by zero.
-/

@[expose] public section

namespace Fintype

/-- A product over a finite type of a `dite` equal to `1` outside a subtype is the product over
the subtype. -/
@[to_additive /-- A sum over a finite type of a `dite` that vanishes outside a subtype is the sum
over the subtype. -/]
theorem prod_dite_eq_prod_subtype {α M : Type*} [Fintype α] [CommMonoid M] (P : α → Prop)
    [DecidablePred P] (g : {a // P a} → M) :
    ∏ a : α, (if h : P a then g ⟨a, h⟩ else 1) = ∏ q : {a // P a}, g q := by
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  have h2 : ∏ x : {x // ¬P x}, (if h : P x.1 then g ⟨x.1, h⟩ else 1) = 1 :=
    Finset.prod_eq_one fun x _ => by simp [x.2]
  rw [h2, mul_one]
  exact Finset.prod_congr rfl fun x _ => by simp [x.2]

end Fintype

/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Products of chains of rectangular matrices

A chain of matrices of varying widths `n 0, n 1, …` is described by its partial products
`P 0 = 1`, `P (l + 1) = P l * (l-th factor)`.

## Main results

* `Matrix.mul_eq_mul_of_chain`: in a chain whose factors are `D l * M l * T l`, the left factors
  `D` can be moved onto the right of the previous layer: the chain is the chain with factors
  `M l * (T l * D (l + 1))`, multiplied by `D 0` on the left and by the inverse of the last `D` on
  the right.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [Semiring R] {n : ℕ → Type*} [∀ l, Fintype (n l)] [DecidableEq (n 0)]

/-- **Regrouping a chain of products.** If `P` is the chain with factors `D l * M l * T l` and `Q`
the chain with factors `M l * (T l * D (l + 1))`, then `P l * D l = D 0 * Q l`. -/
theorem mul_eq_mul_of_chain (D : ∀ l, Matrix (n l) (n l) R)
    (M : ∀ l, Matrix (n l) (n (l + 1)) R) (T : ∀ l, Matrix (n (l + 1)) (n (l + 1)) R)
    {P Q : ∀ l, Matrix (n 0) (n l) R} (hP0 : P 0 = 1) (hQ0 : Q 0 = 1)
    (hP : ∀ l, P (l + 1) = P l * (D l * M l * T l))
    (hQ : ∀ l, Q (l + 1) = Q l * (M l * (T l * D (l + 1)))) (l : ℕ) :
    P l * D l = D 0 * Q l := by
  induction l with
  | zero => rw [hP0, hQ0, Matrix.one_mul, Matrix.mul_one]
  | succ l ih =>
    calc P (l + 1) * D (l + 1) = P l * D l * (M l * (T l * D (l + 1))) := by
          simp only [hP, Matrix.mul_assoc]
      _ = D 0 * Q (l + 1) := by rw [ih, hQ, Matrix.mul_assoc]

end Matrix

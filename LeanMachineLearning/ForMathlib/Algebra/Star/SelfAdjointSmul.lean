/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# Multiples of self-adjoint elements

A multiple `c • x` of a self-adjoint element `x ≠ 0` by a scalar that is not self-adjoint is not
self-adjoint. So the product `W * H` of a unitary matrix `W` and a Hermitian matrix `H` need not be
Hermitian: an example is `W = i`. The Gaussian unitary ensemble is invariant under the conjugations
`W * H * W⁻¹`, but not under the multiplications `W * H`.

## Main results

* `IsSelfAdjoint.eq_zero_of_isSelfAdjoint_smul`.
-/

public section

/-- If `x` and `c • x` are self-adjoint and `c` is not, then `x = 0`. -/
theorem IsSelfAdjoint.eq_zero_of_isSelfAdjoint_smul {R M : Type*} [Ring R] [IsDomain R] [Star R]
    [AddCommGroup M] [StarAddMonoid M] [Module R M] [StarModule R M] [Module.IsTorsionFree R M]
    {c : R} {x : M} (hx : IsSelfAdjoint x) (hc : ¬IsSelfAdjoint c) (h : IsSelfAdjoint (c • x)) :
    x = 0 := by
  have h1 : star c • x = c • x := by
    rw [← h.star_eq, star_smul, hx.star_eq]
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  exact h1.resolve_left (sub_ne_zero.2 hc)

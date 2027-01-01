/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Paths of diagonal matrices

The entries of a differentiable path of diagonal matrices are differentiable, and a double sum whose
coefficients are the entries of a product of two diagonal matrices is a sum over the diagonal. With
these facts a derivative along a general path of matrices, for example in Price's theorem,
specializes to independent coordinates.

## Main results

* `Matrix.sum_sum_diagonal_mul_diagonal_mul`
* `Matrix.eventually_hasDerivAt_diagonal_apply`

## References

Standard facts.
-/

public section

open Filter
open scoped Topology

namespace Matrix

variable {ι : Type*} [DecidableEq ι]

/-- A double sum whose coefficients are the entries of the product of two diagonal matrices. -/
theorem sum_sum_diagonal_mul_diagonal_mul [Fintype ι] {R : Type*}
    [NonUnitalNonAssocSemiring R] (a b : ι → R) (F : ι → ι → R) :
    ∑ l, ∑ k, (∑ i, diagonal a l i * diagonal b k i) * F l k = ∑ l, a l * b l * F l l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l (fun k _ hk => ?_) (by simp)]
  · simp [diagonal_apply]
  · simp [diagonal_apply, hk.symm]

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The entries of a differentiable path of diagonal matrices. -/
theorem eventually_hasDerivAt_diagonal_apply [Finite ι] {a a' : ι → 𝕜 → E} {t : 𝕜}
    (ha : ∀ i, ∀ᶠ s in 𝓝 t, HasDerivAt (a i) (a' i s) s) :
    ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => diagonal (fun i => a i s) l i)
      (diagonal (fun i => a' i s) l i) s := by
  filter_upwards [eventually_all.2 ha] with s hs l i
  rcases eq_or_ne l i with rfl | hli
  · simpa using hs l
  · simpa [hli] using hasDerivAt_const s (0 : E)

/-- The entries of a path of diagonal matrices that is continuous at a point. -/
theorem continuousAt_diagonal_apply {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Zero M] {a : ι → X → M} {t : X} (ha : ∀ i, ContinuousAt (a i) t) (l i : ι) :
    ContinuousAt (fun s => diagonal (fun i => a i s) l i) t := by
  rcases eq_or_ne l i with rfl | hli
  · simpa using ha l
  · simpa [hli] using continuousAt_const

end Matrix

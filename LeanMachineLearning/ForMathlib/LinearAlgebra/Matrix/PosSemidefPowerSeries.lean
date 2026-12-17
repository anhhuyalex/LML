/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# Power series of positive semidefinite matrices, entry by entry

By the theorem of Schur the entrywise product of two positive semidefinite matrices is positive
semidefinite. Hence `x ↦ ∑ p, a p * x ^ m p` with `a p ≥ 0`, applied to the entries, preserves
positive semidefiniteness. So a function of the overlap that is such a series is a covariance
function; an example is the covariance `ξ(R)` of the mixed `p`-spin Hamiltonian.

## Main declarations

* `Matrix.PosSemidef.map_pow`, `Matrix.PosSemidef.map_tsum_mul_pow`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Matrix.PosSemidef

variable {n : Type*} {A : Matrix n n ℝ}

/-- The entrywise powers of a positive semidefinite matrix are positive semidefinite (Schur). -/
theorem map_pow (hA : A.PosSemidef) (m : ℕ) : (A.map (· ^ m)).PosSemidef := by
  induction m with
  | zero =>
    convert (Matrix.PosSemidef.one (n := Unit) (R := ℝ)).submatrix (fun _ : n => ()) using 1
    ext i j
    simp
  | succ m ih =>
    convert ih.hadamard hA using 1
    ext i j
    simp [pow_succ]

/-- **A power series with nonnegative coefficients maps positive semidefinite matrices to positive
semidefinite matrices**, entry by entry, if it converges at all entries. The exponents `m p` can be
arbitrary, which covers the derivative of a power series. -/
theorem map_tsum_mul_pow (hA : A.PosSemidef) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (m : ℕ → ℕ)
    (hs : ∀ i j, Summable fun p => a p * A i j ^ m p) :
    (A.map fun x => ∑' p, a p * x ^ m p).PosSemidef := by
  have hf : ∀ F : Finset ℕ, (∑ p ∈ F, a p • A.map (· ^ m p)).PosSemidef := fun F =>
    Matrix.posSemidef_sum _ fun p _ => (hA.map_pow (m p)).smul (ha p)
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto (b := atTop)
    (f := fun F : Finset ℕ => ∑ p ∈ F, a p • A.map (· ^ m p)) ?_ (.of_forall hf)
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa [HasSum, Matrix.sum_apply] using (hs i j).hasSum

end Matrix.PosSemidef

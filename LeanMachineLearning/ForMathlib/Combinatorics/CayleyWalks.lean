/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Walks of a Cayley multigraph

For a finite family of steps `s : ι → Γ` in an additive group, the adjacency matrix of the Cayley
multigraph has the entry `#{i | a + s i = b}` at `(a, b)`.

## Main results

* `Matrix.of_card_step_pow_apply`: the entries of its `k`-th power count the words of `k` steps.
* `Matrix.trace_of_card_step_pow`: the trace of the `k`-th power is the order of the group times
  the number of closed words.
-/

public section

open Finset

namespace Matrix

variable {Γ ι R : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype ι] [Semiring R]
  (s : ι → Γ)

/-- The powers of the adjacency matrix of a Cayley multigraph count walks. -/
theorem of_card_step_pow_apply (k : ℕ) (a b : Γ) :
    ((of fun v w : Γ ↦ (#{i | v + s i = w} : R)) ^ k) a b =
      #{w : Fin k → ι | a + ∑ j, s (w j) = b} := by
  induction k generalizing a with
  | zero => by_cases h : a = b <;> simp [h, filter_singleton]
  | succ k ih =>
    have hcard : #{w : Fin (k + 1) → ι | a + ∑ j, s (w j) = b} =
        ∑ i, #{w : Fin k → ι | a + s i + ∑ j, s (w j) = b} := by
      simp_rw [card_filter]
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc]
    rw [pow_succ', Matrix.mul_apply, hcard]
    simp_rw [of_apply, ih, card_filter (fun i ↦ a + s i = _), Nat.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by simp [apply_ite (Nat.cast (R := R)), ite_mul]

/-- The trace of a power of the adjacency matrix of a Cayley multigraph counts closed walks. -/
theorem trace_of_card_step_pow (k : ℕ) :
    ((of fun v w : Γ ↦ (#{i | v + s i = w} : R)) ^ k).trace =
      Fintype.card Γ * #{w : Fin k → ι | ∑ j, s (w j) = 0} := by
  simp [trace, of_card_step_pow_apply, card_univ]

end Matrix

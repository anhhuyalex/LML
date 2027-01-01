/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Adjoining a transcendental element raises the transcendence degree by one

## Main results

* `Algebra.trdeg_adjoin_insert`: if `a` is transcendental over `R[s]`, then
  `trdeg R[s, a] = trdeg R[s] + 1`.
-/

public section

open Polynomial

namespace Algebra

universe u

variable {R A : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  [FaithfulSMul R A]

/-- Adjoining an element which is transcendental over `R[s]` raises the transcendence degree by
one. -/
theorem trdeg_adjoin_insert {s : Set A} {a : A} (ha : Transcendental (adjoin R s) a) :
    trdeg R (adjoin R (insert a s)) = trdeg R (adjoin R s) + 1 := by
  set B := adjoin R s with hB
  have h1 : trdeg B (adjoin B {a}) = 1 := by
    have e : B[X] ≃ₐ[B] adjoin B {a} := Polynomial.algEquivOfTranscendental B a ha
    rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]
  have h2 : adjoin R (insert a s) = (adjoin B {a}).restrictScalars R := by
    rw [Set.insert_eq, Set.union_comm, adjoin_union_eq_adjoin_adjoin]
  rw [h2, ← h1]
  exact (_root_.trdeg_add_eq R B (A := adjoin B {a})).symm

end Algebra

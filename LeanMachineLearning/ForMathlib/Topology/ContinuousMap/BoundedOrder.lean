/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The ordered module of bounded continuous functions

Multiplication by a nonnegative real number is monotone on the bounded continuous real functions
with the pointwise order. Together with the instances of Mathlib this makes them a commutative
Banach algebra with a closed order.

## Main results

* `BoundedContinuousFunction.instPosSMulMono`
-/

public section

open scoped BoundedContinuousFunction

/-- Multiplication by a nonnegative number is monotone on bounded continuous functions. -/
instance BoundedContinuousFunction.instPosSMulMono {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ (X →ᵇ ℝ) where
  smul_le_smul_of_nonneg_left _ ha _ _ h x := mul_le_mul_of_nonneg_left (h x) ha

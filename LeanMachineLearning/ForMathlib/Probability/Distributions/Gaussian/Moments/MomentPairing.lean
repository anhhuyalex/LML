/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.Gaussian
import LeanMachineLearning.Optimization.Renormalization.PairingCardinality
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian moments count pairings

For a finite set `s`, the moment of order `#s` of a centered real Gaussian of variance `v` is
`v ^ (#s / 2)` times the number of partitions of `s` into pairs. For an odd number of elements both
sides vanish.

## Main results

* `Finpartition.Pairing.integral_pow_card_gaussianReal`: the statement above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Finpartition

/-- **Gaussian moments count pairings.** `𝔼 X ^ #s = v ^ (#s / 2) · #{pairings of s}` for a
centered real Gaussian `X` of variance `v`. -/
theorem Pairing.integral_pow_card_gaussianReal {α : Type*} [DecidableEq α] (v : ℝ≥0)
    (s : Finset α) :
    ∫ x : ℝ, x ^ s.card ∂gaussianReal 0 v =
      (v : ℝ) ^ (s.card / 2) * Fintype.card (Pairing s) := by
  rcases Nat.even_or_odd' s.card with ⟨m, hm | hm⟩
  · have h := Pairing.card_mul_two_pow_mul_factorial m s hm
    rw [hm, Renormalization.integral_pow_gaussianReal_even, Nat.mul_div_cancel_left m two_pos]
    rw [mul_comm, ← h]
    push_cast
    field_simp
  · have := Pairing.isEmpty_of_odd_card (s := s) ⟨m, hm⟩
    rw [hm, Renormalization.integral_pow_gaussianReal_odd, Fintype.card_eq_zero]
    simp

end Finpartition

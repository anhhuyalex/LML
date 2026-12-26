/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.NearlyGaussian
public import Mathlib.Data.Finset.Powerset

/-!
# Counting `(4,2)`-partitions of six labelled positions

`card_fourTwoPartition_fin_six` records the count that is claimed in the six-point example of
`NearlyGaussian.lean`. No other theorem uses it. A `(4,2)` partition is determined by its block with
two elements, so the count is the case of the constant weight `1` in
`sum_fourTwoPartitions_blockProduct`.
-/

@[expose] public section

noncomputable section

namespace Renormalization

/-- There are fifteen partitions of type `(4,2)` on six labelled positions.

Informal proof: such a partition is uniquely determined by its two-element block; its complement
is the four-element block.  There are `choose 6 2 = 15` choices.  Source: the fifteen `(4,2)`
terms in equation `eq:C6` of `docs/Renormalization.md`.
-/
theorem card_fourTwoPartition_fin_six :
    fourTwoPartitions.card = 15 := by
  have h : fourTwoPartitions.card = ((Finset.univ : Finset (Fin 6)).powersetCard 2).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact (Finset.sum_congr rfl fun P _ => (Finset.prod_const_one (s := P.parts)).symm).trans
      ((sum_fourTwoPartitions_blockProduct fun _ => 1).trans
        (Finset.sum_congr rfl fun _ _ => mul_one 1))
  rw [h, Finset.card_powersetCard]
  decide

end Renormalization

end

end

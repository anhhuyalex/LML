/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
import LeanMachineLearning.ForMathlib.Combinatorics.ClauseTupleComparison
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Averages over all tuples versus injective tuples

If a function of the tuples `S → ι` of sites is bounded by `M` and takes one and the same value
`c` on the injective tuples (tuples of distinct sites), then its average over all `|ι|^{|S|}`
tuples differs from `c` by at most `2 M |S| (|S| - 1) / |ι|`: the non-injective tuples are a
fraction `≤ |S| (|S| - 1) / |ι|` of all tuples (`Finset.pow_sub_descFactorial_le`). This is the
counting step (6.200) of Talagrand's proof of Theorem 6.7.8 (repeated sites cost `O(n²/N)`).

## Main declarations

* `Fintype.norm_inv_pow_smul_sum_sub_le`: the bound, for arbitrary finite types `S` and `ι`.
-/

@[expose] public section

open Finset

namespace Fintype

/-- **Averaging over all tuples versus injective tuples** (the counting step (6.200)). A function
`f` of the tuples `S → ι` with values in a real normed space, bounded by `M`, with the value `c`
(`‖c‖ ≤ M`) on every injective tuple has the average `|ι|^{-|S|} ∑_u f u` within
`2 M |S| (|S| - 1) / |ι|` of `c`, provided there are at least as many sites as slots. -/
theorem norm_inv_pow_smul_sum_sub_le {S ι E : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (S → ι) → E) {M : ℝ} {c : E}
    (hf : ∀ u, ‖f u‖ ≤ M) (hc : ‖c‖ ≤ M) (hfc : ∀ u, Function.Injective u → f u = c)
    (hn : card S ≤ card ι) :
    ‖((card ι : ℝ)⁻¹) ^ card S • ∑ u, f u - c‖ ≤
      2 * M * (card S * (card S - 1) / card ι) := by
  classical
  exact Finset.norm_inv_pow_smul_sum_sub_le_of_sum_injective f hf hc
    ((Finset.sum_congr rfl fun u hu => hfc u (mem_filter.1 hu).2).trans (sum_const c)) hn

end Fintype

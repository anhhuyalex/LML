/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Divergence from the limit of a ratio

If `b / m` tends to a positive limit and `m → ∞`, then `b → ∞`.

## Main results

* `Filter.Tendsto.atTop_of_tendsto_div`: the statement in an ordered field.
* `Filter.Tendsto.atTop_of_tendsto_natCast_div`: the statement for natural numbers.
-/

public section

open Filter Topology

variable {ι K : Type*} {l : Filter ι} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {c : K}

/-- If `b / m` tends to a positive limit and `m → ∞`, then `b → ∞`. -/
theorem Filter.Tendsto.atTop_of_tendsto_div {b m : ι → K} (hm : Tendsto m l atTop) (hc : 0 < c)
    (h : Tendsto (fun i => b i / m i) l (𝓝 c)) : Tendsto b l atTop :=
  (h.pos_mul_atTop hc hm).congr' ((hm.eventually_ne_atTop 0).mono fun _ hi => div_mul_cancel₀ _ hi)

/-- If `b / m` tends to a positive limit for natural numbers `b`, `m`, and `m → ∞`, then
`b → ∞`. -/
theorem Filter.Tendsto.atTop_of_tendsto_natCast_div [Archimedean K] {b m : ι → ℕ}
    (hm : Tendsto m l atTop) (hc : 0 < c) (h : Tendsto (fun i => (b i : K) / m i) l (𝓝 c)) :
    Tendsto b l atTop :=
  tendsto_natCast_atTop_iff.1 ((tendsto_natCast_atTop_atTop.comp hm).atTop_of_tendsto_div hc h)

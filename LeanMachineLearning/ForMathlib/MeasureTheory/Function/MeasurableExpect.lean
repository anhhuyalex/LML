/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurability of finite averages

## Main results

* `Finset.measurable_expect`: the average `𝔼 i ∈ s, f i x` of measurable functions is measurable.
  This is in no source; it is the analogue of `Finset.measurable_sum`.
-/

public section

open scoped BigOperators NNRat

namespace Finset

/-- The average over a finite set of measurable functions is measurable. -/
@[fun_prop]
theorem measurable_expect {ι α M : Type*} [MeasurableSpace α] [MeasurableSpace M]
    [AddCommMonoid M] [Module ℚ≥0 M] [MeasurableAdd₂ M] [MeasurableConstSMul ℚ≥0 M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => 𝔼 i ∈ s, f i x :=
  (s.measurable_fun_sum hf).const_smul ((s.card : ℚ≥0)⁻¹)

end Finset

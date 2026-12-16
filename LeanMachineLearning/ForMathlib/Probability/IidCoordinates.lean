/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The coordinates of an i.i.d. sequence are identically distributed

For the product measure `Measure.infinitePi fun _ => μ` on `ℕ → α`, every coordinate has law `μ`,
so `ω ↦ f (ω n)` is distributed as `ω ↦ f (ω 0)` for every measurable `f`.  Together with
`ProbabilityTheory.iIndepFun_infinitePi` this is the hypothesis of the laws of large numbers and of
the central limit theorem in Mathlib for a sequence of observables on the sequence space.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
  [IsProbabilityMeasure μ]

/-- The `n`-th coordinate of an i.i.d. sequence has the same law as the `0`-th. -/
theorem identDistrib_comp_eval_infinitePi {f : α → β} (hf : Measurable f) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → α => f (ω n)) (fun ω : ℕ → α => f (ω 0))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) := by
  have hev (n : ℕ) : MeasurePreserving (fun ω : ℕ → α => ω n)
      (Measure.infinitePi fun _ : ℕ => μ) μ := measurePreserving_eval_infinitePi _ n
  exact IdentDistrib.comp
    ⟨(hev n).aemeasurable, (hev 0).aemeasurable, by rw [(hev n).map_eq, (hev 0).map_eq]⟩ hf

end ProbabilityTheory

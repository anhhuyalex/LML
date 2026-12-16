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

For the product measure `Measure.infinitePi fun _ => μ` on `ι → α`, every coordinate has law `μ`,
so `ω ↦ f (ω i)` is distributed as `ω ↦ f (ω j)` for every measurable `f`.  Together with
`ProbabilityTheory.iIndepFun_infinitePi` this is the hypothesis of the laws of large numbers and of
the central limit theorem in Mathlib for a sequence of observables on the sequence space.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
  [IsProbabilityMeasure μ]

/-- All coordinates of an i.i.d. family have the same law. -/
theorem identDistrib_comp_eval_infinitePi {ι : Type*} {f : α → β} (hf : Measurable f) (i j : ι) :
    IdentDistrib (fun ω : ι → α => f (ω i)) (fun ω : ι → α => f (ω j))
      (Measure.infinitePi fun _ : ι => μ) (Measure.infinitePi fun _ : ι => μ) := by
  have hev (i : ι) := measurePreserving_eval_infinitePi (fun _ : ι => μ) i
  exact IdentDistrib.comp
    ⟨(hev i).aemeasurable, (hev j).aemeasurable, by rw [(hev i).map_eq, (hev j).map_eq]⟩ hf

end ProbabilityTheory

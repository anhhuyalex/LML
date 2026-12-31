/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The marginal of a product measure on a subset of the coordinates

The image of `⊗_{i ∈ ι} μ` under the restriction to the coordinates satisfying a predicate `p` is
the product measure `⊗_{i : {j // p j}} μ`: the case `Subtype.val` of
`MeasureTheory.Measure.pi_map_comp_of_injective`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

/-- **Marginal of a product measure on the coordinates of a subtype.** -/
theorem map_pi_restrict_subtype {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (p : ι → Prop) [DecidablePred p] :
    (Measure.pi fun _ : ι => μ).map (fun (x : ι → α) (i : {j // p j}) => x i) =
      Measure.pi fun _ : {j // p j} => μ :=
  pi_map_comp_of_injective (fun _ : ι => μ) Subtype.val_injective

end MeasureTheory.Measure

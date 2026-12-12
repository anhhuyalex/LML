/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Almost-everywhere properties of all coordinates of a product measure

If a property holds `μ`-almost everywhere, then almost every point of a finite product `⊗_i μ`
has the property in every coordinate (`Measure.tendsto_eval_ae_ae` for each coordinate).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

/-- **A property holding almost everywhere holds almost everywhere in every coordinate of an
i.i.d. product:** if `P x` for `μ`-a.e. `x`, then `P (y i)` for all `i`, for `⊗_i μ`-a.e. `y`. -/
theorem ae_forall_pi_of_ae {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), ∀ i, P (y i) :=
  ae_all_iff.2 fun _ => tendsto_eval_ae_ae.eventually h

end MeasureTheory.Measure

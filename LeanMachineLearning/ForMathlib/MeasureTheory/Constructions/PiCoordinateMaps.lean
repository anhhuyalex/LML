/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Relabelling the coordinates of a product measure and transforming each coordinate

An i.i.d. family indexed by `ι'` is relabelled by an equivalence `e : ι' ≃ κ`, and the `i`-th
coordinate is moved by a measure preserving map `f i` of the common coordinate space. The result
is an i.i.d. family indexed by `κ`. In the diluted spin glass this is the action of a permutation
of the sites on the disorder: the clauses are relabelled, and the marks of the clause `I` are
transported by a map that depends on `I`.

## Main declarations

* `MeasureTheory.measurePreserving_pi_reindex`.
-/

@[expose] public section

namespace MeasureTheory

/-- **Relabelling and transforming the coordinates of an i.i.d. family preserves its law.** If
every `f i` preserves `μ` and `e : ι' ≃ κ`, then `x ↦ (k ↦ f (e.symm k) (x (e.symm k)))` maps
`μ^{ι'}` to `μ^{κ}`. -/
theorem measurePreserving_pi_reindex {ι' κ B : Type*} [Fintype ι'] [Fintype κ]
    [MeasurableSpace B] (μ : Measure B) [SigmaFinite μ] (e : ι' ≃ κ) {f : ι' → B → B}
    (hf : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (fun (x : ι' → B) (k : κ) => f (e.symm k) (x (e.symm k)))
      (Measure.pi fun _ : ι' => μ) (Measure.pi fun _ : κ => μ) :=
  (measurePreserving_comp_equiv_symm μ e).comp
    (measurePreserving_pi (fun _ : ι' => μ) (fun _ : ι' => μ) hf)

end MeasureTheory

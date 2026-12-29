/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A measurable map into `L²` with prescribed inner products

A jointly measurable function `F : α × β → E` with square-integrable sections `F (a, ·)` gives a
measurable map `Φ : α → L²(ν, E)` with `⟪Φ a, Φ a'⟫ = ∫ ⟪F (a, b), F (a', b)⟫ dν(b)`.

## Main declarations

* `MeasureTheory.exists_measurable_forall_inner_eq_integral`
-/

@[expose] public section

open scoped RealInnerProductSpace ENNReal

namespace MeasureTheory

/-- **The `L²` classes of a jointly measurable family**, with their inner products.  The measurable
structure on `L²(ν, E)` is an arbitrary Borel structure (Mathlib has no instance). -/
theorem exists_measurable_forall_inner_eq_integral {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure β} [SFinite ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace (Lp E 2 ν)]
    [BorelSpace (Lp E 2 ν)] [TopologicalSpace.SeparableSpace (Lp E 2 ν)] {F : α × β → E}
    (hF : Measurable F) (hmem : ∀ a, MemLp (fun b => F (a, b)) 2 ν) :
    ∃ Φ : α → Lp E 2 ν, Measurable Φ ∧ (∀ a, Φ a =ᵐ[ν] fun b => F (a, b)) ∧
      ∀ a a', ⟪Φ a, Φ a'⟫ = ∫ b, ⟪F (a, b), F (a', b)⟫ ∂ν :=
  ⟨fun a => (hmem a).toLp _, measurable_toLp_section two_ne_zero ENNReal.ofNat_ne_top hF hmem,
    fun a => (hmem a).coeFn_toLp, fun a a' => inner_toLp_two_eq_integral_inner (hmem a) (hmem a')⟩

end MeasureTheory

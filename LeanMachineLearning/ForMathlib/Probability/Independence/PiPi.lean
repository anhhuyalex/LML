/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independence of the entries of a random matrix

## Main results

* `ProbabilityTheory.iIndepFun_uncurry_pi`: functions of the single entries are independent under a
  product of product measures.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- Functions `X a i` of the single entries of a matrix are independent if the law of the matrix is
the product of the laws `μ a i` of the entries. The version for a product of infinitely many laws is
`iIndepFun_uncurry_infinitePi'` in Mathlib. -/
theorem iIndepFun_uncurry_pi {κ ι 𝒳 : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace 𝒳]
    {E : κ → ι → Type*} [∀ a i, MeasurableSpace (E a i)] {μ : κ → ι → Measure 𝒳}
    [∀ a i, IsProbabilityMeasure (μ a i)] {X : ∀ a i, 𝒳 → E a i} (hX : ∀ a i, Measurable (X a i)) :
    iIndepFun (fun (p : κ × ι) (x : κ → ι → 𝒳) => X p.1 p.2 (x p.1 p.2))
      (Measure.pi fun a => Measure.pi (μ a)) := by
  simp only [← Measure.infinitePi_eq_pi]
  exact iIndepFun_uncurry_infinitePi' (X := X) μ hX

end ProbabilityTheory

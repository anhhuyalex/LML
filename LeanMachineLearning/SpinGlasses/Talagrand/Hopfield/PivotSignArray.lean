/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# The random pattern matrix with one pattern identically one

The Hopfield model with random patterns is studied near one of its patterns. By a change of signs of
the spins this pattern may be taken identically one; the other entries are independent uniform signs
(Talagrand, Volume I, Section 4.1). This file defines this random matrix by its law.

## Main definitions

* `SpinGlasses.IsPivotSignArray`: an array of signs whose column `k₀` is one and whose other entries
  are independent uniform signs.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.1.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {k₀ : κ} {ζ : ι × κ → Ω → ℤˣ} {P : Measure Ω}

/-- The random pattern matrix of the Hopfield model: the column `k₀` of the array `ζ` of signs is
identically one, and the other entries are independent uniform signs. -/
structure IsPivotSignArray (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ) (P : Measure Ω) : Prop where
  /-- The pattern `k₀` is identically one. -/
  apply_pivot : ∀ i ω, ζ (i, k₀) ω = 1
  /-- The entries of the other patterns are independent. -/
  iIndepFun : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P
  /-- Every entry of another pattern is a uniform sign. -/
  hasLaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P

/-- The definition of `IsPivotSignArray` as a conjunction. -/
theorem isPivotSignArray_def : IsPivotSignArray k₀ ζ P ↔ (∀ i ω, ζ (i, k₀) ω = 1) ∧
    iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P ∧
      ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P :=
  ⟨fun h => ⟨h.apply_pivot, h.iIndepFun, h.hasLaw⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The entries outside the pattern `k₀` are measurable. -/
theorem IsPivotSignArray.aemeasurable (hζ : IsPivotSignArray k₀ ζ P)
    (q : {p : ι × κ // p.2 ≠ k₀}) : AEMeasurable (ζ q.val) P :=
  (hζ.hasLaw q).aemeasurable

end SpinGlasses

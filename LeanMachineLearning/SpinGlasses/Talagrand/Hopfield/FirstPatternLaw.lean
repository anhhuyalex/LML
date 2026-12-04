/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.PivotMul
public import Mathlib.Probability.UniformOn

/-!
# The first pattern is deterministic after the change of signs

For an independent uniform sign array `η : ι × κ → Ω → ℤˣ` and a column `k₀`, the array that keeps
column `k₀` and multiplies every other entry by the entry of its row in column `k₀` is again an
independent uniform sign array (Talagrand, Section 4.1, (4.20)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ Ω : Type*} [Finite ι] [Finite κ] [DecidableEq κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The first pattern after the change of signs (4.20).** If the entries `η (i, k)` are
independent uniform signs and `k₀` is a column, then the entries
`η' (i, k) = if k = k₀ then η (i, k₀) else η (i, k₀) * η (i, k)` are again independent uniform
signs: column `k₀` is kept, and the other columns are independent of it. -/
theorem iIndepFun_hasLaw_uniform_mul_pivot_column (η : ι × κ → Ω → ℤˣ) (k₀ : κ)
    (hη : iIndepFun η P) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P) :
    iIndepFun (fun p ω => if p.2 = k₀ then η p ω else η (p.1, k₀) ω * η p ω) P ∧
      ∀ p, HasLaw (fun ω => if p.2 = k₀ then η p ω else η (p.1, k₀) ω * η p ω)
        (uniformOn (Set.univ : Set ℤˣ)) P := by
  classical
  have hu : ∀ g : ℤˣ,
      (uniformOn (Set.univ : Set ℤˣ) : Measure ℤˣ) {g} = uniformOn (Set.univ : Set ℤˣ) {1} := by
    intro g
    rw [uniformOn_univ, uniformOn_univ]
    simp
  have := iIndepFun.hasLaw_pivotMul (c := fun p : ι × κ => (p.1, k₀)) hu
    (fun p => rfl) hη hlaw
  have hpt : ∀ (p : ι × κ) ω,
      (if p.2 = k₀ then η p ω else η (p.1, k₀) ω * η p ω) =
        if (p.1, k₀) = p then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω := by
    intro p ω
    have h1 : ((p.1, k₀) = p) ↔ p.2 = k₀ :=
      ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext rfl h.symm⟩
    simp only [h1, Int.units_inv_eq_self]
  have hfun : (fun (p : ι × κ) ω => if p.2 = k₀ then η p ω else η (p.1, k₀) ω * η p ω) =
      fun p ω => if (p.1, k₀) = p then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω :=
    funext fun p => funext (hpt p)
  refine ⟨hfun ▸ this.1, fun p => ?_⟩
  have h2 := this.2 p
  rwa [← funext (hpt p)] at h2

omit [DecidableEq κ] in
/-- **(4.20), the entries outside the first pattern.** The entries `η (i, k₀) * η (i, k)` with
`k ≠ k₀` of the array in `iIndepFun_hasLaw_uniform_mul_pivot_column` are independent uniform
signs. -/
theorem iIndepFun_hasLaw_uniform_mul_column_of_ne (η : ι × κ → Ω → ℤˣ) (k₀ : κ)
    (hη : iIndepFun η P) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P) :
    iIndepFun (fun (p : {p : ι × κ // p.2 ≠ k₀}) ω => η (p.1.1, k₀) ω * η p.1 ω) P ∧
      ∀ p : {p : ι × κ // p.2 ≠ k₀}, HasLaw (fun ω => η (p.1.1, k₀) ω * η p.1 ω)
        (uniformOn (Set.univ : Set ℤˣ)) P := by
  classical
  obtain ⟨h1, h2⟩ := iIndepFun_hasLaw_uniform_mul_pivot_column η k₀ hη hlaw
  refine ⟨?_, fun p => ?_⟩
  · have := h1.precomp (g := fun p : {p : ι × κ // p.2 ≠ k₀} => p.1) Subtype.val_injective
    convert this using 3 with p
    simp [p.2]
  · simpa [p.2] using h2 p.1

end SpinGlasses

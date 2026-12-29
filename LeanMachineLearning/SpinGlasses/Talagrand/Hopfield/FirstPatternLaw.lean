/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Independence.PivotMul
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Probability.HasLaw

/-!
# The first pattern is deterministic after the change of signs

For an independent uniform array `η : ι × κ → Ω → G` with values in a finite group `G` and a
column `k₀`, the array that keeps column `k₀` and multiplies every other entry on the left by the
inverse of the entry of its row in column `k₀` is again an independent uniform array. For
`G = ℤˣ`, the signs (Talagrand, Section 4.1, (4.20)), the inverse is the entry itself.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ Ω G : Type*} [Finite ι] [Finite κ] [Group G] [Finite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The first pattern after the change of signs (4.20), for a finite group.** If the entries
`η (i, k)` are independent and uniform on `G` and `k₀` is a column, then the entries
`η' (i, k) = if k = k₀ then η (i, k₀) else (η (i, k₀))⁻¹ * η (i, k)` are again independent uniform:
column `k₀` is kept, and the other columns are independent of it. -/
theorem iIndepFun_hasLaw_uniform_inv_mul_pivot_column [DecidableEq κ]
    (η : ι × κ → Ω → G) (k₀ : κ) (hη : iIndepFun η P)
    (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set G)) P) :
    iIndepFun (fun p ω => if p.2 = k₀ then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω) P ∧
      ∀ p, HasLaw (fun ω => if p.2 = k₀ then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω)
        (uniformOn (Set.univ : Set G)) P := by
  classical
  have := Fintype.ofFinite G
  have hu : ∀ g : G, (uniformOn (Set.univ : Set G) : Measure G) {g} =
      uniformOn (Set.univ : Set G) {1} := by
    intro g
    rw [uniformOn_univ, uniformOn_univ]
    simp
  have := iIndepFun.hasLaw_pivotMul (c := fun p : ι × κ => (p.1, k₀)) hu
    (fun p => rfl) hη hlaw
  have hpt : ∀ (p : ι × κ) ω,
      (if p.2 = k₀ then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω) =
        if (p.1, k₀) = p then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω := by
    intro p ω
    have h1 : ((p.1, k₀) = p) ↔ p.2 = k₀ :=
      ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext rfl h.symm⟩
    simp only [h1]
  have hfun : (fun (p : ι × κ) ω => if p.2 = k₀ then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω) =
      fun p ω => if (p.1, k₀) = p then η p ω else (η (p.1, k₀) ω)⁻¹ * η p ω :=
    funext fun p => funext (hpt p)
  refine ⟨hfun ▸ this.1, fun p => ?_⟩
  have h2 := this.2 p
  rwa [← funext (hpt p)] at h2

/-- **(4.20), the entries outside the first pattern, for a finite group.** The entries
`(η (i, k₀))⁻¹ * η (i, k)` with `k ≠ k₀` are independent and uniform on `G`. -/
theorem iIndepFun_hasLaw_uniform_inv_mul_column_of_ne (η : ι × κ → Ω → G) (k₀ : κ)
    (hη : iIndepFun η P) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set G)) P) :
    iIndepFun (fun (p : {p : ι × κ // p.2 ≠ k₀}) ω => (η (p.val.1, k₀) ω)⁻¹ * η p.val ω) P ∧
      ∀ p : {p : ι × κ // p.2 ≠ k₀}, HasLaw (fun ω => (η (p.val.1, k₀) ω)⁻¹ * η p.val ω)
        (uniformOn (Set.univ : Set G)) P := by
  classical
  obtain ⟨h1, h2⟩ := iIndepFun_hasLaw_uniform_inv_mul_pivot_column η k₀ hη hlaw
  refine ⟨?_, fun p => ?_⟩
  · have := h1.precomp (g := fun p : {p : ι × κ // p.2 ≠ k₀} => p.val) Subtype.val_injective
    convert this using 3 with p
    simp [p.property]
  · simpa [p.property] using h2 p.val

omit [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] in
/-- **(4.20) for signs.** If the entries `η (i, k)` are independent uniform signs, then the entries
`η (i, k₀) * η (i, k)` with `k ≠ k₀` are independent uniform signs. -/
theorem iIndepFun_hasLaw_uniform_mul_column_of_ne (η : ι × κ → Ω → ℤˣ) (k₀ : κ)
    (hη : iIndepFun η P) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P) :
    iIndepFun (fun (p : {p : ι × κ // p.2 ≠ k₀}) ω => η (p.val.1, k₀) ω * η p.val ω) P ∧
      ∀ p : {p : ι × κ // p.2 ≠ k₀}, HasLaw (fun ω => η (p.val.1, k₀) ω * η p.val ω)
        (uniformOn (Set.univ : Set ℤˣ)) P := by
  simpa only [Int.units_inv_eq_self] using
    iIndepFun_hasLaw_uniform_inv_mul_column_of_ne η k₀ hη hlaw

end SpinGlasses

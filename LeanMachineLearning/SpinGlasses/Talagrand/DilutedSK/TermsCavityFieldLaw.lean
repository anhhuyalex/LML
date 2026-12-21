/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityField
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiGroupCoordinates

/-!
# The law of the fields of grouped terms

When the data `d j = (Θ j, (X (j, k))_k)` of the terms `j` (the clause parameter and the cavity
means of the block) are i.i.d. with a law `κ`, the field `termsCavityField` of the terms in `F`
only depends on the number of terms in `F`, and the fields of the groups of a partition of the
terms are independent.

## Main declarations

* `SpinGlasses.map_pi_termsCavityField_equiv`: the law of the field does not depend on the
  enumeration of the terms.
* `SpinGlasses.map_pi_termsCavityField_group`: the fields of the groups `{j // lab j = ℓ}` of i.i.d.
  terms are independent, each with the law of the field of `Fin r` terms, `r` the size of the group.
-/

@[expose] public section

open MeasureTheory Finset

namespace SpinGlasses

variable {q : ℕ} {D : Type*}

/-- The field is a measurable function of the data `d j = (Θ j, (X (j, k))_k)` of the terms. -/
theorem measurable_termsCavityField_data {F : Type*} [Fintype F] [DecidableEq F] :
    Measurable fun d : F → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
      termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2 := by
  refine measurable_termsCavityField (fun j x => ?_) fun i => ?_
  · exact (measurable_pi_apply x).comp (measurable_fst.comp (measurable_pi_apply j))
  · exact (measurable_pi_apply i.2).comp (measurable_snd.comp (measurable_pi_apply i.1))

/-- **The law of the field of i.i.d. terms does not depend on the enumeration of the terms.** -/
theorem map_pi_termsCavityField_equiv {F F' : Type*} [Fintype F] [Fintype F'] [DecidableEq F]
    [DecidableEq F'] (e : F ≃ F') (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)))
    [IsProbabilityMeasure κ] :
    (Measure.pi fun _ : F => κ).map (fun d : F → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
        termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) =
      (Measure.pi fun _ : F' => κ).map (fun d : F' → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
        termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  have hcomp : (fun d : F' → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
        termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) =
      (fun d : F → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
        termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) ∘ fun d j => d (e j) := by
    funext d
    exact termsCavityField_comp_equiv e (fun j => (d j).1) fun i => (d i.1).2 i.2
  rw [hcomp, ← Measure.map_map measurable_termsCavityField_data (by fun_prop),
    Measure.pi_map_comp_of_injective (fun _ : F' => κ) e.injective]

/-- The fields of the groups `{j // lab j = ℓ}` of the terms are measurable functions of the data
of the terms. -/
theorem measurable_termsCavityField_group_data {𝒯 L : Type*} [Fintype 𝒯] [DecidableEq L]
    (lab : 𝒯 → L) [∀ ℓ : L, DecidableEq {j : 𝒯 // lab j = ℓ}] :
    Measurable fun (d : 𝒯 → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) (ℓ : L) =>
      termsCavityField (F := {j : 𝒯 // lab j = ℓ}) (fun j => (d j.val).1)
        fun i => (d i.1.val).2 i.2 := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  have h1 : Measurable fun (d : 𝒯 → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))
      (j : {j : 𝒯 // lab j = ℓ}) => d j.val :=
        measurable_pi_iff.2 fun j => measurable_pi_apply j.val
  have h2 := (measurable_termsCavityField_data (q := q) (F := {j : 𝒯 // lab j = ℓ})).comp h1
  exact h2

/-- **The fields of the groups of i.i.d. terms are independent, and each has the law of the field
of `Fin r` terms,** `r` the size of the group: the terms `j` are grouped by `lab j = ℓ`. -/
theorem map_pi_termsCavityField_group {𝒯 L : Type*} [Fintype 𝒯] [Fintype L]
    [DecidableEq L] (lab : 𝒯 → L) [∀ ℓ : L, DecidableEq {j : 𝒯 // lab j = ℓ}]
    (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))) [IsProbabilityMeasure κ] :
    (Measure.pi fun _ : 𝒯 => κ).map (fun (d : 𝒯 → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))
        (ℓ : L) => termsCavityField (F := {j : 𝒯 // lab j = ℓ}) (fun j => (d j.val).1)
          fun i => (d i.1.val).2 i.2) =
      Measure.pi fun ℓ : L =>
        (Measure.pi fun _ : Fin (Fintype.card {j : 𝒯 // lab j = ℓ}) => κ).map
          (fun d : Fin (Fintype.card {j : 𝒯 // lab j = ℓ}) →
              ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
            termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2) := by
  rw [Measure.map_pi_group_map lab (fun _ => κ)
    (fun ℓ (d : {j : 𝒯 // lab j = ℓ} → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) =>
      termsCavityField (fun j => (d j).1) fun i => (d i.1).2 i.2)
    fun ℓ => measurable_termsCavityField_data]
  refine congrArg Measure.pi (funext fun ℓ => ?_)
  exact map_pi_termsCavityField_equiv (Fintype.equivFin {j : 𝒯 // lab j = ℓ}) κ

end SpinGlasses

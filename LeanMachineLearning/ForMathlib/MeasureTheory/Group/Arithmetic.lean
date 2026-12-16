/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurability of sums with a variable number of terms

## Main statements

* `measurable_sum_of_measurable_index`: `a ↦ ∑ i ∈ s (g a), f i a` is measurable when `g` is a
  measurable map to a countable discrete space and all the `f i` are measurable.
* `measurable_sum_range`, `measurable_sum_Icc`: `a ↦ ∑ i ∈ range (g a), f i a` and
  `a ↦ ∑ i ∈ Icc 1 (g a), f i a` are measurable when `g : α → ℕ` and all the `f i` are.
-/

@[expose] public section

open Finset

variable {α M : Type*} {mα : MeasurableSpace α} [AddCommMonoid M] [MeasurableSpace M]
  [MeasurableAdd₂ M]

/-- `a ↦ ∑ i ∈ s (g a), f i a` is measurable when the index `g : α → κ` takes values in a
countable discrete measurable space, `s : κ → Finset ι` is arbitrary and all the `f i` are
measurable. -/
lemma measurable_sum_of_measurable_index {ι κ : Type*} [MeasurableSpace κ] [Countable κ]
    [MeasurableSingletonClass κ] (s : κ → Finset ι) {f : ι → α → M} {g : α → κ}
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g) :
    Measurable (fun a ↦ ∑ i ∈ s (g a), f i a) :=
  Measurable.apply_countable_index (fun n ↦ Finset.measurable_sum (s n) fun i _ ↦ hf i) hg

/-- `a ↦ ∑ i ∈ range (g a), f i a` is measurable when `g : α → ℕ` and all the `f i` are. -/
lemma measurable_sum_range {f : ℕ → α → M} {g : α → ℕ} (hf : ∀ i, Measurable (f i))
    (hg : Measurable g) :
    Measurable (fun a ↦ ∑ i ∈ range (g a), f i a) :=
  measurable_sum_of_measurable_index range hf hg

/-- `a ↦ ∑ i ∈ Icc 1 (g a), f i a` is measurable when `g : α → ℕ` and all the `f i` are. -/
lemma measurable_sum_Icc {f : ℕ → α → M} {g : α → ℕ} (hf : ∀ i, Measurable (f i))
    (hg : Measurable g) :
    Measurable (fun a ↦ ∑ i ∈ Icc 1 (g a), f i a) :=
  measurable_sum_of_measurable_index (Icc 1) hf hg

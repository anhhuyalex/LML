/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Paulo Rauber
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Lemmas about the product σ-algebra and about countable index types

## Main statements

* `MeasurableSpace.comap_pi`: the comap of the product σ-algebra by a map `g` is the supremum of
  the comaps of the σ-algebras of the coordinates by the coordinates of `g`.
* `MeasurableSpace.iSup_comap_restrictFin`: the σ-algebras of the projections of `ℕ → E` on the
  first `n` coordinates generate the product σ-algebra.
* `measurable_fin_cons_pair`, `measurable_fin_snoc_pair`: prepending and appending a coordinate to a
  tuple are measurable; `Measurable.finSnoc` is the form for compositions, used by `fun_prop`.
* `Measurable.apply_countable_index`: a countable family of measurable functions, evaluated at a
  measurable index, is measurable.
-/

@[expose] public section

open Function

namespace MeasurableSpace

variable {δ : Type*} {X : δ → Type*} [m : ∀ a, MeasurableSpace (X a)] {α : Type*}

/-- The comap of the product σ-algebra by `g` is the supremum of the comaps of the σ-algebras of
the coordinates by the coordinates of `g`. -/
lemma comap_pi {g : α → ∀ a, X a} : pi.comap g = ⨆ a, (m a).comap (fun x ↦ g x a) := by
  simp_rw [pi, comap_iSup, comap_comp, comp_def]

/-- The σ-algebras of the projections of `ℕ → E` on the first `n` coordinates generate the
product σ-algebra. -/
lemma iSup_comap_restrictFin {E : Type*} [mE : MeasurableSpace E] :
    ⨆ n : ℕ, MeasurableSpace.comap (fun f : ℕ → E ↦ fun i : Fin n ↦ f i)
      MeasurableSpace.pi = MeasurableSpace.pi := by
  refine le_antisymm
    (iSup_le fun n ↦ (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le)
    (iSup_le fun i ↦ le_iSup_of_le (i + 1) ?_)
  have : (fun f : ℕ → E ↦ f i) =
      (fun h : Fin (i + 1) → E ↦ h ⟨i, i.lt_succ_self⟩) ∘
        fun f : ℕ → E ↦ fun j : Fin (i + 1) ↦ f j := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

lemma comap_pi_subtype {s : Set δ} (Y : (a : δ) → α → X a) :
    pi.comap (fun x (a : s) ↦ Y (a : δ) x) = ⨆ a ∈ s, (m a).comap (Y a) := by
  rw [MeasurableSpace.comap_pi, iSup_subtype']

lemma comap_pi_range {κ : Type*} (u : κ → δ) (Y : (a : δ) → α → X a) :
    pi.comap (fun x (k : κ) ↦ Y (u k) x) = ⨆ a ∈ Set.range u, (m a).comap (Y a) := by
  rw [MeasurableSpace.comap_pi, iSup_range]

end MeasurableSpace

/-- Prepending is jointly measurable, for dependent tuples. -/
theorem measurable_fin_cons_pair {l : ℕ} {α : Fin (l + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable fun p : α 0 × (∀ i : Fin l, α i.succ) => (Fin.cons p.1 p.2 : ∀ i, α i) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ j => simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

/-- Appending is jointly measurable, for dependent tuples. -/
theorem measurable_fin_snoc_pair {l : ℕ} {α : Fin (l + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable fun p : (∀ i : Fin l, α i.castSucc) × α (Fin.last l) =>
      (Fin.snoc p.1 p.2 : ∀ i, α i) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- Appending a measurable function to a measurable tuple of functions gives a measurable tuple (the
form of `measurable_fin_snoc_pair` for compositions; compare Mathlib's `Continuous.finSnoc`). -/
@[fun_prop]
theorem Measurable.finSnoc {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} {α : Fin (l + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] {f : Ω → ∀ j : Fin l, α j.castSucc} {g : Ω → α (Fin.last l)}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => (Fin.snoc (f ω) (g ω) : ∀ i, α i) :=
  measurable_fin_snoc_pair.comp (hf.prodMk hg)

/-- If `f i` is measurable for every `i` in a countable type, and the index `n x` depends on `x` in
a measurable way, then `x ↦ f (n x) x` is measurable. -/
theorem Measurable.apply_countable_index {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {f : ι → α → β}
    (hf : ∀ i, Measurable (f i)) {n : α → ι} (hn : Measurable n) :
    Measurable fun x => f (n x) x :=
  (measurable_from_prod_countable_right (f := fun p : ι × α => f p.1 p.2) hf).comp
    (hn.prodMk measurable_id)

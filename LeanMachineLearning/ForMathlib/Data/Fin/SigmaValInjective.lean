/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Sigma.Basic

/-!
# Indexing the terms of a family by `ι × ℕ`

A family of `r i` terms at each `i` is the sigma type `Σ i, Fin (r i)`; reading its terms as
positions `(i, k)` of an array indexed by `ι × ℕ` is injective.
-/

@[expose] public section

/-- **The terms `Σ i, Fin (r i)` embed in `ι × ℕ`** by `(i, k) ↦ (i, (k : ℕ))`. -/
theorem sigma_fin_val_injective {ι : Type*} (r : ι → ℕ) :
    Function.Injective fun j : (Σ i, Fin (r i)) => (j.1, (j.2 : ℕ)) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp [Fin.ext h2]

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Supports of functions built from functions supported at one point

## Main results

* `sum_pi_single_apply_ne_zero_iff`, `hammingNorm_sum_pi_single`: a sum of `Pi.single` at distinct
  points with nonzero values is supported exactly at these points.
* `hammingNorm_extend_zero`: extension by zero along an injection keeps the Hamming norm.
-/

public section

open Finset

variable {ι V M : Type*} [Fintype ι] [DecidableEq V] [AddCommMonoid M] {f : ι → V} {c : ι → M}

/-- A sum of `Pi.single` at distinct points with nonzero values is nonzero exactly at these
points. -/
theorem sum_pi_single_apply_ne_zero_iff (hf : Function.Injective f) (hc : ∀ x, c x ≠ 0) {v : V} :
    (∑ x, Pi.single (f x) (c x) : V → M) v ≠ 0 ↔ v ∈ univ.image f := by
  rw [Finset.sum_apply, mem_image]
  constructor
  · intro h
    obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨x, hx, (by_contra fun hxv ↦ hne (Pi.single_eq_of_ne (Ne.symm hxv) _))⟩
  · rintro ⟨x, -, rfl⟩
    rw [sum_eq_single x (fun y _ hy ↦ Pi.single_eq_of_ne (hf.ne hy.symm) _) (by simp),
      Pi.single_eq_same]
    exact hc x

/-- The Hamming norm of a sum of `Pi.single` at distinct points with nonzero values is the number
of points. -/
theorem hammingNorm_sum_pi_single [Fintype V] [DecidableEq M] (hf : Function.Injective f)
    (hc : ∀ x, c x ≠ 0) : hammingNorm (∑ x, Pi.single (f x) (c x) : V → M) = Fintype.card ι := by
  rw [hammingNorm, ← card_univ, ← card_image_of_injective _ hf]
  congr 1
  ext v
  rw [mem_filter_univ, sum_pi_single_apply_ne_zero_iff hf hc]

/-- Extension by zero along an injection keeps the Hamming norm. -/
theorem hammingNorm_extend_zero {α β γ : Type*} [Fintype α] [Fintype β] [Zero γ] [DecidableEq γ]
    {g : α → β} (hg : Function.Injective g) (x : α → γ) :
    hammingNorm (Function.extend g x 0) = hammingNorm x := by
  classical
  rw [hammingNorm, hammingNorm, ← card_image_of_injective _ hg]
  congr 1
  ext v
  rw [mem_filter_univ, mem_image]
  constructor
  · intro hv
    by_cases h : ∃ u, g u = v
    · obtain ⟨u, rfl⟩ := h
      rw [hg.extend_apply] at hv
      exact ⟨u, (mem_filter_univ u).2 hv, rfl⟩
    · exact absurd (Function.extend_apply' _ _ _ h) hv
  · rintro ⟨u, hu, rfl⟩
    rw [hg.extend_apply]
    exact (mem_filter_univ u).1 hu

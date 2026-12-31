/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Symmetric Gibbs measures on a finite power

If the energy on `ι → S` does not change under permutations of the coordinates, then all coordinates
have the same law under the Gibbs measure. In particular the mean of one coordinate is the mean of
the average over the coordinates.
-/

@[expose] public section

open Finset

namespace MeasureTheory

variable {ι S : Type*} [Finite ι] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {E : (ι → S) → ℝ}

/-- Under a Gibbs measure with a permutation-invariant energy, all coordinates have the same
law. -/
theorem integral_count_tilted_apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : ∀ (e : Equiv.Perm ι) σ, E (σ ∘ e) = E σ) (f : S → F) (i j : ι) :
    ∫ σ, f (σ i) ∂(Measure.count.tilted E) = ∫ σ, f (σ j) ∂(Measure.count.tilted E) := by
  classical
  have := Fintype.ofFinite ι
  have he : ∀ σ : ι → S, Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl S) σ = σ ∘ Equiv.swap i j :=
    fun σ => by ext k; simp [Equiv.arrowCongr]
  rw [integral_count_tilted_equiv (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl S))]
  simp [he, hE]

/-- Under a Gibbs measure with a permutation-invariant energy, the mean of a function of one
coordinate is the mean of its average over any nonempty set of coordinates. -/
theorem integral_count_tilted_apply_eq_integral_sum_div
    (hE : ∀ (e : Equiv.Perm ι) σ, E (σ ∘ e) = E σ) (f : S → ℝ) {s : Finset ι} (hs : s.Nonempty)
    (i : ι) :
    ∫ σ, f (σ i) ∂(Measure.count.tilted E) =
      ∫ σ, (∑ j ∈ s, f (σ j)) / #s ∂(Measure.count.tilted E) := by
  have hc : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [integral_div, integral_finsetSum _ fun j _ => Integrable.of_finite,
    sum_congr rfl fun j _ => integral_count_tilted_apply_eq hE f j i, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

end MeasureTheory
